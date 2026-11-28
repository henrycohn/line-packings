module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_20_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram79_left.bind (run row23860Orientation.signs 4 0x61b5654054b143b1))).map Grid.toRows)
private def box23860_20_gram80_run0 : Option (Grid 12) := box23860_20_gram80_run0Rows.map Grid.ofRows
private theorem box23860_20_gram80_run0_eq : (box23860_20_gram79_left.bind (run row23860Orientation.signs 4 0x61b5654054b143b1)) = box23860_20_gram80_run0 := by decide +kernel

private theorem box23860_20_gram80_run : box23860_20_gram79_left.bind (run row23860Orientation.signs 4 0x61b5654054b143b1) = box23860_20_gram80_run0 :=
  box23860_20_gram80_run0_eq

private def box23860_20_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram80_run0 0 0 0 5 (187174434033530) false).map Grid.toRows)
private def box23860_20_gram80_left : Option (Grid 12) := box23860_20_gram80_leftRows.map Grid.ofRows
private theorem box23860_20_gram80_left_eq : splitChild? row23860Orientation.signs box23860_20_gram80_run0 0 0 0 5 (187174434033530) false = box23860_20_gram80_left := by decide +kernel

private def box23860_20_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram80_run0 0 0 0 5 (187174434033530) true).map Grid.toRows)
private def box23860_20_gram80_right : Option (Grid 12) := box23860_20_gram80_rightRows.map Grid.ofRows
private theorem box23860_20_gram80_right_eq : splitChild? row23860Orientation.signs box23860_20_gram80_run0 0 0 0 5 (187174434033530) true = box23860_20_gram80_right := by decide +kernel

private def box23860_20_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram80_left.bind (run row23860Orientation.signs 9 0x21532130321073857032b051405121505310))).map Grid.toRows)
private def box23860_20_gram81_run0 : Option (Grid 12) := box23860_20_gram81_run0Rows.map Grid.ofRows
private theorem box23860_20_gram81_run0_eq : (box23860_20_gram80_left.bind (run row23860Orientation.signs 9 0x21532130321073857032b051405121505310)) = box23860_20_gram81_run0 := by decide +kernel

private theorem box23860_20_gram81_run : box23860_20_gram80_left.bind (run row23860Orientation.signs 9 0x21532130321073857032b051405121505310) = box23860_20_gram81_run0 :=
  box23860_20_gram81_run0_eq

private def box23860_20_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram81_run0 0 0 1 11 (125836842039200) false).map Grid.toRows)
private def box23860_20_gram81_left : Option (Grid 12) := box23860_20_gram81_leftRows.map Grid.ofRows
private theorem box23860_20_gram81_left_eq : splitChild? row23860Orientation.signs box23860_20_gram81_run0 0 0 1 11 (125836842039200) false = box23860_20_gram81_left := by decide +kernel

private def box23860_20_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram81_run0 0 0 1 11 (125836842039200) true).map Grid.toRows)
private def box23860_20_gram81_right : Option (Grid 12) := box23860_20_gram81_rightRows.map Grid.ofRows
private theorem box23860_20_gram81_right_eq : splitChild? row23860Orientation.signs box23860_20_gram81_run0 0 0 1 11 (125836842039200) true = box23860_20_gram81_right := by decide +kernel

private def box23860_20_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram81_left.bind (run row23860Orientation.signs 22 0x21b021b5a243a372b261425164b021b04260a243a3726052b261435142514051321061b554b1b05121303210))).map Grid.toRows)
private def box23860_20_gram82_run0 : Option (Grid 12) := box23860_20_gram82_run0Rows.map Grid.ofRows
private theorem box23860_20_gram82_run0_eq : (box23860_20_gram81_left.bind (run row23860Orientation.signs 22 0x21b021b5a243a372b261425164b021b04260a243a3726052b261435142514051321061b554b1b05121303210)) = box23860_20_gram82_run0 := by decide +kernel

private theorem box23860_20_gram82_run : box23860_20_gram81_left.bind (run row23860Orientation.signs 22 0x21b021b5a243a372b261425164b021b04260a243a3726052b261435142514051321061b554b1b05121303210) = box23860_20_gram82_run0 :=
  box23860_20_gram82_run0_eq

private def box23860_20_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram82_run0 0 0 0 5 (176928170969642) false).map Grid.toRows)
private def box23860_20_gram82_left : Option (Grid 12) := box23860_20_gram82_leftRows.map Grid.ofRows
private theorem box23860_20_gram82_left_eq : splitChild? row23860Orientation.signs box23860_20_gram82_run0 0 0 0 5 (176928170969642) false = box23860_20_gram82_left := by decide +kernel

private def box23860_20_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram82_run0 0 0 0 5 (176928170969642) true).map Grid.toRows)
private def box23860_20_gram82_right : Option (Grid 12) := box23860_20_gram82_rightRows.map Grid.ofRows
private theorem box23860_20_gram82_right_eq : splitChild? row23860Orientation.signs box23860_20_gram82_run0 0 0 0 5 (176928170969642) true = box23860_20_gram82_right := by decide +kernel

private def box23860_20_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram82_left.bind (run row23860Orientation.signs 32 0x94a79785987597a498b395b385b3b9639562b352635263427532b2614351425165415421b321532194b064b0b96094604260742064206120b2104210321021b573857053605260427532b26142614251b051405161b0325021505310))).map Grid.toRows)
private def box23860_20_gram83_run0 : Option (Grid 12) := box23860_20_gram83_run0Rows.map Grid.ofRows
private theorem box23860_20_gram83_run0_eq : (box23860_20_gram82_left.bind (run row23860Orientation.signs 32 0x94a79785987597a498b395b385b3b9639562b352635263427532b2614351425165415421b321532194b064b0b96094604260742064206120b2104210321021b573857053605260427532b26142614251b051405161b0325021505310)) = box23860_20_gram83_run0 := by decide +kernel

private def box23860_20_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram83_run0.bind (run row23860Orientation.signs 14 0x94a79785987597a498b395b385b3b9639562b352635263427532b261))).map Grid.toRows)
private def box23860_20_gram83_run32 : Option (Grid 12) := box23860_20_gram83_run32Rows.map Grid.ofRows
private theorem box23860_20_gram83_run32_eq : (box23860_20_gram83_run0.bind (run row23860Orientation.signs 14 0x94a79785987597a498b395b385b3b9639562b352635263427532b261)) = box23860_20_gram83_run32 := by decide +kernel

private theorem box23860_20_gram83_run : box23860_20_gram82_left.bind (run row23860Orientation.signs 46 0x94a79785987597a498b395b385b3b9639562b352635263427532b2614351425165415421b321532194b064b0b96094604260742064206120b2104210321021b573857053605260427532b26142614251b051405161b0325021505310) = box23860_20_gram83_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x94a79785987597a498b395b385b3b9639562b352635263427532b2614351425165415421b321532194b064b0b96094604260742064206120b2104210321021b573857053605260427532b26142614251b051405161b0325021505310 box23860_20_gram83_run0_eq (box23860_20_gram83_run32_eq)

def box23860_20_gram83 : Tree 12 := .close 46 0x94a79785987597a498b395b385b3b9639562b352635263427532b2614351425165415421b321532194b064b0b96094604260742064206120b2104210321021b573857053605260427532b26142614251b051405161b0325021505310
private theorem box23860_20_gram83_checked : box23860_20_gram83.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram82_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram83_run (by decide +kernel)

private def box23860_20_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram82_right.bind (run row23860Orientation.signs 32 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba406540321021b573854253a243a372a072605275327032b261425194b064b0b96042606540321021b57385a243a3726052b261b3514351b051426042502150654053103210))).map Grid.toRows)
private def box23860_20_gram84_run0 : Option (Grid 12) := box23860_20_gram84_run0Rows.map Grid.ofRows
private theorem box23860_20_gram84_run0_eq : (box23860_20_gram82_right.bind (run row23860Orientation.signs 32 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba406540321021b573854253a243a372a072605275327032b261425194b064b0b96042606540321021b57385a243a3726052b261b3514351b051426042502150654053103210)) = box23860_20_gram84_run0 := by decide +kernel

private def box23860_20_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram84_run0.bind (run row23860Orientation.signs 32 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba4065403210))).map Grid.toRows)
private def box23860_20_gram84_run32 : Option (Grid 12) := box23860_20_gram84_run32Rows.map Grid.ofRows
private theorem box23860_20_gram84_run32_eq : (box23860_20_gram84_run0.bind (run row23860Orientation.signs 32 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba4065403210)) = box23860_20_gram84_run32 := by decide +kernel

private def box23860_20_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram84_run32.bind (run row23860Orientation.signs 21 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a9))).map Grid.toRows)
private def box23860_20_gram84_run64 : Option (Grid 12) := box23860_20_gram84_run64Rows.map Grid.ofRows
private theorem box23860_20_gram84_run64_eq : (box23860_20_gram84_run32.bind (run row23860Orientation.signs 21 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a9)) = box23860_20_gram84_run64 := by decide +kernel

private theorem box23860_20_gram84_run : box23860_20_gram82_right.bind (run row23860Orientation.signs 85 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba406540321021b573854253a243a372a072605275327032b261425194b064b0b96042606540321021b57385a243a3726052b261b3514351b051426042502150654053103210) = box23860_20_gram84_run64 :=
  run_from_eq row23860Orientation.signs 32 53 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba406540321021b573854253a243a372a072605275327032b261425194b064b0b96042606540321021b57385a243a3726052b261b3514351b051426042502150654053103210 box23860_20_gram84_run0_eq (run_from_eq row23860Orientation.signs 32 21 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba4065403210 box23860_20_gram84_run32_eq (box23860_20_gram84_run64_eq))

def box23860_20_gram84 : Tree 12 := .close 85 0x963063a9a37590a4a5439043a07263526052a5327532436164b061b094a09460a64065403210a3b963a921b573a57385a375a543a243a043a07263526052a5327532b26164b0ba40a640a5406540a340a240a3b9a0b97385a394a07260527532b9604260ba406540321021b573854253a243a372a072605275327032b261425194b064b0b96042606540321021b57385a243a3726052b261b3514351b051426042502150654053103210
private theorem box23860_20_gram84_checked : box23860_20_gram84.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram82_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram84_run (by decide +kernel)

def box23860_20_gram82 : Tree 12 := .split 22 0x21b021b5a243a372b261425164b021b04260a243a3726052b261435142514051321061b554b1b05121303210 0 5 (176928170969642) box23860_20_gram83 box23860_20_gram84
private theorem box23860_20_gram82_checked : box23860_20_gram82.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram81_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram82_run box23860_20_gram82_left_eq box23860_20_gram82_right_eq box23860_20_gram83_checked box23860_20_gram84_checked

private def box23860_20_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram81_right.bind (run row23860Orientation.signs 32 0x218771a621b5a1b482b3ba93a693b963a64363b261b2a372b3526352a342b261425176215421b321432161b021b0b960426071206120b210321021b5a243a37260427132b261b061435142514051432164b061b021b0426061b521b5605265b154b1b261b061b05161b021303210))).map Grid.toRows)
private def box23860_20_gram85_run0 : Option (Grid 12) := box23860_20_gram85_run0Rows.map Grid.ofRows
private theorem box23860_20_gram85_run0_eq : (box23860_20_gram81_right.bind (run row23860Orientation.signs 32 0x218771a621b5a1b482b3ba93a693b963a64363b261b2a372b3526352a342b261425176215421b321432161b021b0b960426071206120b210321021b5a243a37260427132b261b061435142514051432164b061b021b0426061b521b5605265b154b1b261b061b05161b021303210)) = box23860_20_gram85_run0 := by decide +kernel

private def box23860_20_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram85_run0.bind (run row23860Orientation.signs 23 0x218771a621b5a1b482b3ba93a693b963a64363b261b2a372b3526352a342b261425176215421b321432161b021b0))).map Grid.toRows)
private def box23860_20_gram85_run32 : Option (Grid 12) := box23860_20_gram85_run32Rows.map Grid.ofRows
private theorem box23860_20_gram85_run32_eq : (box23860_20_gram85_run0.bind (run row23860Orientation.signs 23 0x218771a621b5a1b482b3ba93a693b963a64363b261b2a372b3526352a342b261425176215421b321432161b021b0)) = box23860_20_gram85_run32 := by decide +kernel

private theorem box23860_20_gram85_run : box23860_20_gram81_right.bind (run row23860Orientation.signs 55 0x218771a621b5a1b482b3ba93a693b963a64363b261b2a372b3526352a342b261425176215421b321432161b021b0b960426071206120b210321021b5a243a37260427132b261b061435142514051432164b061b021b0426061b521b5605265b154b1b261b061b05161b021303210) = box23860_20_gram85_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0x218771a621b5a1b482b3ba93a693b963a64363b261b2a372b3526352a342b261425176215421b321432161b021b0b960426071206120b210321021b5a243a37260427132b261b061435142514051432164b061b021b0426061b521b5605265b154b1b261b061b05161b021303210 box23860_20_gram85_run0_eq (box23860_20_gram85_run32_eq)

def box23860_20_gram85 : Tree 12 := .close 55 0x218771a621b5a1b482b3ba93a693b963a64363b261b2a372b3526352a342b261425176215421b321432161b021b0b960426071206120b210321021b5a243a37260427132b261b061435142514051432164b061b021b0426061b521b5605265b154b1b261b061b05161b021303210
private theorem box23860_20_gram85_checked : box23860_20_gram85.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram81_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram85_run (by decide +kernel)

def box23860_20_gram81 : Tree 12 := .split 9 0x21532130321073857032b051405121505310 1 11 (125836842039200) box23860_20_gram82 box23860_20_gram85
private theorem box23860_20_gram81_checked : box23860_20_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram80_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram81_run box23860_20_gram81_left_eq box23860_20_gram81_right_eq box23860_20_gram82_checked box23860_20_gram85_checked

private def box23860_20_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram80_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_20_gram86_run0 : Option (Grid 12) := box23860_20_gram86_run0Rows.map Grid.ofRows
private theorem box23860_20_gram86_run0_eq : (box23860_20_gram80_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_20_gram86_run0 := by decide +kernel

private theorem box23860_20_gram86_run : box23860_20_gram80_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_20_gram86_run0 :=
  box23860_20_gram86_run0_eq

private def box23860_20_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram86_run0 0 0 1 11 (125836842039200) false).map Grid.toRows)
private def box23860_20_gram86_left : Option (Grid 12) := box23860_20_gram86_leftRows.map Grid.ofRows
private theorem box23860_20_gram86_left_eq : splitChild? row23860Orientation.signs box23860_20_gram86_run0 0 0 1 11 (125836842039200) false = box23860_20_gram86_left := by decide +kernel

private def box23860_20_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram86_run0 0 0 1 11 (125836842039200) true).map Grid.toRows)
private def box23860_20_gram86_right : Option (Grid 12) := box23860_20_gram86_rightRows.map Grid.ofRows
private theorem box23860_20_gram86_right_eq : splitChild? row23860Orientation.signs box23860_20_gram86_run0 0 0 1 11 (125836842039200) true = box23860_20_gram86_right := by decide +kernel

private def box23860_20_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram86_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_20_gram87_run0 : Option (Grid 12) := box23860_20_gram87_run0Rows.map Grid.ofRows
private theorem box23860_20_gram87_run0_eq : (box23860_20_gram86_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_20_gram87_run0 := by decide +kernel

private theorem box23860_20_gram87_run : box23860_20_gram86_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_20_gram87_run0 :=
  box23860_20_gram87_run0_eq

private def box23860_20_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram87_run0 0 0 0 5 (197420697097418) false).map Grid.toRows)
private def box23860_20_gram87_left : Option (Grid 12) := box23860_20_gram87_leftRows.map Grid.ofRows
private theorem box23860_20_gram87_left_eq : splitChild? row23860Orientation.signs box23860_20_gram87_run0 0 0 0 5 (197420697097418) false = box23860_20_gram87_left := by decide +kernel

private def box23860_20_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram87_run0 0 0 0 5 (197420697097418) true).map Grid.toRows)
private def box23860_20_gram87_right : Option (Grid 12) := box23860_20_gram87_rightRows.map Grid.ofRows
private theorem box23860_20_gram87_right_eq : splitChild? row23860Orientation.signs box23860_20_gram87_run0 0 0 0 5 (197420697097418) true = box23860_20_gram87_right := by decide +kernel

private def box23860_20_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram87_left.bind (run row23860Orientation.signs 32 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a072605242606540a3944253a243a37295626052703294b064b092b0b9604260654032107385b2534253a243a3726052b261b3514351b2514251b0514051325021505310))).map Grid.toRows)
private def box23860_20_gram88_run0 : Option (Grid 12) := box23860_20_gram88_run0Rows.map Grid.ofRows
private theorem box23860_20_gram88_run0_eq : (box23860_20_gram87_left.bind (run row23860Orientation.signs 32 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a072605242606540a3944253a243a37295626052703294b064b092b0b9604260654032107385b2534253a243a3726052b261b3514351b2514251b0514051325021505310)) = box23860_20_gram88_run0 := by decide +kernel

private def box23860_20_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram88_run0.bind (run row23860Orientation.signs 32 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a0726052))).map Grid.toRows)
private def box23860_20_gram88_run32 : Option (Grid 12) := box23860_20_gram88_run32Rows.map Grid.ofRows
private theorem box23860_20_gram88_run32_eq : (box23860_20_gram88_run0.bind (run row23860Orientation.signs 32 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a0726052)) = box23860_20_gram88_run32 := by decide +kernel

private def box23860_20_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram88_run32.bind (run row23860Orientation.signs 26 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2))).map Grid.toRows)
private def box23860_20_gram88_run64 : Option (Grid 12) := box23860_20_gram88_run64Rows.map Grid.ofRows
private theorem box23860_20_gram88_run64_eq : (box23860_20_gram88_run32.bind (run row23860Orientation.signs 26 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2)) = box23860_20_gram88_run64 := by decide +kernel

private theorem box23860_20_gram88_run : box23860_20_gram87_left.bind (run row23860Orientation.signs 90 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a072605242606540a3944253a243a37295626052703294b064b092b0b9604260654032107385b2534253a243a3726052b261b3514351b2514251b0514051325021505310) = box23860_20_gram88_run64 :=
  run_from_eq row23860Orientation.signs 32 58 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a072605242606540a3944253a243a37295626052703294b064b092b0b9604260654032107385b2534253a243a3726052b261b3514351b2514251b0514051325021505310 box23860_20_gram88_run0_eq (run_from_eq row23860Orientation.signs 32 26 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a0726052 box23860_20_gram88_run32_eq (box23860_20_gram88_run64_eq))

def box23860_20_gram88 : Tree 12 := .close 90 0x60a7a096709697a576a5a5b46094906495439043a562753294b094a0ba90a690b960ba40a640957697a573a590a4a043904376a2a07294a0a690a253a54395439043a0726052a532a54194a0a6406540a340a240a3b9a0b9a0726052ba406540a240a0b9a07260524260ba406540a243a072605242606540a3944253a243a37295626052703294b064b092b0b9604260654032107385b2534253a243a3726052b261b3514351b2514251b0514051325021505310
private theorem box23860_20_gram88_checked : box23860_20_gram88.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram87_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram88_run (by decide +kernel)

private def box23860_20_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram87_right.bind (run row23860Orientation.signs 32 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153a243a372321042532153a243a37270323210ba6442532153a243a372321042532153a243a37232107385b25342532153b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23860_20_gram89_run0 : Option (Grid 12) := box23860_20_gram89_run0Rows.map Grid.ofRows
private theorem box23860_20_gram89_run0_eq : (box23860_20_gram87_right.bind (run row23860Orientation.signs 32 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153a243a372321042532153a243a37270323210ba6442532153a243a372321042532153a243a37232107385b25342532153b3514351b251b0514051325021505310)) = box23860_20_gram89_run0 := by decide +kernel

private def box23860_20_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram89_run0.bind (run row23860Orientation.signs 32 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153))).map Grid.toRows)
private def box23860_20_gram89_run32 : Option (Grid 12) := box23860_20_gram89_run32Rows.map Grid.ofRows
private theorem box23860_20_gram89_run32_eq : (box23860_20_gram89_run0.bind (run row23860Orientation.signs 32 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153)) = box23860_20_gram89_run32 := by decide +kernel

private def box23860_20_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram89_run32.bind (run row23860Orientation.signs 16 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072))).map Grid.toRows)
private def box23860_20_gram89_run64 : Option (Grid 12) := box23860_20_gram89_run64Rows.map Grid.ofRows
private theorem box23860_20_gram89_run64_eq : (box23860_20_gram89_run32.bind (run row23860Orientation.signs 16 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072)) = box23860_20_gram89_run64 := by decide +kernel

private theorem box23860_20_gram89_run : box23860_20_gram87_right.bind (run row23860Orientation.signs 80 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153a243a372321042532153a243a37270323210ba6442532153a243a372321042532153a243a37232107385b25342532153b3514351b251b0514051325021505310) = box23860_20_gram89_run64 :=
  run_from_eq row23860Orientation.signs 32 48 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153a243a372321042532153a243a37270323210ba6442532153a243a372321042532153a243a37232107385b25342532153b3514351b251b0514051325021505310 box23860_20_gram89_run0_eq (run_from_eq row23860Orientation.signs 32 16 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153 box23860_20_gram89_run32_eq (box23860_20_gram89_run64_eq))

private def box23860_20_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram89_run64 0 0 1 11 (120201779640592) false).map Grid.toRows)
private def box23860_20_gram89_left : Option (Grid 12) := box23860_20_gram89_leftRows.map Grid.ofRows
private theorem box23860_20_gram89_left_eq : splitChild? row23860Orientation.signs box23860_20_gram89_run64 0 0 1 11 (120201779640592) false = box23860_20_gram89_left := by decide +kernel

private def box23860_20_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram89_run64 0 0 1 11 (120201779640592) true).map Grid.toRows)
private def box23860_20_gram89_right : Option (Grid 12) := box23860_20_gram89_rightRows.map Grid.ofRows
private theorem box23860_20_gram89_right_eq : splitChild? row23860Orientation.signs box23860_20_gram89_run64 0 0 1 11 (120201779640592) true = box23860_20_gram89_right := by decide +kernel

private def box23860_20_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram89_left.bind (run row23860Orientation.signs 22 0x1063604343514051634063a9a3b861b5a895a87598b3a5439543a532753254b1b351b9a094a0ba40a640a340))).map Grid.toRows)
private def box23860_20_gram90_run0 : Option (Grid 12) := box23860_20_gram90_run0Rows.map Grid.ofRows
private theorem box23860_20_gram90_run0_eq : (box23860_20_gram89_left.bind (run row23860Orientation.signs 22 0x1063604343514051634063a9a3b861b5a895a87598b3a5439543a532753254b1b351b9a094a0ba40a640a340)) = box23860_20_gram90_run0 := by decide +kernel

private theorem box23860_20_gram90_run : box23860_20_gram89_left.bind (run row23860Orientation.signs 22 0x1063604343514051634063a9a3b861b5a895a87598b3a5439543a532753254b1b351b9a094a0ba40a640a340) = box23860_20_gram90_run0 :=
  box23860_20_gram90_run0_eq

def box23860_20_gram90 : Tree 12 := .close 22 0x1063604343514051634063a9a3b861b5a895a87598b3a5439543a532753254b1b351b9a094a0ba40a640a340
private theorem box23860_20_gram90_checked : box23860_20_gram90.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram89_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram90_run (by decide +kernel)

private def box23860_20_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram89_right.bind (run row23860Orientation.signs 15 0x906490434351405194b064b094a0b96060a99043a07254b1b05194a0a640))).map Grid.toRows)
private def box23860_20_gram91_run0 : Option (Grid 12) := box23860_20_gram91_run0Rows.map Grid.ofRows
private theorem box23860_20_gram91_run0_eq : (box23860_20_gram89_right.bind (run row23860Orientation.signs 15 0x906490434351405194b064b094a0b96060a99043a07254b1b05194a0a640)) = box23860_20_gram91_run0 := by decide +kernel

private theorem box23860_20_gram91_run : box23860_20_gram89_right.bind (run row23860Orientation.signs 15 0x906490434351405194b064b094a0b96060a99043a07254b1b05194a0a640) = box23860_20_gram91_run0 :=
  box23860_20_gram91_run0_eq

def box23860_20_gram91 : Tree 12 := .close 15 0x906490434351405194b064b094a0b96060a99043a07254b1b05194a0a640
private theorem box23860_20_gram91_checked : box23860_20_gram91.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram89_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram91_run (by decide +kernel)

def box23860_20_gram89 : Tree 12 := .split 80 0xa3b9957697a573a5a5439543a243a04376a2a072a532ba40a640a3b9a243a072a2b094a0a690ba40a3b9a072a6b0a3b0a2b0a0b964b061b0ba40a0b9a0b194b0b960ba40a1b4a072956260527032ba403210a543a24365b2a372a07242532153a243a372321042532153a243a37270323210ba6442532153a243a372321042532153a243a37232107385b25342532153b3514351b251b0514051325021505310 1 11 (120201779640592) box23860_20_gram90 box23860_20_gram91
private theorem box23860_20_gram89_checked : box23860_20_gram89.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram87_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram89_run box23860_20_gram89_left_eq box23860_20_gram89_right_eq box23860_20_gram90_checked box23860_20_gram91_checked

def box23860_20_gram87 : Tree 12 := .split 1 0x54b1 0 5 (197420697097418) box23860_20_gram88 box23860_20_gram89
private theorem box23860_20_gram87_checked : box23860_20_gram87.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram86_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram87_run box23860_20_gram87_left_eq box23860_20_gram87_right_eq box23860_20_gram88_checked box23860_20_gram89_checked

private def box23860_20_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram86_right.bind (run row23860Orientation.signs 19 0x21b52153a243a372b261321021b542532153b261321021b52153b2614351405161b554b1b051))).map Grid.toRows)
private def box23860_20_gram92_run0 : Option (Grid 12) := box23860_20_gram92_run0Rows.map Grid.ofRows
private theorem box23860_20_gram92_run0_eq : (box23860_20_gram86_right.bind (run row23860Orientation.signs 19 0x21b52153a243a372b261321021b542532153b261321021b52153b2614351405161b554b1b051)) = box23860_20_gram92_run0 := by decide +kernel

private theorem box23860_20_gram92_run : box23860_20_gram86_right.bind (run row23860Orientation.signs 19 0x21b52153a243a372b261321021b542532153b261321021b52153b2614351405161b554b1b051) = box23860_20_gram92_run0 :=
  box23860_20_gram92_run0_eq

private def box23860_20_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram92_run0 0 0 0 5 (197420697097418) false).map Grid.toRows)
private def box23860_20_gram92_left : Option (Grid 12) := box23860_20_gram92_leftRows.map Grid.ofRows
private theorem box23860_20_gram92_left_eq : splitChild? row23860Orientation.signs box23860_20_gram92_run0 0 0 0 5 (197420697097418) false = box23860_20_gram92_left := by decide +kernel

private def box23860_20_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram92_run0 0 0 0 5 (197420697097418) true).map Grid.toRows)
private def box23860_20_gram92_right : Option (Grid 12) := box23860_20_gram92_rightRows.map Grid.ofRows
private theorem box23860_20_gram92_right_eq : splitChild? row23860Orientation.signs box23860_20_gram92_run0 0 0 0 5 (197420697097418) true = box23860_20_gram92_right := by decide +kernel

private def box23860_20_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram92_left.bind (run row23860Orientation.signs 32 0x109391434391943191b0b9a094a0ba409130a0b990a49043a07294b091b094a0b960ba4090b3a243a072a2b0ba403210a3b9a0b921b5a394a07294b0b9604260ba4090b34253a243a372a07260527032b2614251b96042606540321021b57385b253a243a3726052b2614261b3514351b051405161b042503250215065405310))).map Grid.toRows)
private def box23860_20_gram93_run0 : Option (Grid 12) := box23860_20_gram93_run0Rows.map Grid.ofRows
private theorem box23860_20_gram93_run0_eq : (box23860_20_gram92_left.bind (run row23860Orientation.signs 32 0x109391434391943191b0b9a094a0ba409130a0b990a49043a07294b091b094a0b960ba4090b3a243a072a2b0ba403210a3b9a0b921b5a394a07294b0b9604260ba4090b34253a243a372a07260527032b2614251b96042606540321021b57385b253a243a3726052b2614261b3514351b051405161b042503250215065405310)) = box23860_20_gram93_run0 := by decide +kernel

private def box23860_20_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram93_run0.bind (run row23860Orientation.signs 32 0x109391434391943191b0b9a094a0ba409130a0b990a49043a07294b091b094a0b960ba4090b3a243a072a2b0ba403210a3b9a0b921b5a394a07294b0b9604260))).map Grid.toRows)
private def box23860_20_gram93_run32 : Option (Grid 12) := box23860_20_gram93_run32Rows.map Grid.ofRows
private theorem box23860_20_gram93_run32_eq : (box23860_20_gram93_run0.bind (run row23860Orientation.signs 32 0x109391434391943191b0b9a094a0ba409130a0b990a49043a07294b091b094a0b960ba4090b3a243a072a2b0ba403210a3b9a0b921b5a394a07294b0b9604260)) = box23860_20_gram93_run32 := by decide +kernel

private theorem box23860_20_gram93_run : box23860_20_gram92_left.bind (run row23860Orientation.signs 64 0x109391434391943191b0b9a094a0ba409130a0b990a49043a07294b091b094a0b960ba4090b3a243a072a2b0ba403210a3b9a0b921b5a394a07294b0b9604260ba4090b34253a243a372a07260527032b2614251b96042606540321021b57385b253a243a3726052b2614261b3514351b051405161b042503250215065405310) = box23860_20_gram93_run32 :=
  run_from_eq row23860Orientation.signs 32 32 0x109391434391943191b0b9a094a0ba409130a0b990a49043a07294b091b094a0b960ba4090b3a243a072a2b0ba403210a3b9a0b921b5a394a07294b0b9604260ba4090b34253a243a372a07260527032b2614251b96042606540321021b57385b253a243a3726052b2614261b3514351b051405161b042503250215065405310 box23860_20_gram93_run0_eq (box23860_20_gram93_run32_eq)

def box23860_20_gram93 : Tree 12 := .close 64 0x109391434391943191b0b9a094a0ba409130a0b990a49043a07294b091b094a0b960ba4090b3a243a072a2b0ba403210a3b9a0b921b5a394a07294b0b9604260ba4090b34253a243a372a07260527032b2614251b96042606540321021b57385b253a243a3726052b2614261b3514351b051405161b042503250215065405310
private theorem box23860_20_gram93_checked : box23860_20_gram93.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram92_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram93_run (by decide +kernel)

private def box23860_20_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram92_right.bind (run row23860Orientation.signs 32 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072605270327681426171203210425371532153a24365b2a3727032b261426132107385b25342532153a243a3724261b3514351b051405161b04250215053103210))).map Grid.toRows)
private def box23860_20_gram94_run0 : Option (Grid 12) := box23860_20_gram94_run0Rows.map Grid.ofRows
private theorem box23860_20_gram94_run0_eq : (box23860_20_gram92_right.bind (run row23860Orientation.signs 32 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072605270327681426171203210425371532153a24365b2a3727032b261426132107385b25342532153a243a3724261b3514351b051405161b04250215053103210)) = box23860_20_gram94_run0 := by decide +kernel

private def box23860_20_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram94_run0.bind (run row23860Orientation.signs 32 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072))).map Grid.toRows)
private def box23860_20_gram94_run32 : Option (Grid 12) := box23860_20_gram94_run32Rows.map Grid.ofRows
private theorem box23860_20_gram94_run32_eq : (box23860_20_gram94_run0.bind (run row23860Orientation.signs 32 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072)) = box23860_20_gram94_run32 := by decide +kernel

private def box23860_20_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram94_run32.bind (run row23860Orientation.signs 26 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9))).map Grid.toRows)
private def box23860_20_gram94_run64 : Option (Grid 12) := box23860_20_gram94_run64Rows.map Grid.ofRows
private theorem box23860_20_gram94_run64_eq : (box23860_20_gram94_run32.bind (run row23860Orientation.signs 26 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9)) = box23860_20_gram94_run64 := by decide +kernel

private theorem box23860_20_gram94_run : box23860_20_gram92_right.bind (run row23860Orientation.signs 90 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072605270327681426171203210425371532153a24365b2a3727032b261426132107385b25342532153a243a3724261b3514351b051405161b04250215053103210) = box23860_20_gram94_run64 :=
  run_from_eq row23860Orientation.signs 32 58 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072605270327681426171203210425371532153a24365b2a3727032b261426132107385b25342532153a243a3724261b3514351b051405161b04250215053103210 box23860_20_gram94_run0_eq (run_from_eq row23860Orientation.signs 32 26 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072 box23860_20_gram94_run32_eq (box23860_20_gram94_run64_eq))

def box23860_20_gram94 : Tree 12 := .close 90 0xa354a593549394a043a0a340a3b9a0b9957697a576a5a5439543904376a2a072a5327532b9a094a0a690b960ba40a640a340a3b9957697a573a5a253a5439043a0729562a532a2b092b094a0ba40a3b9a0b9a07294b0a2b0ba40a0b9a0727032762161b0b960ba4032102153a543a243a372a072605270327681426171203210425371532153a24365b2a3727032b261426132107385b25342532153a243a3724261b3514351b051405161b04250215053103210
private theorem box23860_20_gram94_checked : box23860_20_gram94.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram92_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram94_run (by decide +kernel)

def box23860_20_gram92 : Tree 12 := .split 19 0x21b52153a243a372b261321021b542532153b261321021b52153b2614351405161b554b1b051 0 5 (197420697097418) box23860_20_gram93 box23860_20_gram94
private theorem box23860_20_gram92_checked : box23860_20_gram92.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram86_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram92_run box23860_20_gram92_left_eq box23860_20_gram92_right_eq box23860_20_gram93_checked box23860_20_gram94_checked

def box23860_20_gram86 : Tree 12 := .split 2 0x73855310 1 11 (125836842039200) box23860_20_gram87 box23860_20_gram92
private theorem box23860_20_gram86_checked : box23860_20_gram86.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram80_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram86_run box23860_20_gram86_left_eq box23860_20_gram86_right_eq box23860_20_gram87_checked box23860_20_gram92_checked

def box23860_20_gram80 : Tree 12 := .split 4 0x61b5654054b143b1 0 5 (187174434033530) box23860_20_gram81 box23860_20_gram86
theorem box23860_20_gram80_checked : box23860_20_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram79_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram80_run box23860_20_gram80_left_eq box23860_20_gram80_right_eq box23860_20_gram81_checked box23860_20_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
