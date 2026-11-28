module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram139_left.bind (run row23072Orientation.signs 15 0x61b5605271206510705161b0712061b5738565b2b251b051805121505310))).map Grid.toRows)
private def box23072_15_gram140_run0 : Option (Grid 12) := box23072_15_gram140_run0Rows.map Grid.ofRows
private theorem box23072_15_gram140_run0_eq : (box23072_15_gram139_left.bind (run row23072Orientation.signs 15 0x61b5605271206510705161b0712061b5738565b2b251b051805121505310)) = box23072_15_gram140_run0 := by decide +kernel

private theorem box23072_15_gram140_run : box23072_15_gram139_left.bind (run row23072Orientation.signs 15 0x61b5605271206510705161b0712061b5738565b2b251b051805121505310) = box23072_15_gram140_run0 :=
  box23072_15_gram140_run0_eq

private def box23072_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram140_run0 0 0 1 11 (136711083994814) false).map Grid.toRows)
private def box23072_15_gram140_left : Option (Grid 12) := box23072_15_gram140_leftRows.map Grid.ofRows
private theorem box23072_15_gram140_left_eq : splitChild? row23072Orientation.signs box23072_15_gram140_run0 0 0 1 11 (136711083994814) false = box23072_15_gram140_left := by decide +kernel

private def box23072_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram140_run0 0 0 1 11 (136711083994814) true).map Grid.toRows)
private def box23072_15_gram140_right : Option (Grid 12) := box23072_15_gram140_rightRows.map Grid.ofRows
private theorem box23072_15_gram140_right_eq : splitChild? row23072Orientation.signs box23072_15_gram140_run0 0 0 1 11 (136711083994814) true = box23072_15_gram140_right := by decide +kernel

private def box23072_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram140_left.bind (run row23072Orientation.signs 9 0x40616490a16440616490867161b061b5b051))).map Grid.toRows)
private def box23072_15_gram141_run0 : Option (Grid 12) := box23072_15_gram141_run0Rows.map Grid.ofRows
private theorem box23072_15_gram141_run0_eq : (box23072_15_gram140_left.bind (run row23072Orientation.signs 9 0x40616490a16440616490867161b061b5b051)) = box23072_15_gram141_run0 := by decide +kernel

private theorem box23072_15_gram141_run : box23072_15_gram140_left.bind (run row23072Orientation.signs 9 0x40616490a16440616490867161b061b5b051) = box23072_15_gram141_run0 :=
  box23072_15_gram141_run0_eq

private def box23072_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram141_run0 0 0 0 5 (177467398948010) false).map Grid.toRows)
private def box23072_15_gram141_left : Option (Grid 12) := box23072_15_gram141_leftRows.map Grid.ofRows
private theorem box23072_15_gram141_left_eq : splitChild? row23072Orientation.signs box23072_15_gram141_run0 0 0 0 5 (177467398948010) false = box23072_15_gram141_left := by decide +kernel

private def box23072_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram141_run0 0 0 0 5 (177467398948010) true).map Grid.toRows)
private def box23072_15_gram141_right : Option (Grid 12) := box23072_15_gram141_rightRows.map Grid.ofRows
private theorem box23072_15_gram141_right_eq : splitChild? row23072Orientation.signs box23072_15_gram141_run0 0 0 0 5 (177467398948010) true = box23072_15_gram141_right := by decide +kernel

private def box23072_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram141_left.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2b3526052b73275327132a861b761b2614061b25161b0b4906490b960735021307120321021b573857153705365b2b3526052b261b351b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram142_run0 : Option (Grid 12) := box23072_15_gram142_run0Rows.map Grid.ofRows
private theorem box23072_15_gram142_run0_eq : (box23072_15_gram141_left.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2b3526052b73275327132a861b761b2614061b25161b0b4906490b960735021307120321021b573857153705365b2b3526052b261b351b251b051325021505310)) = box23072_15_gram142_run0 := by decide +kernel

private def box23072_15_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram142_run0.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2))).map Grid.toRows)
private def box23072_15_gram142_run32 : Option (Grid 12) := box23072_15_gram142_run32Rows.map Grid.ofRows
private theorem box23072_15_gram142_run32_eq : (box23072_15_gram142_run0.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2)) = box23072_15_gram142_run32 := by decide +kernel

private def box23072_15_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram142_run32.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71ba))).map Grid.toRows)
private def box23072_15_gram142_run64 : Option (Grid 12) := box23072_15_gram142_run64Rows.map Grid.ofRows
private theorem box23072_15_gram142_run64_eq : (box23072_15_gram142_run32.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71ba)) = box23072_15_gram142_run64 := by decide +kernel

private def box23072_15_gram142_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram142_run64.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b960))).map Grid.toRows)
private def box23072_15_gram142_run96 : Option (Grid 12) := box23072_15_gram142_run96Rows.map Grid.ofRows
private theorem box23072_15_gram142_run96_eq : (box23072_15_gram142_run64.bind (run row23072Orientation.signs 32 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b960)) = box23072_15_gram142_run96 := by decide +kernel

private def box23072_15_gram142_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram142_run96.bind (run row23072Orientation.signs 6 0x431040ba4396a07670646471))).map Grid.toRows)
private def box23072_15_gram142_run128 : Option (Grid 12) := box23072_15_gram142_run128Rows.map Grid.ofRows
private theorem box23072_15_gram142_run128_eq : (box23072_15_gram142_run96.bind (run row23072Orientation.signs 6 0x431040ba4396a07670646471)) = box23072_15_gram142_run128 := by decide +kernel

private theorem box23072_15_gram142_run : box23072_15_gram141_left.bind (run row23072Orientation.signs 134 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2b3526052b73275327132a861b761b2614061b25161b0b4906490b960735021307120321021b573857153705365b2b3526052b261b351b251b051325021505310) = box23072_15_gram142_run128 :=
  run_from_eq row23072Orientation.signs 32 102 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2b3526052b73275327132a861b761b2614061b25161b0b4906490b960735021307120321021b573857153705365b2b3526052b261b351b251b051325021505310 box23072_15_gram142_run0_eq (run_from_eq row23072Orientation.signs 32 70 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2 box23072_15_gram142_run32_eq (run_from_eq row23072Orientation.signs 32 38 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71ba box23072_15_gram142_run64_eq (run_from_eq row23072Orientation.signs 32 6 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b960 box23072_15_gram142_run96_eq (box23072_15_gram142_run128_eq))))

def box23072_15_gram142 : Tree 12 := .close 134 0x431040ba4396a07670646471746140617641a6b0b4906490b960712074ba71baa087b7a4a164a06490b3b352635260527461b261b06140614351b2517051b7217621b32161b0b4906490b96021307120321074ba71bab7a4a16490b365b2b3526052753254b17461b261b0614061b251b7217621b321732161b0b4906490b960b46021307120321074ba71baa187b7a4a164716490b365b2b3526052b732a8617461b261b0614061b2517621b321732161b0b4906490b960b46021307120321074ba71baa1877385a16465b2b3526052b73275327132a861b761b2614061b25161b0b4906490b960735021307120321021b573857153705365b2b3526052b261b351b251b051325021505310
private theorem box23072_15_gram142_checked : box23072_15_gram142.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram141_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram142_run (by decide +kernel)

private def box23072_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram141_right.bind (run row23072Orientation.signs 22 0x213071203210a187a1647132a861b490649021307120321061b0b9602130321073857032b051325021505310))).map Grid.toRows)
private def box23072_15_gram143_run0 : Option (Grid 12) := box23072_15_gram143_run0Rows.map Grid.ofRows
private theorem box23072_15_gram143_run0_eq : (box23072_15_gram141_right.bind (run row23072Orientation.signs 22 0x213071203210a187a1647132a861b490649021307120321061b0b9602130321073857032b051325021505310)) = box23072_15_gram143_run0 := by decide +kernel

private theorem box23072_15_gram143_run : box23072_15_gram141_right.bind (run row23072Orientation.signs 22 0x213071203210a187a1647132a861b490649021307120321061b0b9602130321073857032b051325021505310) = box23072_15_gram143_run0 :=
  box23072_15_gram143_run0_eq

private def box23072_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram143_run0 0 0 1 11 (126027612790693) false).map Grid.toRows)
private def box23072_15_gram143_left : Option (Grid 12) := box23072_15_gram143_leftRows.map Grid.ofRows
private theorem box23072_15_gram143_left_eq : splitChild? row23072Orientation.signs box23072_15_gram143_run0 0 0 1 11 (126027612790693) false = box23072_15_gram143_left := by decide +kernel

private def box23072_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram143_run0 0 0 1 11 (126027612790693) true).map Grid.toRows)
private def box23072_15_gram143_right : Option (Grid 12) := box23072_15_gram143_rightRows.map Grid.ofRows
private theorem box23072_15_gram143_right_eq : splitChild? row23072Orientation.signs box23072_15_gram143_run0 0 0 1 11 (126027612790693) true = box23072_15_gram143_right := by decide +kernel

private def box23072_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram143_left.bind (run row23072Orientation.signs 25 0x7061a187a164716474614061762161b0649074ba71baa187a164605265b1a861b76161b0b490b96071ba61b5b781b761b051))).map Grid.toRows)
private def box23072_15_gram144_run0 : Option (Grid 12) := box23072_15_gram144_run0Rows.map Grid.ofRows
private theorem box23072_15_gram144_run0_eq : (box23072_15_gram143_left.bind (run row23072Orientation.signs 25 0x7061a187a164716474614061762161b0649074ba71baa187a164605265b1a861b76161b0b490b96071ba61b5b781b761b051)) = box23072_15_gram144_run0 := by decide +kernel

private theorem box23072_15_gram144_run : box23072_15_gram143_left.bind (run row23072Orientation.signs 25 0x7061a187a164716474614061762161b0649074ba71baa187a164605265b1a861b76161b0b490b96071ba61b5b781b761b051) = box23072_15_gram144_run0 :=
  box23072_15_gram144_run0_eq

private def box23072_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram144_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23072_15_gram144_left : Option (Grid 12) := box23072_15_gram144_leftRows.map Grid.ofRows
private theorem box23072_15_gram144_left_eq : splitChild? row23072Orientation.signs box23072_15_gram144_run0 0 0 0 5 (182839308731581) false = box23072_15_gram144_left := by decide +kernel

private def box23072_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram144_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23072_15_gram144_right : Option (Grid 12) := box23072_15_gram144_rightRows.map Grid.ofRows
private theorem box23072_15_gram144_right_eq : splitChild? row23072Orientation.signs box23072_15_gram144_run0 0 0 0 5 (182839308731581) true = box23072_15_gram144_right := by decide +kernel

private def box23072_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram144_left.bind (run row23072Orientation.signs 32 0xb1a7a187b7a4a1647164b7327461b25176217321a6b064907120321074ba71ba21b5738590b361b2a072b3526052b7327532a2b1a0b1b261a261b351b251b051b490b96073503250215065105310))).map Grid.toRows)
private def box23072_15_gram145_run0 : Option (Grid 12) := box23072_15_gram145_run0Rows.map Grid.ofRows
private theorem box23072_15_gram145_run0_eq : (box23072_15_gram144_left.bind (run row23072Orientation.signs 32 0xb1a7a187b7a4a1647164b7327461b25176217321a6b064907120321074ba71ba21b5738590b361b2a072b3526052b7327532a2b1a0b1b261a261b351b251b051b490b96073503250215065105310)) = box23072_15_gram145_run0 := by decide +kernel

private def box23072_15_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram145_run0.bind (run row23072Orientation.signs 7 0xb1a7a187b7a4a1647164b7327461))).map Grid.toRows)
private def box23072_15_gram145_run32 : Option (Grid 12) := box23072_15_gram145_run32Rows.map Grid.ofRows
private theorem box23072_15_gram145_run32_eq : (box23072_15_gram145_run0.bind (run row23072Orientation.signs 7 0xb1a7a187b7a4a1647164b7327461)) = box23072_15_gram145_run32 := by decide +kernel

private theorem box23072_15_gram145_run : box23072_15_gram144_left.bind (run row23072Orientation.signs 39 0xb1a7a187b7a4a1647164b7327461b25176217321a6b064907120321074ba71ba21b5738590b361b2a072b3526052b7327532a2b1a0b1b261a261b351b251b051b490b96073503250215065105310) = box23072_15_gram145_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0xb1a7a187b7a4a1647164b7327461b25176217321a6b064907120321074ba71ba21b5738590b361b2a072b3526052b7327532a2b1a0b1b261a261b351b251b051b490b96073503250215065105310 box23072_15_gram145_run0_eq (box23072_15_gram145_run32_eq)

def box23072_15_gram145 : Tree 12 := .close 39 0xb1a7a187b7a4a1647164b7327461b25176217321a6b064907120321074ba71ba21b5738590b361b2a072b3526052b7327532a2b1a0b1b261a261b351b251b051b490b96073503250215065105310
private theorem box23072_15_gram145_checked : box23072_15_gram145.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram145_run (by decide +kernel)

private def box23072_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram144_right.bind (run row23072Orientation.signs 32 0x764074ba4061b721762161b0b4906490b96071bab7a4a16490b36052b732746140617621732161b0b4906490b960b46071203210738590b365b260527532b261b351b251b051b960215065105310))).map Grid.toRows)
private def box23072_15_gram146_run0 : Option (Grid 12) := box23072_15_gram146_run0Rows.map Grid.ofRows
private theorem box23072_15_gram146_run0_eq : (box23072_15_gram144_right.bind (run row23072Orientation.signs 32 0x764074ba4061b721762161b0b4906490b96071bab7a4a16490b36052b732746140617621732161b0b4906490b960b46071203210738590b365b260527532b261b351b251b051b960215065105310)) = box23072_15_gram146_run0 := by decide +kernel

private def box23072_15_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram146_run0.bind (run row23072Orientation.signs 7 0x764074ba4061b721762161b0b490))).map Grid.toRows)
private def box23072_15_gram146_run32 : Option (Grid 12) := box23072_15_gram146_run32Rows.map Grid.ofRows
private theorem box23072_15_gram146_run32_eq : (box23072_15_gram146_run0.bind (run row23072Orientation.signs 7 0x764074ba4061b721762161b0b490)) = box23072_15_gram146_run32 := by decide +kernel

private theorem box23072_15_gram146_run : box23072_15_gram144_right.bind (run row23072Orientation.signs 39 0x764074ba4061b721762161b0b4906490b96071bab7a4a16490b36052b732746140617621732161b0b4906490b960b46071203210738590b365b260527532b261b351b251b051b960215065105310) = box23072_15_gram146_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0x764074ba4061b721762161b0b4906490b96071bab7a4a16490b36052b732746140617621732161b0b4906490b960b46071203210738590b365b260527532b261b351b251b051b960215065105310 box23072_15_gram146_run0_eq (box23072_15_gram146_run32_eq)

def box23072_15_gram146 : Tree 12 := .close 39 0x764074ba4061b721762161b0b4906490b96071bab7a4a16490b36052b732746140617621732161b0b4906490b960b46071203210738590b365b260527532b261b351b251b051b960215065105310
private theorem box23072_15_gram146_checked : box23072_15_gram146.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram146_run (by decide +kernel)

def box23072_15_gram144 : Tree 12 := .split 25 0x7061a187a164716474614061762161b0649074ba71baa187a164605265b1a861b76161b0b490b96071ba61b5b781b761b051 0 5 (182839308731581) box23072_15_gram145 box23072_15_gram146
private theorem box23072_15_gram144_checked : box23072_15_gram144.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram144_run box23072_15_gram144_left_eq box23072_15_gram144_right_eq box23072_15_gram145_checked box23072_15_gram146_checked

private def box23072_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram143_right.bind (run row23072Orientation.signs 32 0x74ba7461b721762161b021b0b4906490b9607120b21071baa18721b5b7a4a164716490b3b3526052b781a8617461b2614061b251762161b0b4906490b960b4607120321074ba71ba61b521b590b365b2b352605265b1b781b761b2614061b351b251b05161b0))).map Grid.toRows)
private def box23072_15_gram147_run0 : Option (Grid 12) := box23072_15_gram147_run0Rows.map Grid.ofRows
private theorem box23072_15_gram147_run0_eq : (box23072_15_gram143_right.bind (run row23072Orientation.signs 32 0x74ba7461b721762161b021b0b4906490b9607120b21071baa18721b5b7a4a164716490b3b3526052b781a8617461b2614061b251762161b0b4906490b960b4607120321074ba71ba61b521b590b365b2b352605265b1b781b761b2614061b351b251b05161b0)) = box23072_15_gram147_run0 := by decide +kernel

private def box23072_15_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram147_run0.bind (run row23072Orientation.signs 19 0x74ba7461b721762161b021b0b4906490b9607120b21071baa18721b5b7a4a164716490b3b352))).map Grid.toRows)
private def box23072_15_gram147_run32 : Option (Grid 12) := box23072_15_gram147_run32Rows.map Grid.ofRows
private theorem box23072_15_gram147_run32_eq : (box23072_15_gram147_run0.bind (run row23072Orientation.signs 19 0x74ba7461b721762161b021b0b4906490b9607120b21071baa18721b5b7a4a164716490b3b352)) = box23072_15_gram147_run32 := by decide +kernel

private theorem box23072_15_gram147_run : box23072_15_gram143_right.bind (run row23072Orientation.signs 51 0x74ba7461b721762161b021b0b4906490b9607120b21071baa18721b5b7a4a164716490b3b3526052b781a8617461b2614061b251762161b0b4906490b960b4607120321074ba71ba61b521b590b365b2b352605265b1b781b761b2614061b351b251b05161b0) = box23072_15_gram147_run32 :=
  run_from_eq row23072Orientation.signs 32 19 0x74ba7461b721762161b021b0b4906490b9607120b21071baa18721b5b7a4a164716490b3b3526052b781a8617461b2614061b251762161b0b4906490b960b4607120321074ba71ba61b521b590b365b2b352605265b1b781b761b2614061b351b251b05161b0 box23072_15_gram147_run0_eq (box23072_15_gram147_run32_eq)

def box23072_15_gram147 : Tree 12 := .close 51 0x74ba7461b721762161b021b0b4906490b9607120b21071baa18721b5b7a4a164716490b3b3526052b781a8617461b2614061b251762161b0b4906490b960b4607120321074ba71ba61b521b590b365b2b352605265b1b781b761b2614061b351b251b05161b0
private theorem box23072_15_gram147_checked : box23072_15_gram147.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram147_run (by decide +kernel)

def box23072_15_gram143 : Tree 12 := .split 22 0x213071203210a187a1647132a861b490649021307120321061b0b9602130321073857032b051325021505310 1 11 (126027612790693) box23072_15_gram144 box23072_15_gram147
private theorem box23072_15_gram143_checked : box23072_15_gram143.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram143_run box23072_15_gram143_left_eq box23072_15_gram143_right_eq box23072_15_gram144_checked box23072_15_gram147_checked

def box23072_15_gram141 : Tree 12 := .split 9 0x40616490a16440616490867161b061b5b051 0 5 (177467398948010) box23072_15_gram142 box23072_15_gram143
private theorem box23072_15_gram141_checked : box23072_15_gram141.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram140_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram141_run box23072_15_gram141_left_eq box23072_15_gram141_right_eq box23072_15_gram142_checked box23072_15_gram143_checked

private def box23072_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram140_right.bind (run row23072Orientation.signs 29 0x10b3b352b26121b061205310b210321021b5b261502121b0612021b5b26121b061b521b565b2b26161b061b521b5b25365b2b261b351b251b051))).map Grid.toRows)
private def box23072_15_gram148_run0 : Option (Grid 12) := box23072_15_gram148_run0Rows.map Grid.ofRows
private theorem box23072_15_gram148_run0_eq : (box23072_15_gram140_right.bind (run row23072Orientation.signs 29 0x10b3b352b26121b061205310b210321021b5b261502121b0612021b5b26121b061b521b565b2b26161b061b521b5b25365b2b261b351b251b051)) = box23072_15_gram148_run0 := by decide +kernel

private theorem box23072_15_gram148_run : box23072_15_gram140_right.bind (run row23072Orientation.signs 29 0x10b3b352b26121b061205310b210321021b5b261502121b0612021b5b26121b061b521b565b2b26161b061b521b5b25365b2b261b351b251b051) = box23072_15_gram148_run0 :=
  box23072_15_gram148_run0_eq

def box23072_15_gram148 : Tree 12 := .close 29 0x10b3b352b26121b061205310b210321021b5b261502121b0612021b5b26121b061b521b565b2b26161b061b521b5b25365b2b261b351b251b051
private theorem box23072_15_gram148_checked : box23072_15_gram148.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram148_run (by decide +kernel)

def box23072_15_gram140 : Tree 12 := .split 15 0x61b5605271206510705161b0712061b5738565b2b251b051805121505310 1 11 (136711083994814) box23072_15_gram141 box23072_15_gram148
theorem box23072_15_gram140_checked : box23072_15_gram140.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram140_run box23072_15_gram140_left_eq box23072_15_gram140_right_eq box23072_15_gram141_checked box23072_15_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
