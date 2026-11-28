module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09.Bounds

/-! # Gram checks for row 23072 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram0_right.bind (run row23072Orientation.signs 17 0x32102153502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_9_gram36_run0 : Option (Grid 12) := box23072_9_gram36_run0Rows.map Grid.ofRows
private theorem box23072_9_gram36_run0_eq : (box23072_9_gram0_right.bind (run row23072Orientation.signs 17 0x32102153502121303210215321303210215321303210215321303210215321303210)) = box23072_9_gram36_run0 := by decide +kernel

private theorem box23072_9_gram36_run : box23072_9_gram0_right.bind (run row23072Orientation.signs 17 0x32102153502121303210215321303210215321303210215321303210215321303210) = box23072_9_gram36_run0 :=
  box23072_9_gram36_run0_eq

private def box23072_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram36_run0 0 0 1 11 (160649832626973) false).map Grid.toRows)
private def box23072_9_gram36_left : Option (Grid 12) := box23072_9_gram36_leftRows.map Grid.ofRows
private theorem box23072_9_gram36_left_eq : splitChild? row23072Orientation.signs box23072_9_gram36_run0 0 0 1 11 (160649832626973) false = box23072_9_gram36_left := by decide +kernel

private def box23072_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram36_run0 0 0 1 11 (160649832626973) true).map Grid.toRows)
private def box23072_9_gram36_right : Option (Grid 12) := box23072_9_gram36_rightRows.map Grid.ofRows
private theorem box23072_9_gram36_right_eq : splitChild? row23072Orientation.signs box23072_9_gram36_run0 0 0 1 11 (160649832626973) true = box23072_9_gram36_right := by decide +kernel

private theorem box23072_9_gram37_run : box23072_9_gram36_left.bind (run row23072Orientation.signs 0 0x0) = box23072_9_gram36_left :=
  run_from_zero row23072Orientation.signs 0 box23072_9_gram36_left

private def box23072_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram36_left 0 0 0 5 (164496330723980) false).map Grid.toRows)
private def box23072_9_gram37_left : Option (Grid 12) := box23072_9_gram37_leftRows.map Grid.ofRows
private theorem box23072_9_gram37_left_eq : splitChild? row23072Orientation.signs box23072_9_gram36_left 0 0 0 5 (164496330723980) false = box23072_9_gram37_left := by decide +kernel

private def box23072_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram36_left 0 0 0 5 (164496330723980) true).map Grid.toRows)
private def box23072_9_gram37_right : Option (Grid 12) := box23072_9_gram37_rightRows.map Grid.ofRows
private theorem box23072_9_gram37_right_eq : splitChild? row23072Orientation.signs box23072_9_gram36_left 0 0 0 5 (164496330723980) true = box23072_9_gram37_right := by decide +kernel

private def box23072_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram37_left.bind (run row23072Orientation.signs 32 0xb760b740764074ba70baa087b7a4a06480537053b052b732a8617461b261b0614061b351b25161b0b4906490b960b460b16021502130532071206120531032107385a16471532153705360527532b061b051502161b0215021305320321061b5738565b2b251b0518051502121505310))).map Grid.toRows)
private def box23072_9_gram38_run0 : Option (Grid 12) := box23072_9_gram38_run0Rows.map Grid.ofRows
private theorem box23072_9_gram38_run0_eq : (box23072_9_gram37_left.bind (run row23072Orientation.signs 32 0xb760b740764074ba70baa087b7a4a06480537053b052b732a8617461b261b0614061b351b25161b0b4906490b960b460b16021502130532071206120531032107385a16471532153705360527532b061b051502161b0215021305320321061b5738565b2b251b0518051502121505310)) = box23072_9_gram38_run0 := by decide +kernel

private def box23072_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram38_run0.bind (run row23072Orientation.signs 24 0xb760b740764074ba70baa087b7a4a06480537053b052b732a8617461b261b0614061b351b25161b0b4906490b960b460))).map Grid.toRows)
private def box23072_9_gram38_run32 : Option (Grid 12) := box23072_9_gram38_run32Rows.map Grid.ofRows
private theorem box23072_9_gram38_run32_eq : (box23072_9_gram38_run0.bind (run row23072Orientation.signs 24 0xb760b740764074ba70baa087b7a4a06480537053b052b732a8617461b261b0614061b351b25161b0b4906490b960b460)) = box23072_9_gram38_run32 := by decide +kernel

private theorem box23072_9_gram38_run : box23072_9_gram37_left.bind (run row23072Orientation.signs 56 0xb760b740764074ba70baa087b7a4a06480537053b052b732a8617461b261b0614061b351b25161b0b4906490b960b460b16021502130532071206120531032107385a16471532153705360527532b061b051502161b0215021305320321061b5738565b2b251b0518051502121505310) = box23072_9_gram38_run32 :=
  run_from_eq row23072Orientation.signs 32 24 0xb760b740764074ba70baa087b7a4a06480537053b052b732a8617461b261b0614061b351b25161b0b4906490b960b460b16021502130532071206120531032107385a16471532153705360527532b061b051502161b0215021305320321061b5738565b2b251b0518051502121505310 box23072_9_gram38_run0_eq (box23072_9_gram38_run32_eq)

def box23072_9_gram38 : Tree 12 := .close 56 0xb760b740764074ba70baa087b7a4a06480537053b052b732a8617461b261b0614061b351b25161b0b4906490b960b460b16021502130532071206120531032107385a16471532153705360527532b061b051502161b0215021305320321061b5738565b2b251b0518051502121505310
private theorem box23072_9_gram38_checked : box23072_9_gram38.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram38_run (by decide +kernel)

private def box23072_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram37_right.bind (run row23072Orientation.signs 1 0x7385))).map Grid.toRows)
private def box23072_9_gram39_run0 : Option (Grid 12) := box23072_9_gram39_run0Rows.map Grid.ofRows
private theorem box23072_9_gram39_run0_eq : (box23072_9_gram37_right.bind (run row23072Orientation.signs 1 0x7385)) = box23072_9_gram39_run0 := by decide +kernel

private theorem box23072_9_gram39_run : box23072_9_gram37_right.bind (run row23072Orientation.signs 1 0x7385) = box23072_9_gram39_run0 :=
  box23072_9_gram39_run0_eq

private def box23072_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram39_run0 0 0 1 11 (137761094999463) false).map Grid.toRows)
private def box23072_9_gram39_left : Option (Grid 12) := box23072_9_gram39_leftRows.map Grid.ofRows
private theorem box23072_9_gram39_left_eq : splitChild? row23072Orientation.signs box23072_9_gram39_run0 0 0 1 11 (137761094999463) false = box23072_9_gram39_left := by decide +kernel

private def box23072_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram39_run0 0 0 1 11 (137761094999463) true).map Grid.toRows)
private def box23072_9_gram39_right : Option (Grid 12) := box23072_9_gram39_rightRows.map Grid.ofRows
private theorem box23072_9_gram39_right_eq : splitChild? row23072Orientation.signs box23072_9_gram39_run0 0 0 1 11 (137761094999463) true = box23072_9_gram39_right := by decide +kernel

private def box23072_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram39_left.bind (run row23072Orientation.signs 3 0x61b061b5b051))).map Grid.toRows)
private def box23072_9_gram40_run0 : Option (Grid 12) := box23072_9_gram40_run0Rows.map Grid.ofRows
private theorem box23072_9_gram40_run0_eq : (box23072_9_gram39_left.bind (run row23072Orientation.signs 3 0x61b061b5b051)) = box23072_9_gram40_run0 := by decide +kernel

private theorem box23072_9_gram40_run : box23072_9_gram39_left.bind (run row23072Orientation.signs 3 0x61b061b5b051) = box23072_9_gram40_run0 :=
  box23072_9_gram40_run0_eq

private def box23072_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram40_run0 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23072_9_gram40_left : Option (Grid 12) := box23072_9_gram40_leftRows.map Grid.ofRows
private theorem box23072_9_gram40_left_eq : splitChild? row23072Orientation.signs box23072_9_gram40_run0 0 0 0 5 (185989286465910) false = box23072_9_gram40_left := by decide +kernel

private def box23072_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram40_run0 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23072_9_gram40_right : Option (Grid 12) := box23072_9_gram40_rightRows.map Grid.ofRows
private theorem box23072_9_gram40_right_eq : splitChild? row23072Orientation.signs box23072_9_gram40_run0 0 0 0 5 (185989286465910) true = box23072_9_gram40_right := by decide +kernel

private def box23072_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram40_left.bind (run row23072Orientation.signs 32 0xa875a5b1a871712071bab7a8a187a164716476a276a1b781a871649021307120321074ba71baa287a187b7a4a1647164825376a2b781a8617461a2614061b4906490b46021307120321074baa16471537053b7818671406161b0b4906490b96021307120321061b57385705365b270626052b251b051215065105310))).map Grid.toRows)
private def box23072_9_gram41_run0 : Option (Grid 12) := box23072_9_gram41_run0Rows.map Grid.ofRows
private theorem box23072_9_gram41_run0_eq : (box23072_9_gram40_left.bind (run row23072Orientation.signs 32 0xa875a5b1a871712071bab7a8a187a164716476a276a1b781a871649021307120321074ba71baa287a187b7a4a1647164825376a2b781a8617461a2614061b4906490b46021307120321074baa16471537053b7818671406161b0b4906490b96021307120321061b57385705365b270626052b251b051215065105310)) = box23072_9_gram41_run0 := by decide +kernel

private def box23072_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram41_run0.bind (run row23072Orientation.signs 30 0xa875a5b1a871712071bab7a8a187a164716476a276a1b781a871649021307120321074ba71baa287a187b7a4a1647164825376a2b781a8617461a261))).map Grid.toRows)
private def box23072_9_gram41_run32 : Option (Grid 12) := box23072_9_gram41_run32Rows.map Grid.ofRows
private theorem box23072_9_gram41_run32_eq : (box23072_9_gram41_run0.bind (run row23072Orientation.signs 30 0xa875a5b1a871712071bab7a8a187a164716476a276a1b781a871649021307120321074ba71baa287a187b7a4a1647164825376a2b781a8617461a261)) = box23072_9_gram41_run32 := by decide +kernel

private theorem box23072_9_gram41_run : box23072_9_gram40_left.bind (run row23072Orientation.signs 62 0xa875a5b1a871712071bab7a8a187a164716476a276a1b781a871649021307120321074ba71baa287a187b7a4a1647164825376a2b781a8617461a2614061b4906490b46021307120321074baa16471537053b7818671406161b0b4906490b96021307120321061b57385705365b270626052b251b051215065105310) = box23072_9_gram41_run32 :=
  run_from_eq row23072Orientation.signs 32 30 0xa875a5b1a871712071bab7a8a187a164716476a276a1b781a871649021307120321074ba71baa287a187b7a4a1647164825376a2b781a8617461a2614061b4906490b46021307120321074baa16471537053b7818671406161b0b4906490b96021307120321061b57385705365b270626052b251b051215065105310 box23072_9_gram41_run0_eq (box23072_9_gram41_run32_eq)

def box23072_9_gram41 : Tree 12 := .close 62 0xa875a5b1a871712071bab7a8a187a164716476a276a1b781a871649021307120321074ba71baa287a187b7a4a1647164825376a2b781a8617461a2614061b4906490b46021307120321074baa16471537053b7818671406161b0b4906490b96021307120321061b57385705365b270626052b251b051215065105310
private theorem box23072_9_gram41_checked : box23072_9_gram41.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram41_run (by decide +kernel)

private def box23072_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram40_right.bind (run row23072Orientation.signs 9 0xb490b96061b573852153b051215065105310))).map Grid.toRows)
private def box23072_9_gram42_run0 : Option (Grid 12) := box23072_9_gram42_run0Rows.map Grid.ofRows
private theorem box23072_9_gram42_run0_eq : (box23072_9_gram40_right.bind (run row23072Orientation.signs 9 0xb490b96061b573852153b051215065105310)) = box23072_9_gram42_run0 := by decide +kernel

private theorem box23072_9_gram42_run : box23072_9_gram40_right.bind (run row23072Orientation.signs 9 0xb490b96061b573852153b051215065105310) = box23072_9_gram42_run0 :=
  box23072_9_gram42_run0_eq

private def box23072_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram42_run0 0 0 1 11 (126316726185708) false).map Grid.toRows)
private def box23072_9_gram42_left : Option (Grid 12) := box23072_9_gram42_leftRows.map Grid.ofRows
private theorem box23072_9_gram42_left_eq : splitChild? row23072Orientation.signs box23072_9_gram42_run0 0 0 1 11 (126316726185708) false = box23072_9_gram42_left := by decide +kernel

private def box23072_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram42_run0 0 0 1 11 (126316726185708) true).map Grid.toRows)
private def box23072_9_gram42_right : Option (Grid 12) := box23072_9_gram42_rightRows.map Grid.ofRows
private theorem box23072_9_gram42_right_eq : splitChild? row23072Orientation.signs box23072_9_gram42_run0 0 0 1 11 (126316726185708) true = box23072_9_gram42_right := by decide +kernel

private def box23072_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram42_left.bind (run row23072Orientation.signs 14 0xb4906490a16440616490b72086b18671b261406161b0b96061b5b051))).map Grid.toRows)
private def box23072_9_gram43_run0 : Option (Grid 12) := box23072_9_gram43_run0Rows.map Grid.ofRows
private theorem box23072_9_gram43_run0_eq : (box23072_9_gram42_left.bind (run row23072Orientation.signs 14 0xb4906490a16440616490b72086b18671b261406161b0b96061b5b051)) = box23072_9_gram43_run0 := by decide +kernel

private theorem box23072_9_gram43_run : box23072_9_gram42_left.bind (run row23072Orientation.signs 14 0xb4906490a16440616490b72086b18671b261406161b0b96061b5b051) = box23072_9_gram43_run0 :=
  box23072_9_gram43_run0_eq

private def box23072_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram43_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23072_9_gram43_left : Option (Grid 12) := box23072_9_gram43_leftRows.map Grid.ofRows
private theorem box23072_9_gram43_left_eq : splitChild? row23072Orientation.signs box23072_9_gram43_run0 0 0 0 5 (196735764336875) false = box23072_9_gram43_left := by decide +kernel

private def box23072_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram43_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23072_9_gram43_right : Option (Grid 12) := box23072_9_gram43_rightRows.map Grid.ofRows
private theorem box23072_9_gram43_right_eq : splitChild? row23072Orientation.signs box23072_9_gram43_run0 0 0 0 5 (196735764336875) true = box23072_9_gram43_right := by decide +kernel

private def box23072_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram43_left.bind (run row23072Orientation.signs 24 0xa875a5b1a87171baa187b7a4a1647164a8617461b4906490b960b460712074bab75360527032b351b051325021505310))).map Grid.toRows)
private def box23072_9_gram44_run0 : Option (Grid 12) := box23072_9_gram44_run0Rows.map Grid.ofRows
private theorem box23072_9_gram44_run0_eq : (box23072_9_gram43_left.bind (run row23072Orientation.signs 24 0xa875a5b1a87171baa187b7a4a1647164a8617461b4906490b960b460712074bab75360527032b351b051325021505310)) = box23072_9_gram44_run0 := by decide +kernel

private theorem box23072_9_gram44_run : box23072_9_gram43_left.bind (run row23072Orientation.signs 24 0xa875a5b1a87171baa187b7a4a1647164a8617461b4906490b960b460712074bab75360527032b351b051325021505310) = box23072_9_gram44_run0 :=
  box23072_9_gram44_run0_eq

def box23072_9_gram44 : Tree 12 := .close 24 0xa875a5b1a87171baa187b7a4a1647164a8617461b4906490b960b460712074bab75360527032b351b051325021505310
private theorem box23072_9_gram44_checked : box23072_9_gram44.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram44_run (by decide +kernel)

private def box23072_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram43_right.bind (run row23072Orientation.signs 32 0x41baa187a8757164a5b1a871a861712074ba71baa587a187b7a4716470648671a8617461762161b0b490b960712074ba71bab753215370537032b351b051325021505310))).map Grid.toRows)
private def box23072_9_gram45_run0 : Option (Grid 12) := box23072_9_gram45_run0Rows.map Grid.ofRows
private theorem box23072_9_gram45_run0_eq : (box23072_9_gram43_right.bind (run row23072Orientation.signs 32 0x41baa187a8757164a5b1a871a861712074ba71baa587a187b7a4716470648671a8617461762161b0b490b960712074ba71bab753215370537032b351b051325021505310)) = box23072_9_gram45_run0 := by decide +kernel

private def box23072_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram45_run0.bind (run row23072Orientation.signs 2 0x41baa187))).map Grid.toRows)
private def box23072_9_gram45_run32 : Option (Grid 12) := box23072_9_gram45_run32Rows.map Grid.ofRows
private theorem box23072_9_gram45_run32_eq : (box23072_9_gram45_run0.bind (run row23072Orientation.signs 2 0x41baa187)) = box23072_9_gram45_run32 := by decide +kernel

private theorem box23072_9_gram45_run : box23072_9_gram43_right.bind (run row23072Orientation.signs 34 0x41baa187a8757164a5b1a871a861712074ba71baa587a187b7a4716470648671a8617461762161b0b490b960712074ba71bab753215370537032b351b051325021505310) = box23072_9_gram45_run32 :=
  run_from_eq row23072Orientation.signs 32 2 0x41baa187a8757164a5b1a871a861712074ba71baa587a187b7a4716470648671a8617461762161b0b490b960712074ba71bab753215370537032b351b051325021505310 box23072_9_gram45_run0_eq (box23072_9_gram45_run32_eq)

def box23072_9_gram45 : Tree 12 := .close 34 0x41baa187a8757164a5b1a871a861712074ba71baa587a187b7a4716470648671a8617461762161b0b490b960712074ba71bab753215370537032b351b051325021505310
private theorem box23072_9_gram45_checked : box23072_9_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram45_run (by decide +kernel)

def box23072_9_gram43 : Tree 12 := .split 14 0xb4906490a16440616490b72086b18671b261406161b0b96061b5b051 0 5 (196735764336875) box23072_9_gram44 box23072_9_gram45
private theorem box23072_9_gram43_checked : box23072_9_gram43.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram43_run box23072_9_gram43_left_eq box23072_9_gram43_right_eq box23072_9_gram44_checked box23072_9_gram45_checked

private def box23072_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram42_right.bind (run row23072Orientation.signs 32 0x765454b1b4a1647174bab7a8a187a875a164716465b2a5b1a86176216490712074baa18721b5a16471647064b253215376818671a8617461b2614061b49064907120321074ba21b5a16471647064215376a286b17461b261a261406161b0b4906490b9607120321074ba61b521b5b753b2614061b351b05161b0))).map Grid.toRows)
private def box23072_9_gram46_run0 : Option (Grid 12) := box23072_9_gram46_run0Rows.map Grid.ofRows
private theorem box23072_9_gram46_run0_eq : (box23072_9_gram42_right.bind (run row23072Orientation.signs 32 0x765454b1b4a1647174bab7a8a187a875a164716465b2a5b1a86176216490712074baa18721b5a16471647064b253215376818671a8617461b2614061b49064907120321074ba21b5a16471647064215376a286b17461b261a261406161b0b4906490b9607120321074ba61b521b5b753b2614061b351b05161b0)) = box23072_9_gram46_run0 := by decide +kernel

private def box23072_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram46_run0.bind (run row23072Orientation.signs 29 0x765454b1b4a1647174bab7a8a187a875a164716465b2a5b1a86176216490712074baa18721b5a16471647064b253215376818671a8617461b261))).map Grid.toRows)
private def box23072_9_gram46_run32 : Option (Grid 12) := box23072_9_gram46_run32Rows.map Grid.ofRows
private theorem box23072_9_gram46_run32_eq : (box23072_9_gram46_run0.bind (run row23072Orientation.signs 29 0x765454b1b4a1647174bab7a8a187a875a164716465b2a5b1a86176216490712074baa18721b5a16471647064b253215376818671a8617461b261)) = box23072_9_gram46_run32 := by decide +kernel

private theorem box23072_9_gram46_run : box23072_9_gram42_right.bind (run row23072Orientation.signs 61 0x765454b1b4a1647174bab7a8a187a875a164716465b2a5b1a86176216490712074baa18721b5a16471647064b253215376818671a8617461b2614061b49064907120321074ba21b5a16471647064215376a286b17461b261a261406161b0b4906490b9607120321074ba61b521b5b753b2614061b351b05161b0) = box23072_9_gram46_run32 :=
  run_from_eq row23072Orientation.signs 32 29 0x765454b1b4a1647174bab7a8a187a875a164716465b2a5b1a86176216490712074baa18721b5a16471647064b253215376818671a8617461b2614061b49064907120321074ba21b5a16471647064215376a286b17461b261a261406161b0b4906490b9607120321074ba61b521b5b753b2614061b351b05161b0 box23072_9_gram46_run0_eq (box23072_9_gram46_run32_eq)

def box23072_9_gram46 : Tree 12 := .close 61 0x765454b1b4a1647174bab7a8a187a875a164716465b2a5b1a86176216490712074baa18721b5a16471647064b253215376818671a8617461b2614061b49064907120321074ba21b5a16471647064215376a286b17461b261a261406161b0b4906490b9607120321074ba61b521b5b753b2614061b351b05161b0
private theorem box23072_9_gram46_checked : box23072_9_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram46_run (by decide +kernel)

def box23072_9_gram42 : Tree 12 := .split 9 0xb490b96061b573852153b051215065105310 1 11 (126316726185708) box23072_9_gram43 box23072_9_gram46
private theorem box23072_9_gram42_checked : box23072_9_gram42.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram42_run box23072_9_gram42_left_eq box23072_9_gram42_right_eq box23072_9_gram43_checked box23072_9_gram46_checked

def box23072_9_gram40 : Tree 12 := .split 3 0x61b061b5b051 0 5 (185989286465910) box23072_9_gram41 box23072_9_gram42
private theorem box23072_9_gram40_checked : box23072_9_gram40.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram40_run box23072_9_gram40_left_eq box23072_9_gram40_right_eq box23072_9_gram41_checked box23072_9_gram42_checked

private def box23072_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram39_right.bind (run row23072Orientation.signs 12 0xb061406161b565b2b26161b061b5b25365b2b351b251b051))).map Grid.toRows)
private def box23072_9_gram47_run0 : Option (Grid 12) := box23072_9_gram47_run0Rows.map Grid.ofRows
private theorem box23072_9_gram47_run0_eq : (box23072_9_gram39_right.bind (run row23072Orientation.signs 12 0xb061406161b565b2b26161b061b5b25365b2b351b251b051)) = box23072_9_gram47_run0 := by decide +kernel

private theorem box23072_9_gram47_run : box23072_9_gram39_right.bind (run row23072Orientation.signs 12 0xb061406161b565b2b26161b061b5b25365b2b351b251b051) = box23072_9_gram47_run0 :=
  box23072_9_gram47_run0_eq

private def box23072_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram47_run0 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23072_9_gram47_left : Option (Grid 12) := box23072_9_gram47_leftRows.map Grid.ofRows
private theorem box23072_9_gram47_left_eq : splitChild? row23072Orientation.signs box23072_9_gram47_run0 0 0 0 5 (185989286465910) false = box23072_9_gram47_left := by decide +kernel

private def box23072_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram47_run0 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23072_9_gram47_right : Option (Grid 12) := box23072_9_gram47_rightRows.map Grid.ofRows
private theorem box23072_9_gram47_right_eq : splitChild? row23072Orientation.signs box23072_9_gram47_run0 0 0 0 5 (185989286465910) true = box23072_9_gram47_right := by decide +kernel

private def box23072_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram47_left.bind (run row23072Orientation.signs 32 0x764074ba70647642b73242b1746140617621b32161b021b0b4906490b960b46042607120321074ba71ba61b521b57385a164b753b253705365b270626052b761b261b351b251b051b490b96021505310))).map Grid.toRows)
private def box23072_9_gram48_run0 : Option (Grid 12) := box23072_9_gram48_run0Rows.map Grid.ofRows
private theorem box23072_9_gram48_run0_eq : (box23072_9_gram47_left.bind (run row23072Orientation.signs 32 0x764074ba70647642b73242b1746140617621b32161b021b0b4906490b960b46042607120321074ba71ba61b521b57385a164b753b253705365b270626052b761b261b351b251b051b490b96021505310)) = box23072_9_gram48_run0 := by decide +kernel

private def box23072_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram48_run0.bind (run row23072Orientation.signs 8 0x764074ba70647642b73242b174614061))).map Grid.toRows)
private def box23072_9_gram48_run32 : Option (Grid 12) := box23072_9_gram48_run32Rows.map Grid.ofRows
private theorem box23072_9_gram48_run32_eq : (box23072_9_gram48_run0.bind (run row23072Orientation.signs 8 0x764074ba70647642b73242b174614061)) = box23072_9_gram48_run32 := by decide +kernel

private theorem box23072_9_gram48_run : box23072_9_gram47_left.bind (run row23072Orientation.signs 40 0x764074ba70647642b73242b1746140617621b32161b021b0b4906490b960b46042607120321074ba71ba61b521b57385a164b753b253705365b270626052b761b261b351b251b051b490b96021505310) = box23072_9_gram48_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0x764074ba70647642b73242b1746140617621b32161b021b0b4906490b960b46042607120321074ba71ba61b521b57385a164b753b253705365b270626052b761b261b351b251b051b490b96021505310 box23072_9_gram48_run0_eq (box23072_9_gram48_run32_eq)

def box23072_9_gram48 : Tree 12 := .close 40 0x764074ba70647642b73242b1746140617621b32161b021b0b4906490b960b46042607120321074ba71ba61b521b57385a164b753b253705365b270626052b761b261b351b251b051b490b96021505310
private theorem box23072_9_gram48_checked : box23072_9_gram48.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram48_run (by decide +kernel)

private def box23072_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram47_right.bind (run row23072Orientation.signs 32 0x764074ba7064605274614061b751762161b0716465b26052712074ba61b521b57064b753b253215365b27681b261b4906490b9607120321074ba61b521b57385b753b253215365b286b17461b2614061b351b051b4906490b9605310))).map Grid.toRows)
private def box23072_9_gram49_run0 : Option (Grid 12) := box23072_9_gram49_run0Rows.map Grid.ofRows
private theorem box23072_9_gram49_run0_eq : (box23072_9_gram47_right.bind (run row23072Orientation.signs 32 0x764074ba7064605274614061b751762161b0716465b26052712074ba61b521b57064b753b253215365b27681b261b4906490b9607120321074ba61b521b57385b753b253215365b286b17461b2614061b351b051b4906490b9605310)) = box23072_9_gram49_run0 := by decide +kernel

private def box23072_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram49_run0.bind (run row23072Orientation.signs 14 0x764074ba7064605274614061b751762161b0716465b26052712074ba))).map Grid.toRows)
private def box23072_9_gram49_run32 : Option (Grid 12) := box23072_9_gram49_run32Rows.map Grid.ofRows
private theorem box23072_9_gram49_run32_eq : (box23072_9_gram49_run0.bind (run row23072Orientation.signs 14 0x764074ba7064605274614061b751762161b0716465b26052712074ba)) = box23072_9_gram49_run32 := by decide +kernel

private theorem box23072_9_gram49_run : box23072_9_gram47_right.bind (run row23072Orientation.signs 46 0x764074ba7064605274614061b751762161b0716465b26052712074ba61b521b57064b753b253215365b27681b261b4906490b9607120321074ba61b521b57385b753b253215365b286b17461b2614061b351b051b4906490b9605310) = box23072_9_gram49_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0x764074ba7064605274614061b751762161b0716465b26052712074ba61b521b57064b753b253215365b27681b261b4906490b9607120321074ba61b521b57385b753b253215365b286b17461b2614061b351b051b4906490b9605310 box23072_9_gram49_run0_eq (box23072_9_gram49_run32_eq)

def box23072_9_gram49 : Tree 12 := .close 46 0x764074ba7064605274614061b751762161b0716465b26052712074ba61b521b57064b753b253215365b27681b261b4906490b9607120321074ba61b521b57385b753b253215365b286b17461b2614061b351b051b4906490b9605310
private theorem box23072_9_gram49_checked : box23072_9_gram49.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram49_run (by decide +kernel)

def box23072_9_gram47 : Tree 12 := .split 12 0xb061406161b565b2b26161b061b5b25365b2b351b251b051 0 5 (185989286465910) box23072_9_gram48 box23072_9_gram49
private theorem box23072_9_gram47_checked : box23072_9_gram47.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram47_run box23072_9_gram47_left_eq box23072_9_gram47_right_eq box23072_9_gram48_checked box23072_9_gram49_checked

def box23072_9_gram39 : Tree 12 := .split 1 0x7385 1 11 (137761094999463) box23072_9_gram40 box23072_9_gram47
private theorem box23072_9_gram39_checked : box23072_9_gram39.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram39_run box23072_9_gram39_left_eq box23072_9_gram39_right_eq box23072_9_gram40_checked box23072_9_gram47_checked

def box23072_9_gram37 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box23072_9_gram38 box23072_9_gram39
private theorem box23072_9_gram37_checked : box23072_9_gram37.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box23072_9_gram37_run box23072_9_gram37_left_eq box23072_9_gram37_right_eq box23072_9_gram38_checked box23072_9_gram39_checked

private def box23072_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram36_right.bind (run row23072Orientation.signs 5 0x61b565b2b062b253b351))).map Grid.toRows)
private def box23072_9_gram50_run0 : Option (Grid 12) := box23072_9_gram50_run0Rows.map Grid.ofRows
private theorem box23072_9_gram50_run0_eq : (box23072_9_gram36_right.bind (run row23072Orientation.signs 5 0x61b565b2b062b253b351)) = box23072_9_gram50_run0 := by decide +kernel

private theorem box23072_9_gram50_run : box23072_9_gram36_right.bind (run row23072Orientation.signs 5 0x61b565b2b062b253b351) = box23072_9_gram50_run0 :=
  box23072_9_gram50_run0_eq

private def box23072_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram50_run0 0 0 0 5 (164496330723980) false).map Grid.toRows)
private def box23072_9_gram50_left : Option (Grid 12) := box23072_9_gram50_leftRows.map Grid.ofRows
private theorem box23072_9_gram50_left_eq : splitChild? row23072Orientation.signs box23072_9_gram50_run0 0 0 0 5 (164496330723980) false = box23072_9_gram50_left := by decide +kernel

private def box23072_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_9_gram50_run0 0 0 0 5 (164496330723980) true).map Grid.toRows)
private def box23072_9_gram50_right : Option (Grid 12) := box23072_9_gram50_rightRows.map Grid.ofRows
private theorem box23072_9_gram50_right_eq : splitChild? row23072Orientation.signs box23072_9_gram50_run0 0 0 0 5 (164496330723980) true = box23072_9_gram50_right := by decide +kernel

private def box23072_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram50_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310))).map Grid.toRows)
private def box23072_9_gram51_run0 : Option (Grid 12) := box23072_9_gram51_run0Rows.map Grid.ofRows
private theorem box23072_9_gram51_run0_eq : (box23072_9_gram50_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310)) = box23072_9_gram51_run0 := by decide +kernel

private theorem box23072_9_gram51_run : box23072_9_gram50_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310) = box23072_9_gram51_run0 :=
  box23072_9_gram51_run0_eq

def box23072_9_gram51 : Tree 12 := .close 6 0x521021b6b253615221505310
private theorem box23072_9_gram51_checked : box23072_9_gram51.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box23072_9_gram51_run (by decide +kernel)

private def box23072_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram50_right.bind (run row23072Orientation.signs 32 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062605286b1768132b0b4906490b9607460b13074baa1b561b5b26590b3b753b25365b2b06286b1b05132b0b4906490b960b260b1307385b2536052b351b0515310))).map Grid.toRows)
private def box23072_9_gram52_run0 : Option (Grid 12) := box23072_9_gram52_run0Rows.map Grid.ofRows
private theorem box23072_9_gram52_run0_eq : (box23072_9_gram50_right.bind (run row23072Orientation.signs 32 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062605286b1768132b0b4906490b9607460b13074baa1b561b5b26590b3b753b25365b2b06286b1b05132b0b4906490b960b260b1307385b2536052b351b0515310)) = box23072_9_gram52_run0 := by decide +kernel

private def box23072_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram52_run0.bind (run row23072Orientation.signs 32 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062))).map Grid.toRows)
private def box23072_9_gram52_run32 : Option (Grid 12) := box23072_9_gram52_run32Rows.map Grid.ofRows
private theorem box23072_9_gram52_run32_eq : (box23072_9_gram52_run0.bind (run row23072Orientation.signs 32 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062)) = box23072_9_gram52_run32 := by decide +kernel

private def box23072_9_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_9_gram52_run32.bind (run row23072Orientation.signs 19 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba))).map Grid.toRows)
private def box23072_9_gram52_run64 : Option (Grid 12) := box23072_9_gram52_run64Rows.map Grid.ofRows
private theorem box23072_9_gram52_run64_eq : (box23072_9_gram52_run32.bind (run row23072Orientation.signs 19 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba)) = box23072_9_gram52_run64 := by decide +kernel

private theorem box23072_9_gram52_run : box23072_9_gram50_right.bind (run row23072Orientation.signs 83 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062605286b1768132b0b4906490b9607460b13074baa1b561b5b26590b3b753b25365b2b06286b1b05132b0b4906490b960b260b1307385b2536052b351b0515310) = box23072_9_gram52_run64 :=
  run_from_eq row23072Orientation.signs 32 51 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062605286b1768132b0b4906490b9607460b13074baa1b561b5b26590b3b753b25365b2b06286b1b05132b0b4906490b960b260b1307385b2536052b351b0515310 box23072_9_gram52_run0_eq (run_from_eq row23072Orientation.signs 32 19 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062 box23072_9_gram52_run32_eq (box23072_9_gram52_run64_eq))

def box23072_9_gram52 : Tree 12 := .close 83 0x76417160764074ba407661757064b73274617621b321732132b021b0b4906490b960712074ba61b521b5b265716490b3b25365b2b0626052b7327681b05132b021b0b4906490b9607460b130712074ba61b521b5b26571a4a164706490b3b253215365b2b062605286b1768132b0b4906490b9607460b13074baa1b561b5b26590b3b753b25365b2b06286b1b05132b0b4906490b960b260b1307385b2536052b351b0515310
private theorem box23072_9_gram52_checked : box23072_9_gram52.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box23072_9_gram52_run (by decide +kernel)

def box23072_9_gram50 : Tree 12 := .split 5 0x61b565b2b062b253b351 0 5 (164496330723980) box23072_9_gram51 box23072_9_gram52
private theorem box23072_9_gram50_checked : box23072_9_gram50.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram50_run box23072_9_gram50_left_eq box23072_9_gram50_right_eq box23072_9_gram51_checked box23072_9_gram52_checked

def box23072_9_gram36 : Tree 12 := .split 17 0x32102153502121303210215321303210215321303210215321303210215321303210 1 11 (160649832626973) box23072_9_gram37 box23072_9_gram50
theorem box23072_9_gram36_checked : box23072_9_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_9_gram36_run box23072_9_gram36_left_eq box23072_9_gram36_right_eq box23072_9_gram37_checked box23072_9_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
