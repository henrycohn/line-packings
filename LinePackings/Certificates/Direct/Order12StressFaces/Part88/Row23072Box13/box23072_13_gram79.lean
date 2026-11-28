module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13.Bounds

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram78_left.bind (run row23072Orientation.signs 16 0x213071203210a16464907053605270322130321061b5738565b2b25121505310))).map Grid.toRows)
private def box23072_13_gram79_run0 : Option (Grid 12) := box23072_13_gram79_run0Rows.map Grid.ofRows
private theorem box23072_13_gram79_run0_eq : (box23072_13_gram78_left.bind (run row23072Orientation.signs 16 0x213071203210a16464907053605270322130321061b5738565b2b25121505310)) = box23072_13_gram79_run0 := by decide +kernel

private theorem box23072_13_gram79_run : box23072_13_gram78_left.bind (run row23072Orientation.signs 16 0x213071203210a16464907053605270322130321061b5738565b2b25121505310) = box23072_13_gram79_run0 :=
  box23072_13_gram79_run0_eq

private def box23072_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram79_run0 0 0 1 11 (126151170101726) false).map Grid.toRows)
private def box23072_13_gram79_left : Option (Grid 12) := box23072_13_gram79_leftRows.map Grid.ofRows
private theorem box23072_13_gram79_left_eq : splitChild? row23072Orientation.signs box23072_13_gram79_run0 0 0 1 11 (126151170101726) false = box23072_13_gram79_left := by decide +kernel

private def box23072_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram79_run0 0 0 1 11 (126151170101726) true).map Grid.toRows)
private def box23072_13_gram79_right : Option (Grid 12) := box23072_13_gram79_rightRows.map Grid.ofRows
private theorem box23072_13_gram79_right_eq : splitChild? row23072Orientation.signs box23072_13_gram79_run0 0 0 1 11 (126151170101726) true = box23072_13_gram79_right := by decide +kernel

private def box23072_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram79_left.bind (run row23072Orientation.signs 32 0x71baa187b781b7617061762121b021307120321071baa187b781b761b26121b021307120321071baa187b781a861b761b26121b021307120321071ba21303210a187a1648671a861b761b461b261b061406161b021b0649071baa16476a2605265b1b761b261b061406161b061b5b781b051))).map Grid.toRows)
private def box23072_13_gram80_run0 : Option (Grid 12) := box23072_13_gram80_run0Rows.map Grid.ofRows
private theorem box23072_13_gram80_run0_eq : (box23072_13_gram79_left.bind (run row23072Orientation.signs 32 0x71baa187b781b7617061762121b021307120321071baa187b781b761b26121b021307120321071baa187b781a861b761b26121b021307120321071ba21303210a187a1648671a861b761b461b261b061406161b021b0649071baa16476a2605265b1b761b261b061406161b061b5b781b051)) = box23072_13_gram80_run0 := by decide +kernel

private def box23072_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram80_run0.bind (run row23072Orientation.signs 25 0x71baa187b781b7617061762121b021307120321071baa187b781b761b26121b021307120321071baa187b781a861b761b261))).map Grid.toRows)
private def box23072_13_gram80_run32 : Option (Grid 12) := box23072_13_gram80_run32Rows.map Grid.ofRows
private theorem box23072_13_gram80_run32_eq : (box23072_13_gram80_run0.bind (run row23072Orientation.signs 25 0x71baa187b781b7617061762121b021307120321071baa187b781b761b26121b021307120321071baa187b781a861b761b261)) = box23072_13_gram80_run32 := by decide +kernel

private theorem box23072_13_gram80_run : box23072_13_gram79_left.bind (run row23072Orientation.signs 57 0x71baa187b781b7617061762121b021307120321071baa187b781b761b26121b021307120321071baa187b781a861b761b26121b021307120321071ba21303210a187a1648671a861b761b461b261b061406161b021b0649071baa16476a2605265b1b761b261b061406161b061b5b781b051) = box23072_13_gram80_run32 :=
  run_from_eq row23072Orientation.signs 32 25 0x71baa187b781b7617061762121b021307120321071baa187b781b761b26121b021307120321071baa187b781a861b761b26121b021307120321071ba21303210a187a1648671a861b761b461b261b061406161b021b0649071baa16476a2605265b1b761b261b061406161b061b5b781b051 box23072_13_gram80_run0_eq (box23072_13_gram80_run32_eq)

private def box23072_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram80_run32 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box23072_13_gram80_left : Option (Grid 12) := box23072_13_gram80_leftRows.map Grid.ofRows
private theorem box23072_13_gram80_left_eq : splitChild? row23072Orientation.signs box23072_13_gram80_run32 0 0 0 5 (176737634209115) false = box23072_13_gram80_left := by decide +kernel

private def box23072_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram80_run32 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box23072_13_gram80_right : Option (Grid 12) := box23072_13_gram80_rightRows.map Grid.ofRows
private theorem box23072_13_gram80_right_eq : splitChild? row23072Orientation.signs box23072_13_gram80_run32 0 0 0 5 (176737634209115) true = box23072_13_gram80_right := by decide +kernel

private def box23072_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram80_left.bind (run row23072Orientation.signs 28 0xa064a072a2b1a271a6b0a1b06490a2607120b21071baa18721b5a0726052b732a2b1a0b1b261a261a061b351b251b0517350325021505310))).map Grid.toRows)
private def box23072_13_gram81_run0 : Option (Grid 12) := box23072_13_gram81_run0Rows.map Grid.ofRows
private theorem box23072_13_gram81_run0_eq : (box23072_13_gram80_left.bind (run row23072Orientation.signs 28 0xa064a072a2b1a271a6b0a1b06490a2607120b21071baa18721b5a0726052b732a2b1a0b1b261a261a061b351b251b0517350325021505310)) = box23072_13_gram81_run0 := by decide +kernel

private theorem box23072_13_gram81_run : box23072_13_gram80_left.bind (run row23072Orientation.signs 28 0xa064a072a2b1a271a6b0a1b06490a2607120b21071baa18721b5a0726052b732a2b1a0b1b261a261a061b351b251b0517350325021505310) = box23072_13_gram81_run0 :=
  box23072_13_gram81_run0_eq

def box23072_13_gram81 : Tree 12 := .close 28 0xa064a072a2b1a271a6b0a1b06490a2607120b21071baa18721b5a0726052b732a2b1a0b1b261a261a061b351b251b0517350325021505310
private theorem box23072_13_gram81_checked : box23072_13_gram81.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box23072_13_gram81_run (by decide +kernel)

private def box23072_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram80_right.bind (run row23072Orientation.signs 32 0x70627641649074ba6052b751b4907120651071bab7a4a16474614061b751762161b0b4906490b46021307120321074ba71baa187b7a4a164605265b1b78174614061762161b0b4906490b960b46021307120321074ba71baa18721b56052b781b761b261b051215071206510))).map Grid.toRows)
private def box23072_13_gram82_run0 : Option (Grid 12) := box23072_13_gram82_run0Rows.map Grid.ofRows
private theorem box23072_13_gram82_run0_eq : (box23072_13_gram80_right.bind (run row23072Orientation.signs 32 0x70627641649074ba6052b751b4907120651071bab7a4a16474614061b751762161b0b4906490b46021307120321074ba71baa187b7a4a164605265b1b78174614061762161b0b4906490b960b46021307120321074ba71baa18721b56052b781b761b261b051215071206510)) = box23072_13_gram82_run0 := by decide +kernel

private def box23072_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram82_run0.bind (run row23072Orientation.signs 22 0x70627641649074ba6052b751b4907120651071bab7a4a16474614061b751762161b0b4906490b46021307120))).map Grid.toRows)
private def box23072_13_gram82_run32 : Option (Grid 12) := box23072_13_gram82_run32Rows.map Grid.ofRows
private theorem box23072_13_gram82_run32_eq : (box23072_13_gram82_run0.bind (run row23072Orientation.signs 22 0x70627641649074ba6052b751b4907120651071bab7a4a16474614061b751762161b0b4906490b46021307120)) = box23072_13_gram82_run32 := by decide +kernel

private theorem box23072_13_gram82_run : box23072_13_gram80_right.bind (run row23072Orientation.signs 54 0x70627641649074ba6052b751b4907120651071bab7a4a16474614061b751762161b0b4906490b46021307120321074ba71baa187b7a4a164605265b1b78174614061762161b0b4906490b960b46021307120321074ba71baa18721b56052b781b761b261b051215071206510) = box23072_13_gram82_run32 :=
  run_from_eq row23072Orientation.signs 32 22 0x70627641649074ba6052b751b4907120651071bab7a4a16474614061b751762161b0b4906490b46021307120321074ba71baa187b7a4a164605265b1b78174614061762161b0b4906490b960b46021307120321074ba71baa18721b56052b781b761b261b051215071206510 box23072_13_gram82_run0_eq (box23072_13_gram82_run32_eq)

def box23072_13_gram82 : Tree 12 := .close 54 0x70627641649074ba6052b751b4907120651071bab7a4a16474614061b751762161b0b4906490b46021307120321074ba71baa187b7a4a164605265b1b78174614061762161b0b4906490b960b46021307120321074ba71baa18721b56052b781b761b261b051215071206510
private theorem box23072_13_gram82_checked : box23072_13_gram82.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram82_run (by decide +kernel)

def box23072_13_gram80 : Tree 12 := .split 57 0x71baa187b781b7617061762121b021307120321071baa187b781b761b26121b021307120321071baa187b781a861b761b26121b021307120321071ba21303210a187a1648671a861b761b461b261b061406161b021b0649071baa16476a2605265b1b761b261b061406161b061b5b781b051 0 5 (176737634209115) box23072_13_gram81 box23072_13_gram82
private theorem box23072_13_gram80_checked : box23072_13_gram80.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram80_run box23072_13_gram80_left_eq box23072_13_gram80_right_eq box23072_13_gram81_checked box23072_13_gram82_checked

private def box23072_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram79_right.bind (run row23072Orientation.signs 32 0x764164907120612074ba21b590b3b352b261b7217621b32121b0b490b9607120b210321071baa18721b5a164b781a861b761b261b061406161b021b06490712071ba61b521b5b7818671b761b261b0614061b05161b0))).map Grid.toRows)
private def box23072_13_gram83_run0 : Option (Grid 12) := box23072_13_gram83_run0Rows.map Grid.ofRows
private theorem box23072_13_gram83_run0_eq : (box23072_13_gram79_right.bind (run row23072Orientation.signs 32 0x764164907120612074ba21b590b3b352b261b7217621b32121b0b490b9607120b210321071baa18721b5a164b781a861b761b261b061406161b021b06490712071ba61b521b5b7818671b761b261b0614061b05161b0)) = box23072_13_gram83_run0 := by decide +kernel

private def box23072_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram83_run0.bind (run row23072Orientation.signs 11 0x764164907120612074ba21b590b3b352b261b7217621))).map Grid.toRows)
private def box23072_13_gram83_run32 : Option (Grid 12) := box23072_13_gram83_run32Rows.map Grid.ofRows
private theorem box23072_13_gram83_run32_eq : (box23072_13_gram83_run0.bind (run row23072Orientation.signs 11 0x764164907120612074ba21b590b3b352b261b7217621)) = box23072_13_gram83_run32 := by decide +kernel

private theorem box23072_13_gram83_run : box23072_13_gram79_right.bind (run row23072Orientation.signs 43 0x764164907120612074ba21b590b3b352b261b7217621b32121b0b490b9607120b210321071baa18721b5a164b781a861b761b261b061406161b021b06490712071ba61b521b5b7818671b761b261b0614061b05161b0) = box23072_13_gram83_run32 :=
  run_from_eq row23072Orientation.signs 32 11 0x764164907120612074ba21b590b3b352b261b7217621b32121b0b490b9607120b210321071baa18721b5a164b781a861b761b261b061406161b021b06490712071ba61b521b5b7818671b761b261b0614061b05161b0 box23072_13_gram83_run0_eq (box23072_13_gram83_run32_eq)

def box23072_13_gram83 : Tree 12 := .close 43 0x764164907120612074ba21b590b3b352b261b7217621b32121b0b490b9607120b210321071baa18721b5a164b781a861b761b261b061406161b021b06490712071ba61b521b5b7818671b761b261b0614061b05161b0
private theorem box23072_13_gram83_checked : box23072_13_gram83.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box23072_13_gram83_run (by decide +kernel)

def box23072_13_gram79 : Tree 12 := .split 16 0x213071203210a16464907053605270322130321061b5738565b2b25121505310 1 11 (126151170101726) box23072_13_gram80 box23072_13_gram83
theorem box23072_13_gram79_checked : box23072_13_gram79.checkToFrom row23072Orientation.signs (fun _ => false) box23072_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box23072_13_gram79_run box23072_13_gram79_left_eq box23072_13_gram79_right_eq box23072_13_gram80_checked box23072_13_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
