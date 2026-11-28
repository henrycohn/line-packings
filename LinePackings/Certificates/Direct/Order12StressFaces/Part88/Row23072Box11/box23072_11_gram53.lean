module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram51_right.bind (run row23072Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23072_11_gram53_run0 : Option (Grid 12) := box23072_11_gram53_run0Rows.map Grid.ofRows
private theorem box23072_11_gram53_run0_eq : (box23072_11_gram51_right.bind (run row23072Orientation.signs 2 0x73855310)) = box23072_11_gram53_run0 := by decide +kernel

private theorem box23072_11_gram53_run : box23072_11_gram51_right.bind (run row23072Orientation.signs 2 0x73855310) = box23072_11_gram53_run0 :=
  box23072_11_gram53_run0_eq

private def box23072_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram53_run0 0 0 1 11 (137441661815780) false).map Grid.toRows)
private def box23072_11_gram53_left : Option (Grid 12) := box23072_11_gram53_leftRows.map Grid.ofRows
private theorem box23072_11_gram53_left_eq : splitChild? row23072Orientation.signs box23072_11_gram53_run0 0 0 1 11 (137441661815780) false = box23072_11_gram53_left := by decide +kernel

private def box23072_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram53_run0 0 0 1 11 (137441661815780) true).map Grid.toRows)
private def box23072_11_gram53_right : Option (Grid 12) := box23072_11_gram53_rightRows.map Grid.ofRows
private theorem box23072_11_gram53_right_eq : splitChild? row23072Orientation.signs box23072_11_gram53_run0 0 0 1 11 (137441661815780) true = box23072_11_gram53_right := by decide +kernel

private def box23072_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram53_left.bind (run row23072Orientation.signs 5 0x61b5651061b061b5b051))).map Grid.toRows)
private def box23072_11_gram54_run0 : Option (Grid 12) := box23072_11_gram54_run0Rows.map Grid.ofRows
private theorem box23072_11_gram54_run0_eq : (box23072_11_gram53_left.bind (run row23072Orientation.signs 5 0x61b5651061b061b5b051)) = box23072_11_gram54_run0 := by decide +kernel

private theorem box23072_11_gram54_run : box23072_11_gram53_left.bind (run row23072Orientation.signs 5 0x61b5651061b061b5b051) = box23072_11_gram54_run0 :=
  box23072_11_gram54_run0_eq

private def box23072_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram54_run0 0 0 0 5 (186737609111148) false).map Grid.toRows)
private def box23072_11_gram54_left : Option (Grid 12) := box23072_11_gram54_leftRows.map Grid.ofRows
private theorem box23072_11_gram54_left_eq : splitChild? row23072Orientation.signs box23072_11_gram54_run0 0 0 0 5 (186737609111148) false = box23072_11_gram54_left := by decide +kernel

private def box23072_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram54_run0 0 0 0 5 (186737609111148) true).map Grid.toRows)
private def box23072_11_gram54_right : Option (Grid 12) := box23072_11_gram54_rightRows.map Grid.ofRows
private theorem box23072_11_gram54_right_eq : splitChild? row23072Orientation.signs box23072_11_gram54_run0 0 0 0 5 (186737609111148) true = box23072_11_gram54_right := by decide +kernel

private def box23072_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram54_left.bind (run row23072Orientation.signs 32 0xa1877120716476a2a8617461a261b4602130321074baa164b7816490b4602130712032104061649021303210705376a27032a261406161b064902130321061b573856052b051215065105310))).map Grid.toRows)
private def box23072_11_gram55_run0 : Option (Grid 12) := box23072_11_gram55_run0Rows.map Grid.ofRows
private theorem box23072_11_gram55_run0_eq : (box23072_11_gram54_left.bind (run row23072Orientation.signs 32 0xa1877120716476a2a8617461a261b4602130321074baa164b7816490b4602130712032104061649021303210705376a27032a261406161b064902130321061b573856052b051215065105310)) = box23072_11_gram55_run0 := by decide +kernel

private def box23072_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram55_run0.bind (run row23072Orientation.signs 6 0xa1877120716476a2a8617461))).map Grid.toRows)
private def box23072_11_gram55_run32 : Option (Grid 12) := box23072_11_gram55_run32Rows.map Grid.ofRows
private theorem box23072_11_gram55_run32_eq : (box23072_11_gram55_run0.bind (run row23072Orientation.signs 6 0xa1877120716476a2a8617461)) = box23072_11_gram55_run32 := by decide +kernel

private theorem box23072_11_gram55_run : box23072_11_gram54_left.bind (run row23072Orientation.signs 38 0xa1877120716476a2a8617461a261b4602130321074baa164b7816490b4602130712032104061649021303210705376a27032a261406161b064902130321061b573856052b051215065105310) = box23072_11_gram55_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0xa1877120716476a2a8617461a261b4602130321074baa164b7816490b4602130712032104061649021303210705376a27032a261406161b064902130321061b573856052b051215065105310 box23072_11_gram55_run0_eq (box23072_11_gram55_run32_eq)

private def box23072_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram55_run32 0 0 1 11 (126247092674712) false).map Grid.toRows)
private def box23072_11_gram55_left : Option (Grid 12) := box23072_11_gram55_leftRows.map Grid.ofRows
private theorem box23072_11_gram55_left_eq : splitChild? row23072Orientation.signs box23072_11_gram55_run32 0 0 1 11 (126247092674712) false = box23072_11_gram55_left := by decide +kernel

private def box23072_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram55_run32 0 0 1 11 (126247092674712) true).map Grid.toRows)
private def box23072_11_gram55_right : Option (Grid 12) := box23072_11_gram55_rightRows.map Grid.ofRows
private theorem box23072_11_gram55_right_eq : splitChild? row23072Orientation.signs box23072_11_gram55_run32 0 0 1 11 (126247092674712) true = box23072_11_gram55_right := by decide +kernel

private def box23072_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram55_left.bind (run row23072Orientation.signs 32 0x71bab7a8a875a164a5b1a8716490712071baa587a187b7a4a1647164605265b1a86174614061762161b021b0b4906490b960b46074ba71baa187b7a4a1647164605265b18671b4617461b261b0614061762161b0b46074ba71ba61b5b781b761b051))).map Grid.toRows)
private def box23072_11_gram56_run0 : Option (Grid 12) := box23072_11_gram56_run0Rows.map Grid.ofRows
private theorem box23072_11_gram56_run0_eq : (box23072_11_gram55_left.bind (run row23072Orientation.signs 32 0x71bab7a8a875a164a5b1a8716490712071baa587a187b7a4a1647164605265b1a86174614061762161b021b0b4906490b960b46074ba71baa187b7a4a1647164605265b18671b4617461b261b0614061762161b0b46074ba71ba61b5b781b761b051)) = box23072_11_gram56_run0 := by decide +kernel

private def box23072_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram56_run0.bind (run row23072Orientation.signs 17 0x71bab7a8a875a164a5b1a8716490712071baa587a187b7a4a1647164605265b1a861))).map Grid.toRows)
private def box23072_11_gram56_run32 : Option (Grid 12) := box23072_11_gram56_run32Rows.map Grid.ofRows
private theorem box23072_11_gram56_run32_eq : (box23072_11_gram56_run0.bind (run row23072Orientation.signs 17 0x71bab7a8a875a164a5b1a8716490712071baa587a187b7a4a1647164605265b1a861)) = box23072_11_gram56_run32 := by decide +kernel

private theorem box23072_11_gram56_run : box23072_11_gram55_left.bind (run row23072Orientation.signs 49 0x71bab7a8a875a164a5b1a8716490712071baa587a187b7a4a1647164605265b1a86174614061762161b021b0b4906490b960b46074ba71baa187b7a4a1647164605265b18671b4617461b261b0614061762161b0b46074ba71ba61b5b781b761b051) = box23072_11_gram56_run32 :=
  run_from_eq row23072Orientation.signs 32 17 0x71bab7a8a875a164a5b1a8716490712071baa587a187b7a4a1647164605265b1a86174614061762161b021b0b4906490b960b46074ba71baa187b7a4a1647164605265b18671b4617461b261b0614061762161b0b46074ba71ba61b5b781b761b051 box23072_11_gram56_run0_eq (box23072_11_gram56_run32_eq)

def box23072_11_gram56 : Tree 12 := .close 49 0x71bab7a8a875a164a5b1a8716490712071baa587a187b7a4a1647164605265b1a86174614061762161b021b0b4906490b960b46074ba71baa187b7a4a1647164605265b18671b4617461b261b0614061762161b0b46074ba71ba61b5b781b761b051
private theorem box23072_11_gram56_checked : box23072_11_gram56.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram56_run (by decide +kernel)

private def box23072_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram55_right.bind (run row23072Orientation.signs 32 0xa7617641a6b061b0712074baa187a08721b5a1647164a06470646052b73265b1b4617461b261b0614061b2517621b32161b021b0321074ba71ba61b521b5b781b761b461b261b251b05161b0))).map Grid.toRows)
private def box23072_11_gram57_run0 : Option (Grid 12) := box23072_11_gram57_run0Rows.map Grid.ofRows
private theorem box23072_11_gram57_run0_eq : (box23072_11_gram55_right.bind (run row23072Orientation.signs 32 0xa7617641a6b061b0712074baa187a08721b5a1647164a06470646052b73265b1b4617461b261b0614061b2517621b32161b021b0321074ba71ba61b521b5b781b761b461b261b251b05161b0)) = box23072_11_gram57_run0 := by decide +kernel

private def box23072_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram57_run0.bind (run row23072Orientation.signs 6 0xa7617641a6b061b0712074ba))).map Grid.toRows)
private def box23072_11_gram57_run32 : Option (Grid 12) := box23072_11_gram57_run32Rows.map Grid.ofRows
private theorem box23072_11_gram57_run32_eq : (box23072_11_gram57_run0.bind (run row23072Orientation.signs 6 0xa7617641a6b061b0712074ba)) = box23072_11_gram57_run32 := by decide +kernel

private theorem box23072_11_gram57_run : box23072_11_gram55_right.bind (run row23072Orientation.signs 38 0xa7617641a6b061b0712074baa187a08721b5a1647164a06470646052b73265b1b4617461b261b0614061b2517621b32161b021b0321074ba71ba61b521b5b781b761b461b261b251b05161b0) = box23072_11_gram57_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0xa7617641a6b061b0712074baa187a08721b5a1647164a06470646052b73265b1b4617461b261b0614061b2517621b32161b021b0321074ba71ba61b521b5b781b761b461b261b251b05161b0 box23072_11_gram57_run0_eq (box23072_11_gram57_run32_eq)

def box23072_11_gram57 : Tree 12 := .close 38 0xa7617641a6b061b0712074baa187a08721b5a1647164a06470646052b73265b1b4617461b261b0614061b2517621b32161b021b0321074ba71ba61b521b5b781b761b461b261b251b05161b0
private theorem box23072_11_gram57_checked : box23072_11_gram57.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram57_run (by decide +kernel)

def box23072_11_gram55 : Tree 12 := .split 38 0xa1877120716476a2a8617461a261b4602130321074baa164b7816490b4602130712032104061649021303210705376a27032a261406161b064902130321061b573856052b051215065105310 1 11 (126247092674712) box23072_11_gram56 box23072_11_gram57
private theorem box23072_11_gram55_checked : box23072_11_gram55.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram55_run box23072_11_gram55_left_eq box23072_11_gram55_right_eq box23072_11_gram56_checked box23072_11_gram57_checked

private def box23072_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram54_right.bind (run row23072Orientation.signs 3 0x738565105310))).map Grid.toRows)
private def box23072_11_gram58_run0 : Option (Grid 12) := box23072_11_gram58_run0Rows.map Grid.ofRows
private theorem box23072_11_gram58_run0_eq : (box23072_11_gram54_right.bind (run row23072Orientation.signs 3 0x738565105310)) = box23072_11_gram58_run0 := by decide +kernel

private theorem box23072_11_gram58_run : box23072_11_gram54_right.bind (run row23072Orientation.signs 3 0x738565105310) = box23072_11_gram58_run0 :=
  box23072_11_gram58_run0_eq

private def box23072_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram58_run0 0 0 1 11 (126247092674712) false).map Grid.toRows)
private def box23072_11_gram58_left : Option (Grid 12) := box23072_11_gram58_leftRows.map Grid.ofRows
private theorem box23072_11_gram58_left_eq : splitChild? row23072Orientation.signs box23072_11_gram58_run0 0 0 1 11 (126247092674712) false = box23072_11_gram58_left := by decide +kernel

private def box23072_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram58_run0 0 0 1 11 (126247092674712) true).map Grid.toRows)
private def box23072_11_gram58_right : Option (Grid 12) := box23072_11_gram58_rightRows.map Grid.ofRows
private theorem box23072_11_gram58_right_eq : splitChild? row23072Orientation.signs box23072_11_gram58_run0 0 0 1 11 (126247092674712) true = box23072_11_gram58_right := by decide +kernel

private def box23072_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram58_left.bind (run row23072Orientation.signs 4 0x406161b061b5b051))).map Grid.toRows)
private def box23072_11_gram59_run0 : Option (Grid 12) := box23072_11_gram59_run0Rows.map Grid.ofRows
private theorem box23072_11_gram59_run0_eq : (box23072_11_gram58_left.bind (run row23072Orientation.signs 4 0x406161b061b5b051)) = box23072_11_gram59_run0 := by decide +kernel

private theorem box23072_11_gram59_run : box23072_11_gram58_left.bind (run row23072Orientation.signs 4 0x406161b061b5b051) = box23072_11_gram59_run0 :=
  box23072_11_gram59_run0_eq

private def box23072_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram59_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23072_11_gram59_left : Option (Grid 12) := box23072_11_gram59_leftRows.map Grid.ofRows
private theorem box23072_11_gram59_left_eq : splitChild? row23072Orientation.signs box23072_11_gram59_run0 0 0 0 5 (197479361566427) false = box23072_11_gram59_left := by decide +kernel

private def box23072_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram59_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23072_11_gram59_right : Option (Grid 12) := box23072_11_gram59_rightRows.map Grid.ofRows
private theorem box23072_11_gram59_right_eq : splitChild? row23072Orientation.signs box23072_11_gram59_run0 0 0 0 5 (197479361566427) true = box23072_11_gram59_right := by decide +kernel

private def box23072_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram59_left.bind (run row23072Orientation.signs 32 0xb175b7a471a4b4717461b7517641762174ba71baa187b7a471a4a164b4a1b751a1877164a86174617621b490649074ba71baa16476a2b781406161b0b4906490b960b7207120705360527032b261b051325021505310))).map Grid.toRows)
private def box23072_11_gram60_run0 : Option (Grid 12) := box23072_11_gram60_run0Rows.map Grid.ofRows
private theorem box23072_11_gram60_run0_eq : (box23072_11_gram59_left.bind (run row23072Orientation.signs 32 0xb175b7a471a4b4717461b7517641762174ba71baa187b7a471a4a164b4a1b751a1877164a86174617621b490649074ba71baa16476a2b781406161b0b4906490b960b7207120705360527032b261b051325021505310)) = box23072_11_gram60_run0 := by decide +kernel

private def box23072_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram60_run0.bind (run row23072Orientation.signs 11 0xb175b7a471a4b4717461b7517641762174ba71baa187))).map Grid.toRows)
private def box23072_11_gram60_run32 : Option (Grid 12) := box23072_11_gram60_run32Rows.map Grid.ofRows
private theorem box23072_11_gram60_run32_eq : (box23072_11_gram60_run0.bind (run row23072Orientation.signs 11 0xb175b7a471a4b4717461b7517641762174ba71baa187)) = box23072_11_gram60_run32 := by decide +kernel

private theorem box23072_11_gram60_run : box23072_11_gram59_left.bind (run row23072Orientation.signs 43 0xb175b7a471a4b4717461b7517641762174ba71baa187b7a471a4a164b4a1b751a1877164a86174617621b490649074ba71baa16476a2b781406161b0b4906490b960b7207120705360527032b261b051325021505310) = box23072_11_gram60_run32 :=
  run_from_eq row23072Orientation.signs 32 11 0xb175b7a471a4b4717461b7517641762174ba71baa187b7a471a4a164b4a1b751a1877164a86174617621b490649074ba71baa16476a2b781406161b0b4906490b960b7207120705360527032b261b051325021505310 box23072_11_gram60_run0_eq (box23072_11_gram60_run32_eq)

def box23072_11_gram60 : Tree 12 := .close 43 0xb175b7a471a4b4717461b7517641762174ba71baa187b7a471a4a164b4a1b751a1877164a86174617621b490649074ba71baa16476a2b781406161b0b4906490b960b7207120705360527032b261b051325021505310
private theorem box23072_11_gram60_checked : box23072_11_gram60.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram60_run (by decide +kernel)

private def box23072_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram59_right.bind (run row23072Orientation.signs 32 0x716474617621716476217164762174ba71647461b4906490712074baa1642153b78186714061b490649071203210215376a27032b960321073852153b051325021505310))).map Grid.toRows)
private def box23072_11_gram61_run0 : Option (Grid 12) := box23072_11_gram61_run0Rows.map Grid.ofRows
private theorem box23072_11_gram61_run0_eq : (box23072_11_gram59_right.bind (run row23072Orientation.signs 32 0x716474617621716476217164762174ba71647461b4906490712074baa1642153b78186714061b490649071203210215376a27032b960321073852153b051325021505310)) = box23072_11_gram61_run0 := by decide +kernel

private def box23072_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram61_run0.bind (run row23072Orientation.signs 2 0x71647461))).map Grid.toRows)
private def box23072_11_gram61_run32 : Option (Grid 12) := box23072_11_gram61_run32Rows.map Grid.ofRows
private theorem box23072_11_gram61_run32_eq : (box23072_11_gram61_run0.bind (run row23072Orientation.signs 2 0x71647461)) = box23072_11_gram61_run32 := by decide +kernel

private theorem box23072_11_gram61_run : box23072_11_gram59_right.bind (run row23072Orientation.signs 34 0x716474617621716476217164762174ba71647461b4906490712074baa1642153b78186714061b490649071203210215376a27032b960321073852153b051325021505310) = box23072_11_gram61_run32 :=
  run_from_eq row23072Orientation.signs 32 2 0x716474617621716476217164762174ba71647461b4906490712074baa1642153b78186714061b490649071203210215376a27032b960321073852153b051325021505310 box23072_11_gram61_run0_eq (box23072_11_gram61_run32_eq)

private def box23072_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram61_run32 0 0 1 11 (120649808104178) false).map Grid.toRows)
private def box23072_11_gram61_left : Option (Grid 12) := box23072_11_gram61_leftRows.map Grid.ofRows
private theorem box23072_11_gram61_left_eq : splitChild? row23072Orientation.signs box23072_11_gram61_run32 0 0 1 11 (120649808104178) false = box23072_11_gram61_left := by decide +kernel

private def box23072_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram61_run32 0 0 1 11 (120649808104178) true).map Grid.toRows)
private def box23072_11_gram61_right : Option (Grid 12) := box23072_11_gram61_rightRows.map Grid.ofRows
private theorem box23072_11_gram61_right_eq : splitChild? row23072Orientation.signs box23072_11_gram61_run32 0 0 1 11 (120649808104178) true = box23072_11_gram61_right := by decide +kernel

private def box23072_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram61_left.bind (run row23072Orientation.signs 32 0x764074ba706440b1b4a1b751b490649071baa187b7a4a164716440b1b4a17461b7517621b490649074baa187716474614061b751762174ba7164a8617461b751a16471647621b490649074ba71644061762161b0b490b96074ba61b57164b781b0517621))).map Grid.toRows)
private def box23072_11_gram62_run0 : Option (Grid 12) := box23072_11_gram62_run0Rows.map Grid.ofRows
private theorem box23072_11_gram62_run0_eq : (box23072_11_gram61_left.bind (run row23072Orientation.signs 32 0x764074ba706440b1b4a1b751b490649071baa187b7a4a164716440b1b4a17461b7517621b490649074baa187716474614061b751762174ba7164a8617461b751a16471647621b490649074ba71644061762161b0b490b96074ba61b57164b781b0517621)) = box23072_11_gram62_run0 := by decide +kernel

private def box23072_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram62_run0.bind (run row23072Orientation.signs 18 0x764074ba706440b1b4a1b751b490649071baa187b7a4a164716440b1b4a17461b7517621))).map Grid.toRows)
private def box23072_11_gram62_run32 : Option (Grid 12) := box23072_11_gram62_run32Rows.map Grid.ofRows
private theorem box23072_11_gram62_run32_eq : (box23072_11_gram62_run0.bind (run row23072Orientation.signs 18 0x764074ba706440b1b4a1b751b490649071baa187b7a4a164716440b1b4a17461b7517621)) = box23072_11_gram62_run32 := by decide +kernel

private theorem box23072_11_gram62_run : box23072_11_gram61_left.bind (run row23072Orientation.signs 50 0x764074ba706440b1b4a1b751b490649071baa187b7a4a164716440b1b4a17461b7517621b490649074baa187716474614061b751762174ba7164a8617461b751a16471647621b490649074ba71644061762161b0b490b96074ba61b57164b781b0517621) = box23072_11_gram62_run32 :=
  run_from_eq row23072Orientation.signs 32 18 0x764074ba706440b1b4a1b751b490649071baa187b7a4a164716440b1b4a17461b7517621b490649074baa187716474614061b751762174ba7164a8617461b751a16471647621b490649074ba71644061762161b0b490b96074ba61b57164b781b0517621 box23072_11_gram62_run0_eq (box23072_11_gram62_run32_eq)

def box23072_11_gram62 : Tree 12 := .close 50 0x764074ba706440b1b4a1b751b490649071baa187b7a4a164716440b1b4a17461b7517621b490649074baa187716474614061b751762174ba7164a8617461b751a16471647621b490649074ba71644061762161b0b490b96074ba61b57164b781b0517621
private theorem box23072_11_gram62_checked : box23072_11_gram62.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram62_run (by decide +kernel)

private def box23072_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram61_right.bind (run row23072Orientation.signs 32 0xb1a771b5b7a4a1647164b4a164717461b7517641762161b0b4906490b96074ba71baa187b7a4a1647164605240b1b4a17461b751762161b0b4906490b96074baa187a164716465b2605265b17461b2614061762161b0b4906490b96074ba71baa18761b57164b753b253a861b7614061b351b051762161b0))).map Grid.toRows)
private def box23072_11_gram63_run0 : Option (Grid 12) := box23072_11_gram63_run0Rows.map Grid.ofRows
private theorem box23072_11_gram63_run0_eq : (box23072_11_gram61_right.bind (run row23072Orientation.signs 32 0xb1a771b5b7a4a1647164b4a164717461b7517641762161b0b4906490b96074ba71baa187b7a4a1647164605240b1b4a17461b751762161b0b4906490b96074baa187a164716465b2605265b17461b2614061762161b0b4906490b96074ba71baa18761b57164b753b253a861b7614061b351b051762161b0)) = box23072_11_gram63_run0 := by decide +kernel

private def box23072_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram63_run0.bind (run row23072Orientation.signs 28 0xb1a771b5b7a4a1647164b4a164717461b7517641762161b0b4906490b96074ba71baa187b7a4a1647164605240b1b4a17461b751762161b0))).map Grid.toRows)
private def box23072_11_gram63_run32 : Option (Grid 12) := box23072_11_gram63_run32Rows.map Grid.ofRows
private theorem box23072_11_gram63_run32_eq : (box23072_11_gram63_run0.bind (run row23072Orientation.signs 28 0xb1a771b5b7a4a1647164b4a164717461b7517641762161b0b4906490b96074ba71baa187b7a4a1647164605240b1b4a17461b751762161b0)) = box23072_11_gram63_run32 := by decide +kernel

private theorem box23072_11_gram63_run : box23072_11_gram61_right.bind (run row23072Orientation.signs 60 0xb1a771b5b7a4a1647164b4a164717461b7517641762161b0b4906490b96074ba71baa187b7a4a1647164605240b1b4a17461b751762161b0b4906490b96074baa187a164716465b2605265b17461b2614061762161b0b4906490b96074ba71baa18761b57164b753b253a861b7614061b351b051762161b0) = box23072_11_gram63_run32 :=
  run_from_eq row23072Orientation.signs 32 28 0xb1a771b5b7a4a1647164b4a164717461b7517641762161b0b4906490b96074ba71baa187b7a4a1647164605240b1b4a17461b751762161b0b4906490b96074baa187a164716465b2605265b17461b2614061762161b0b4906490b96074ba71baa18761b57164b753b253a861b7614061b351b051762161b0 box23072_11_gram63_run0_eq (box23072_11_gram63_run32_eq)

def box23072_11_gram63 : Tree 12 := .close 60 0xb1a771b5b7a4a1647164b4a164717461b7517641762161b0b4906490b96074ba71baa187b7a4a1647164605240b1b4a17461b751762161b0b4906490b96074baa187a164716465b2605265b17461b2614061762161b0b4906490b96074ba71baa18761b57164b753b253a861b7614061b351b051762161b0
private theorem box23072_11_gram63_checked : box23072_11_gram63.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram63_run (by decide +kernel)

def box23072_11_gram61 : Tree 12 := .split 34 0x716474617621716476217164762174ba71647461b4906490712074baa1642153b78186714061b490649071203210215376a27032b960321073852153b051325021505310 1 11 (120649808104178) box23072_11_gram62 box23072_11_gram63
private theorem box23072_11_gram61_checked : box23072_11_gram61.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram61_run box23072_11_gram61_left_eq box23072_11_gram61_right_eq box23072_11_gram62_checked box23072_11_gram63_checked

def box23072_11_gram59 : Tree 12 := .split 4 0x406161b061b5b051 0 5 (197479361566427) box23072_11_gram60 box23072_11_gram61
private theorem box23072_11_gram59_checked : box23072_11_gram59.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram59_run box23072_11_gram59_left_eq box23072_11_gram59_right_eq box23072_11_gram60_checked box23072_11_gram61_checked

private def box23072_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram58_right.bind (run row23072Orientation.signs 13 0xb2614061b490649021b5a16486b1b261406161b0b96061b5b051))).map Grid.toRows)
private def box23072_11_gram64_run0 : Option (Grid 12) := box23072_11_gram64_run0Rows.map Grid.ofRows
private theorem box23072_11_gram64_run0_eq : (box23072_11_gram58_right.bind (run row23072Orientation.signs 13 0xb2614061b490649021b5a16486b1b261406161b0b96061b5b051)) = box23072_11_gram64_run0 := by decide +kernel

private theorem box23072_11_gram64_run : box23072_11_gram58_right.bind (run row23072Orientation.signs 13 0xb2614061b490649021b5a16486b1b261406161b0b96061b5b051) = box23072_11_gram64_run0 :=
  box23072_11_gram64_run0_eq

private def box23072_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram64_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23072_11_gram64_left : Option (Grid 12) := box23072_11_gram64_leftRows.map Grid.ofRows
private theorem box23072_11_gram64_left_eq : splitChild? row23072Orientation.signs box23072_11_gram64_run0 0 0 0 5 (197479361566427) false = box23072_11_gram64_left := by decide +kernel

private def box23072_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram64_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23072_11_gram64_right : Option (Grid 12) := box23072_11_gram64_rightRows.map Grid.ofRows
private theorem box23072_11_gram64_right_eq : splitChild? row23072Orientation.signs box23072_11_gram64_run0 0 0 0 5 (197479361566427) true = box23072_11_gram64_right := by decide +kernel

private def box23072_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram64_left.bind (run row23072Orientation.signs 32 0xa18771b5a875b7a4a57471647532a5b154b1a861746176417621732161b0b4906490b4607120321074ba71baa18721b5b7a4a16471646052b7818671a8617461b2614061762161b0b4906490b960b460712074ba71ba21b5b753705365b2605270327681b261b351b251b05132502150b7205310))).map Grid.toRows)
private def box23072_11_gram65_run0 : Option (Grid 12) := box23072_11_gram65_run0Rows.map Grid.ofRows
private theorem box23072_11_gram65_run0_eq : (box23072_11_gram64_left.bind (run row23072Orientation.signs 32 0xa18771b5a875b7a4a57471647532a5b154b1a861746176417621732161b0b4906490b4607120321074ba71baa18721b5b7a4a16471646052b7818671a8617461b2614061762161b0b4906490b960b460712074ba71ba21b5b753705365b2605270327681b261b351b251b05132502150b7205310)) = box23072_11_gram65_run0 := by decide +kernel

private def box23072_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram65_run0.bind (run row23072Orientation.signs 26 0xa18771b5a875b7a4a57471647532a5b154b1a861746176417621732161b0b4906490b4607120321074ba71baa18721b5b7a4a164))).map Grid.toRows)
private def box23072_11_gram65_run32 : Option (Grid 12) := box23072_11_gram65_run32Rows.map Grid.ofRows
private theorem box23072_11_gram65_run32_eq : (box23072_11_gram65_run0.bind (run row23072Orientation.signs 26 0xa18771b5a875b7a4a57471647532a5b154b1a861746176417621732161b0b4906490b4607120321074ba71baa18721b5b7a4a164)) = box23072_11_gram65_run32 := by decide +kernel

private theorem box23072_11_gram65_run : box23072_11_gram64_left.bind (run row23072Orientation.signs 58 0xa18771b5a875b7a4a57471647532a5b154b1a861746176417621732161b0b4906490b4607120321074ba71baa18721b5b7a4a16471646052b7818671a8617461b2614061762161b0b4906490b960b460712074ba71ba21b5b753705365b2605270327681b261b351b251b05132502150b7205310) = box23072_11_gram65_run32 :=
  run_from_eq row23072Orientation.signs 32 26 0xa18771b5a875b7a4a57471647532a5b154b1a861746176417621732161b0b4906490b4607120321074ba71baa18721b5b7a4a16471646052b7818671a8617461b2614061762161b0b4906490b960b460712074ba71ba21b5b753705365b2605270327681b261b351b251b05132502150b7205310 box23072_11_gram65_run0_eq (box23072_11_gram65_run32_eq)

def box23072_11_gram65 : Tree 12 := .close 58 0xa18771b5a875b7a4a57471647532a5b154b1a861746176417621732161b0b4906490b4607120321074ba71baa18721b5b7a4a16471646052b7818671a8617461b2614061762161b0b4906490b960b460712074ba71ba21b5b753705365b2605270327681b261b351b251b05132502150b7205310
private theorem box23072_11_gram65_checked : box23072_11_gram65.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram65_run (by decide +kernel)

private def box23072_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram64_right.bind (run row23072Orientation.signs 28 0x764174bab75171647621712074ba71647064b753215374617621b490b9607120321074ba71ba7385b75370327681b351b0512150b7205310))).map Grid.toRows)
private def box23072_11_gram66_run0 : Option (Grid 12) := box23072_11_gram66_run0Rows.map Grid.ofRows
private theorem box23072_11_gram66_run0_eq : (box23072_11_gram64_right.bind (run row23072Orientation.signs 28 0x764174bab75171647621712074ba71647064b753215374617621b490b9607120321074ba71ba7385b75370327681b351b0512150b7205310)) = box23072_11_gram66_run0 := by decide +kernel

private theorem box23072_11_gram66_run : box23072_11_gram64_right.bind (run row23072Orientation.signs 28 0x764174bab75171647621712074ba71647064b753215374617621b490b9607120321074ba71ba7385b75370327681b351b0512150b7205310) = box23072_11_gram66_run0 :=
  box23072_11_gram66_run0_eq

def box23072_11_gram66 : Tree 12 := .close 28 0x764174bab75171647621712074ba71647064b753215374617621b490b9607120321074ba71ba7385b75370327681b351b0512150b7205310
private theorem box23072_11_gram66_checked : box23072_11_gram66.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram66_run (by decide +kernel)

def box23072_11_gram64 : Tree 12 := .split 13 0xb2614061b490649021b5a16486b1b261406161b0b96061b5b051 0 5 (197479361566427) box23072_11_gram65 box23072_11_gram66
private theorem box23072_11_gram64_checked : box23072_11_gram64.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram64_run box23072_11_gram64_left_eq box23072_11_gram64_right_eq box23072_11_gram65_checked box23072_11_gram66_checked

def box23072_11_gram58 : Tree 12 := .split 3 0x738565105310 1 11 (126247092674712) box23072_11_gram59 box23072_11_gram64
private theorem box23072_11_gram58_checked : box23072_11_gram58.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram58_run box23072_11_gram58_left_eq box23072_11_gram58_right_eq box23072_11_gram59_checked box23072_11_gram64_checked

def box23072_11_gram54 : Tree 12 := .split 5 0x61b5651061b061b5b051 0 5 (186737609111148) box23072_11_gram55 box23072_11_gram58
private theorem box23072_11_gram54_checked : box23072_11_gram54.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram54_run box23072_11_gram54_left_eq box23072_11_gram54_right_eq box23072_11_gram55_checked box23072_11_gram58_checked

private def box23072_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram53_right.bind (run row23072Orientation.signs 32 0x61b521b5215365b2b261b06170617120321061b521b5b253215365b2b2617061321021b5b2532153b261321061b521b5215365b27681b2617120321061b521b5b253215365b2b2617061321061b521b5b25321537681b2617120321021b5215365b286b1b26161b565b261b0b253b351b251b051))).map Grid.toRows)
private def box23072_11_gram67_run0 : Option (Grid 12) := box23072_11_gram67_run0Rows.map Grid.ofRows
private theorem box23072_11_gram67_run0_eq : (box23072_11_gram53_right.bind (run row23072Orientation.signs 32 0x61b521b5215365b2b261b06170617120321061b521b5b253215365b2b2617061321021b5b2532153b261321061b521b5215365b27681b2617120321061b521b5b253215365b2b2617061321061b521b5b25321537681b2617120321021b5215365b286b1b26161b565b261b0b253b351b251b051)) = box23072_11_gram67_run0 := by decide +kernel

private def box23072_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram67_run0.bind (run row23072Orientation.signs 26 0x61b521b5215365b2b261b06170617120321061b521b5b253215365b2b2617061321021b5b2532153b261321061b521b5215365b2))).map Grid.toRows)
private def box23072_11_gram67_run32 : Option (Grid 12) := box23072_11_gram67_run32Rows.map Grid.ofRows
private theorem box23072_11_gram67_run32_eq : (box23072_11_gram67_run0.bind (run row23072Orientation.signs 26 0x61b521b5215365b2b261b06170617120321061b521b5b253215365b2b2617061321021b5b2532153b261321061b521b5215365b2)) = box23072_11_gram67_run32 := by decide +kernel

private theorem box23072_11_gram67_run : box23072_11_gram53_right.bind (run row23072Orientation.signs 58 0x61b521b5215365b2b261b06170617120321061b521b5b253215365b2b2617061321021b5b2532153b261321061b521b5215365b27681b2617120321061b521b5b253215365b2b2617061321061b521b5b25321537681b2617120321021b5215365b286b1b26161b565b261b0b253b351b251b051) = box23072_11_gram67_run32 :=
  run_from_eq row23072Orientation.signs 32 26 0x61b521b5215365b2b261b06170617120321061b521b5b253215365b2b2617061321021b5b2532153b261321061b521b5215365b27681b2617120321061b521b5b253215365b2b2617061321061b521b5b25321537681b2617120321021b5215365b286b1b26161b565b261b0b253b351b251b051 box23072_11_gram67_run0_eq (box23072_11_gram67_run32_eq)

private def box23072_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram67_run32 0 0 0 5 (186737609111148) false).map Grid.toRows)
private def box23072_11_gram67_left : Option (Grid 12) := box23072_11_gram67_leftRows.map Grid.ofRows
private theorem box23072_11_gram67_left_eq : splitChild? row23072Orientation.signs box23072_11_gram67_run32 0 0 0 5 (186737609111148) false = box23072_11_gram67_left := by decide +kernel

private def box23072_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram67_run32 0 0 0 5 (186737609111148) true).map Grid.toRows)
private def box23072_11_gram67_right : Option (Grid 12) := box23072_11_gram67_rightRows.map Grid.ofRows
private theorem box23072_11_gram67_right_eq : splitChild? row23072Orientation.signs box23072_11_gram67_run32 0 0 0 5 (186737609111148) true = box23072_11_gram67_right := by decide +kernel

private def box23072_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram67_left.bind (run row23072Orientation.signs 32 0x61a4a174a1647164a671647174617641762164907120612074ba71baa18721b5a1647164706490b3b352b7327681a8617461b26140617621b32161b021b0b4906490b960b7207120321074ba61b521b57385a164b753b253705365b2706260528671b261b061b351b251b051b490b9602150712053103210))).map Grid.toRows)
private def box23072_11_gram68_run0 : Option (Grid 12) := box23072_11_gram68_run0Rows.map Grid.ofRows
private theorem box23072_11_gram68_run0_eq : (box23072_11_gram67_left.bind (run row23072Orientation.signs 32 0x61a4a174a1647164a671647174617641762164907120612074ba71baa18721b5a1647164706490b3b352b7327681a8617461b26140617621b32161b021b0b4906490b960b7207120321074ba61b521b57385a164b753b253705365b2706260528671b261b061b351b251b051b490b9602150712053103210)) = box23072_11_gram68_run0 := by decide +kernel

private def box23072_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram68_run0.bind (run row23072Orientation.signs 28 0x61a4a174a1647164a671647174617641762164907120612074ba71baa18721b5a1647164706490b3b352b7327681a8617461b26140617621))).map Grid.toRows)
private def box23072_11_gram68_run32 : Option (Grid 12) := box23072_11_gram68_run32Rows.map Grid.ofRows
private theorem box23072_11_gram68_run32_eq : (box23072_11_gram68_run0.bind (run row23072Orientation.signs 28 0x61a4a174a1647164a671647174617641762164907120612074ba71baa18721b5a1647164706490b3b352b7327681a8617461b26140617621)) = box23072_11_gram68_run32 := by decide +kernel

private theorem box23072_11_gram68_run : box23072_11_gram67_left.bind (run row23072Orientation.signs 60 0x61a4a174a1647164a671647174617641762164907120612074ba71baa18721b5a1647164706490b3b352b7327681a8617461b26140617621b32161b021b0b4906490b960b7207120321074ba61b521b57385a164b753b253705365b2706260528671b261b061b351b251b051b490b9602150712053103210) = box23072_11_gram68_run32 :=
  run_from_eq row23072Orientation.signs 32 28 0x61a4a174a1647164a671647174617641762164907120612074ba71baa18721b5a1647164706490b3b352b7327681a8617461b26140617621b32161b021b0b4906490b960b7207120321074ba61b521b57385a164b753b253705365b2706260528671b261b061b351b251b051b490b9602150712053103210 box23072_11_gram68_run0_eq (box23072_11_gram68_run32_eq)

def box23072_11_gram68 : Tree 12 := .close 60 0x61a4a174a1647164a671647174617641762164907120612074ba71baa18721b5a1647164706490b3b352b7327681a8617461b26140617621b32161b021b0b4906490b960b7207120321074ba61b521b57385a164b753b253705365b2706260528671b261b061b351b251b051b490b9602150712053103210
private theorem box23072_11_gram68_checked : box23072_11_gram68.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram68_run (by decide +kernel)

private def box23072_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram67_right.bind (run row23072Orientation.signs 32 0x74ba21b5a16471647461b26170614061762161b0b490649061b521b57164215365b260527461b261406161b064907120321074ba61b521b5b253215365b26052b261321061b521b5b753b253215365b27032b261b490b96032107385b2532153b351b05121505310))).map Grid.toRows)
private def box23072_11_gram69_run0 : Option (Grid 12) := box23072_11_gram69_run0Rows.map Grid.ofRows
private theorem box23072_11_gram69_run0_eq : (box23072_11_gram67_right.bind (run row23072Orientation.signs 32 0x74ba21b5a16471647461b26170614061762161b0b490649061b521b57164215365b260527461b261406161b064907120321074ba61b521b5b253215365b26052b261321061b521b5b753b253215365b27032b261b490b96032107385b2532153b351b05121505310)) = box23072_11_gram69_run0 := by decide +kernel

private def box23072_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram69_run0.bind (run row23072Orientation.signs 20 0x74ba21b5a16471647461b26170614061762161b0b490649061b521b57164215365b260527461b261))).map Grid.toRows)
private def box23072_11_gram69_run32 : Option (Grid 12) := box23072_11_gram69_run32Rows.map Grid.ofRows
private theorem box23072_11_gram69_run32_eq : (box23072_11_gram69_run0.bind (run row23072Orientation.signs 20 0x74ba21b5a16471647461b26170614061762161b0b490649061b521b57164215365b260527461b261)) = box23072_11_gram69_run32 := by decide +kernel

private theorem box23072_11_gram69_run : box23072_11_gram67_right.bind (run row23072Orientation.signs 52 0x74ba21b5a16471647461b26170614061762161b0b490649061b521b57164215365b260527461b261406161b064907120321074ba61b521b5b253215365b26052b261321061b521b5b753b253215365b27032b261b490b96032107385b2532153b351b05121505310) = box23072_11_gram69_run32 :=
  run_from_eq row23072Orientation.signs 32 20 0x74ba21b5a16471647461b26170614061762161b0b490649061b521b57164215365b260527461b261406161b064907120321074ba61b521b5b253215365b26052b261321061b521b5b753b253215365b27032b261b490b96032107385b2532153b351b05121505310 box23072_11_gram69_run0_eq (box23072_11_gram69_run32_eq)

private def box23072_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram69_run32 0 0 1 11 (148636230956848) false).map Grid.toRows)
private def box23072_11_gram69_left : Option (Grid 12) := box23072_11_gram69_leftRows.map Grid.ofRows
private theorem box23072_11_gram69_left_eq : splitChild? row23072Orientation.signs box23072_11_gram69_run32 0 0 1 11 (148636230956848) false = box23072_11_gram69_left := by decide +kernel

private def box23072_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram69_run32 0 0 1 11 (148636230956848) true).map Grid.toRows)
private def box23072_11_gram69_right : Option (Grid 12) := box23072_11_gram69_rightRows.map Grid.ofRows
private theorem box23072_11_gram69_right_eq : splitChild? row23072Orientation.signs box23072_11_gram69_run32 0 0 1 11 (148636230956848) true = box23072_11_gram69_right := by decide +kernel

private def box23072_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram69_left.bind (run row23072Orientation.signs 32 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b57164215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b57164b253215365b26052b7817461b2614061b351b0517621b490649071203210))).map Grid.toRows)
private def box23072_11_gram70_run0 : Option (Grid 12) := box23072_11_gram70_run0Rows.map Grid.ofRows
private theorem box23072_11_gram70_run0_eq : (box23072_11_gram69_left.bind (run row23072Orientation.signs 32 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b57164215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b57164b253215365b26052b7817461b2614061b351b0517621b490649071203210)) = box23072_11_gram70_run0 := by decide +kernel

private def box23072_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram70_run0.bind (run row23072Orientation.signs 32 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b571642153))).map Grid.toRows)
private def box23072_11_gram70_run32 : Option (Grid 12) := box23072_11_gram70_run32Rows.map Grid.ofRows
private theorem box23072_11_gram70_run32_eq : (box23072_11_gram70_run0.bind (run row23072Orientation.signs 32 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b571642153)) = box23072_11_gram70_run32 := by decide +kernel

private def box23072_11_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram70_run32.bind (run row23072Orientation.signs 3 0x764164907160))).map Grid.toRows)
private def box23072_11_gram70_run64 : Option (Grid 12) := box23072_11_gram70_run64Rows.map Grid.ofRows
private theorem box23072_11_gram70_run64_eq : (box23072_11_gram70_run32.bind (run row23072Orientation.signs 3 0x764164907160)) = box23072_11_gram70_run64 := by decide +kernel

private theorem box23072_11_gram70_run : box23072_11_gram69_left.bind (run row23072Orientation.signs 67 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b57164215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b57164b253215365b26052b7817461b2614061b351b0517621b490649071203210) = box23072_11_gram70_run64 :=
  run_from_eq row23072Orientation.signs 32 35 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b57164215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b57164b253215365b26052b7817461b2614061b351b0517621b490649071203210 box23072_11_gram70_run0_eq (run_from_eq row23072Orientation.signs 32 3 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b571642153 box23072_11_gram70_run32_eq (box23072_11_gram70_run64_eq))

def box23072_11_gram70 : Tree 12 := .close 67 0x764164907160764074ba706460524061b751762161b0b4906490b960712074ba21b57164215365b260527461b2614061b751762161b0b49064907120321074ba21b57164215365b26052b7817461b2614061762161b0b4906490b9607120321074ba61b521b57164b253215365b26052b7817461b2614061b351b0517621b490649071203210
private theorem box23072_11_gram70_checked : box23072_11_gram70.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram70_run (by decide +kernel)

private def box23072_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram69_right.bind (run row23072Orientation.signs 32 0x764164907160764074ba706490b3b75361b260b2b3527461b26140617621b321732161b021b0b4906490b9607120321074ba71baa18761b521b5716490b3b753b253a861b761b2614061b351b051762161b07120))).map Grid.toRows)
private def box23072_11_gram71_run0 : Option (Grid 12) := box23072_11_gram71_run0Rows.map Grid.ofRows
private theorem box23072_11_gram71_run0_eq : (box23072_11_gram69_right.bind (run row23072Orientation.signs 32 0x764164907160764074ba706490b3b75361b260b2b3527461b26140617621b321732161b021b0b4906490b9607120321074ba71baa18761b521b5716490b3b753b253a861b761b2614061b351b051762161b07120)) = box23072_11_gram71_run0 := by decide +kernel

private def box23072_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram71_run0.bind (run row23072Orientation.signs 10 0x764164907160764074ba706490b3b75361b260b2))).map Grid.toRows)
private def box23072_11_gram71_run32 : Option (Grid 12) := box23072_11_gram71_run32Rows.map Grid.ofRows
private theorem box23072_11_gram71_run32_eq : (box23072_11_gram71_run0.bind (run row23072Orientation.signs 10 0x764164907160764074ba706490b3b75361b260b2)) = box23072_11_gram71_run32 := by decide +kernel

private theorem box23072_11_gram71_run : box23072_11_gram69_right.bind (run row23072Orientation.signs 42 0x764164907160764074ba706490b3b75361b260b2b3527461b26140617621b321732161b021b0b4906490b9607120321074ba71baa18761b521b5716490b3b753b253a861b761b2614061b351b051762161b07120) = box23072_11_gram71_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0x764164907160764074ba706490b3b75361b260b2b3527461b26140617621b321732161b021b0b4906490b9607120321074ba71baa18761b521b5716490b3b753b253a861b761b2614061b351b051762161b07120 box23072_11_gram71_run0_eq (box23072_11_gram71_run32_eq)

def box23072_11_gram71 : Tree 12 := .close 42 0x764164907160764074ba706490b3b75361b260b2b3527461b26140617621b321732161b021b0b4906490b9607120321074ba71baa18761b521b5716490b3b753b253a861b761b2614061b351b051762161b07120
private theorem box23072_11_gram71_checked : box23072_11_gram71.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram71_run (by decide +kernel)

def box23072_11_gram69 : Tree 12 := .split 52 0x74ba21b5a16471647461b26170614061762161b0b490649061b521b57164215365b260527461b261406161b064907120321074ba61b521b5b253215365b26052b261321061b521b5b753b253215365b27032b261b490b96032107385b2532153b351b05121505310 1 11 (148636230956848) box23072_11_gram70 box23072_11_gram71
private theorem box23072_11_gram69_checked : box23072_11_gram69.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram69_run box23072_11_gram69_left_eq box23072_11_gram69_right_eq box23072_11_gram70_checked box23072_11_gram71_checked

def box23072_11_gram67 : Tree 12 := .split 58 0x61b521b5215365b2b261b06170617120321061b521b5b253215365b2b2617061321021b5b2532153b261321061b521b5215365b27681b2617120321061b521b5b253215365b2b2617061321061b521b5b25321537681b2617120321021b5215365b286b1b26161b565b261b0b253b351b251b051 0 5 (186737609111148) box23072_11_gram68 box23072_11_gram69
private theorem box23072_11_gram67_checked : box23072_11_gram67.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram67_run box23072_11_gram67_left_eq box23072_11_gram67_right_eq box23072_11_gram68_checked box23072_11_gram69_checked

def box23072_11_gram53 : Tree 12 := .split 2 0x73855310 1 11 (137441661815780) box23072_11_gram54 box23072_11_gram67
theorem box23072_11_gram53_checked : box23072_11_gram53.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram53_run box23072_11_gram53_left_eq box23072_11_gram53_right_eq box23072_11_gram54_checked box23072_11_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
