module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

/-! # Gram checks for row 27919 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram0_left.bind (run row27919Orientation.signs 8 0x321092b621b5b175b287b78182717351))).map Grid.toRows)
private def box27919_5_gram1_run0 : Option (Grid 12) := box27919_5_gram1_run0Rows.map Grid.ofRows
private theorem box27919_5_gram1_run0_eq : (box27919_5_gram0_left.bind (run row27919Orientation.signs 8 0x321092b621b5b175b287b78182717351)) = box27919_5_gram1_run0 := by decide +kernel

private theorem box27919_5_gram1_run : box27919_5_gram0_left.bind (run row27919Orientation.signs 8 0x321092b621b5b175b287b78182717351) = box27919_5_gram1_run0 :=
  box27919_5_gram1_run0_eq

private def box27919_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram1_run0 0 0 3 7 (81667850810512) false).map Grid.toRows)
private def box27919_5_gram1_left : Option (Grid 12) := box27919_5_gram1_leftRows.map Grid.ofRows
private theorem box27919_5_gram1_left_eq : splitChild? row27919Orientation.signs box27919_5_gram1_run0 0 0 3 7 (81667850810512) false = box27919_5_gram1_left := by decide +kernel

private def box27919_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram1_run0 0 0 3 7 (81667850810512) true).map Grid.toRows)
private def box27919_5_gram1_right : Option (Grid 12) := box27919_5_gram1_rightRows.map Grid.ofRows
private theorem box27919_5_gram1_right_eq : splitChild? row27919Orientation.signs box27919_5_gram1_run0 0 0 3 7 (81667850810512) true = box27919_5_gram1_right := by decide +kernel

private theorem box27919_5_gram2_run : box27919_5_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_5_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_5_gram1_left

private def box27919_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram1_left 0 0 1 7 (-152612373931944) false).map Grid.toRows)
private def box27919_5_gram2_left : Option (Grid 12) := box27919_5_gram2_leftRows.map Grid.ofRows
private theorem box27919_5_gram2_left_eq : splitChild? row27919Orientation.signs box27919_5_gram1_left 0 0 1 7 (-152612373931944) false = box27919_5_gram2_left := by decide +kernel

private def box27919_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram1_left 0 0 1 7 (-152612373931944) true).map Grid.toRows)
private def box27919_5_gram2_right : Option (Grid 12) := box27919_5_gram2_rightRows.map Grid.ofRows
private theorem box27919_5_gram2_right_eq : splitChild? row27919Orientation.signs box27919_5_gram1_left 0 0 1 7 (-152612373931944) true = box27919_5_gram2_right := by decide +kernel

private def box27919_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram2_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_5_gram3_run0 : Option (Grid 12) := box27919_5_gram3_run0Rows.map Grid.ofRows
private theorem box27919_5_gram3_run0_eq : (box27919_5_gram2_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_5_gram3_run0 := by decide +kernel

private theorem box27919_5_gram3_run : box27919_5_gram2_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_5_gram3_run0 :=
  box27919_5_gram3_run0_eq

def box27919_5_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27919_5_gram3_checked : box27919_5_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram3_run (by decide +kernel)

private def box27919_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram2_right.bind (run row27919Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27919_5_gram4_run0 : Option (Grid 12) := box27919_5_gram4_run0Rows.map Grid.ofRows
private theorem box27919_5_gram4_run0_eq : (box27919_5_gram2_right.bind (run row27919Orientation.signs 1 0xb175)) = box27919_5_gram4_run0 := by decide +kernel

private theorem box27919_5_gram4_run : box27919_5_gram2_right.bind (run row27919Orientation.signs 1 0xb175) = box27919_5_gram4_run0 :=
  box27919_5_gram4_run0_eq

private def box27919_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram4_run0 0 0 3 7 (50325702524099) false).map Grid.toRows)
private def box27919_5_gram4_left : Option (Grid 12) := box27919_5_gram4_leftRows.map Grid.ofRows
private theorem box27919_5_gram4_left_eq : splitChild? row27919Orientation.signs box27919_5_gram4_run0 0 0 3 7 (50325702524099) false = box27919_5_gram4_left := by decide +kernel

private def box27919_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram4_run0 0 0 3 7 (50325702524099) true).map Grid.toRows)
private def box27919_5_gram4_right : Option (Grid 12) := box27919_5_gram4_rightRows.map Grid.ofRows
private theorem box27919_5_gram4_right_eq : splitChild? row27919Orientation.signs box27919_5_gram4_run0 0 0 3 7 (50325702524099) true = box27919_5_gram4_right := by decide +kernel

private def box27919_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram4_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_5_gram5_run0 : Option (Grid 12) := box27919_5_gram5_run0Rows.map Grid.ofRows
private theorem box27919_5_gram5_run0_eq : (box27919_5_gram4_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_5_gram5_run0 := by decide +kernel

private theorem box27919_5_gram5_run : box27919_5_gram4_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_5_gram5_run0 :=
  box27919_5_gram5_run0_eq

private def box27919_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram5_run0 0 0 1 7 (-132553200170421) false).map Grid.toRows)
private def box27919_5_gram5_left : Option (Grid 12) := box27919_5_gram5_leftRows.map Grid.ofRows
private theorem box27919_5_gram5_left_eq : splitChild? row27919Orientation.signs box27919_5_gram5_run0 0 0 1 7 (-132553200170421) false = box27919_5_gram5_left := by decide +kernel

private def box27919_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram5_run0 0 0 1 7 (-132553200170421) true).map Grid.toRows)
private def box27919_5_gram5_right : Option (Grid 12) := box27919_5_gram5_rightRows.map Grid.ofRows
private theorem box27919_5_gram5_right_eq : splitChild? row27919Orientation.signs box27919_5_gram5_run0 0 0 1 7 (-132553200170421) true = box27919_5_gram5_right := by decide +kernel

private def box27919_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram5_left.bind (run row27919Orientation.signs 32 0x9753925360b2b352b05140514031b321532150219450435021303210504140315021435021303210528792b676b265b22130321085b7b28782b1b751b451425140518541504150212130321021b5b175b7815471437182713271))).map Grid.toRows)
private def box27919_5_gram6_run0 : Option (Grid 12) := box27919_5_gram6_run0Rows.map Grid.ofRows
private theorem box27919_5_gram6_run0_eq : (box27919_5_gram5_left.bind (run row27919Orientation.signs 32 0x9753925360b2b352b05140514031b321532150219450435021303210504140315021435021303210528792b676b265b22130321085b7b28782b1b751b451425140518541504150212130321021b5b175b7815471437182713271)) = box27919_5_gram6_run0 := by decide +kernel

private def box27919_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram6_run0.bind (run row27919Orientation.signs 13 0x9753925360b2b352b05140514031b32153215021945043502130))).map Grid.toRows)
private def box27919_5_gram6_run32 : Option (Grid 12) := box27919_5_gram6_run32Rows.map Grid.ofRows
private theorem box27919_5_gram6_run32_eq : (box27919_5_gram6_run0.bind (run row27919Orientation.signs 13 0x9753925360b2b352b05140514031b32153215021945043502130)) = box27919_5_gram6_run32 := by decide +kernel

private theorem box27919_5_gram6_run : box27919_5_gram5_left.bind (run row27919Orientation.signs 45 0x9753925360b2b352b05140514031b321532150219450435021303210504140315021435021303210528792b676b265b22130321085b7b28782b1b751b451425140518541504150212130321021b5b175b7815471437182713271) = box27919_5_gram6_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x9753925360b2b352b05140514031b321532150219450435021303210504140315021435021303210528792b676b265b22130321085b7b28782b1b751b451425140518541504150212130321021b5b175b7815471437182713271 box27919_5_gram6_run0_eq (box27919_5_gram6_run32_eq)

private def box27919_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram6_run32 0 0 3 7 (34654628380892) false).map Grid.toRows)
private def box27919_5_gram6_left : Option (Grid 12) := box27919_5_gram6_leftRows.map Grid.ofRows
private theorem box27919_5_gram6_left_eq : splitChild? row27919Orientation.signs box27919_5_gram6_run32 0 0 3 7 (34654628380892) false = box27919_5_gram6_left := by decide +kernel

private def box27919_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram6_run32 0 0 3 7 (34654628380892) true).map Grid.toRows)
private def box27919_5_gram6_right : Option (Grid 12) := box27919_5_gram6_rightRows.map Grid.ofRows
private theorem box27919_5_gram6_right_eq : splitChild? row27919Orientation.signs box27919_5_gram6_run32 0 0 3 7 (34654628380892) true = box27919_5_gram6_right := by decide +kernel

private def box27919_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram6_left.bind (run row27919Orientation.signs 32 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173907360735073975391b2b352b052763253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387527390735073975343717031))).map Grid.toRows)
private def box27919_5_gram7_run0 : Option (Grid 12) := box27919_5_gram7_run0Rows.map Grid.ofRows
private theorem box27919_5_gram7_run0_eq : (box27919_5_gram6_left.bind (run row27919Orientation.signs 32 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173907360735073975391b2b352b052763253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387527390735073975343717031)) = box27919_5_gram7_run0 := by decide +kernel

private def box27919_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram7_run0.bind (run row27919Orientation.signs 32 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173))).map Grid.toRows)
private def box27919_5_gram7_run32 : Option (Grid 12) := box27919_5_gram7_run32Rows.map Grid.ofRows
private theorem box27919_5_gram7_run32_eq : (box27919_5_gram7_run0.bind (run row27919Orientation.signs 32 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173)) = box27919_5_gram7_run32 := by decide +kernel

private def box27919_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram7_run32.bind (run row27919Orientation.signs 8 0x21a661b5a274a1746174a76365b27632))).map Grid.toRows)
private def box27919_5_gram7_run64 : Option (Grid 12) := box27919_5_gram7_run64Rows.map Grid.ofRows
private theorem box27919_5_gram7_run64_eq : (box27919_5_gram7_run32.bind (run row27919Orientation.signs 8 0x21a661b5a274a1746174a76365b27632)) = box27919_5_gram7_run64 := by decide +kernel

private theorem box27919_5_gram7_run : box27919_5_gram6_left.bind (run row27919Orientation.signs 72 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173907360735073975391b2b352b052763253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387527390735073975343717031) = box27919_5_gram7_run64 :=
  run_from_eq row27919Orientation.signs 32 40 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173907360735073975391b2b352b052763253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387527390735073975343717031 box27919_5_gram7_run0_eq (run_from_eq row27919Orientation.signs 32 8 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173 box27919_5_gram7_run32_eq (box27919_5_gram7_run64_eq))

def box27919_5_gram7 : Tree 12 := .close 72 0x21a661b5a274a1746174a76365b2763264b1b4906320a3b963b964a961b561749673527390736073975365b2b352b052ba427632a2b142b1ba215321b49094509740632063b964a9a194967352739173907360735073975391b2b352b052763253219450974063b9527390735073965365b2b3529152403153219450974063b996b76387527390735073975343717031
private theorem box27919_5_gram7_checked : box27919_5_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram7_run (by decide +kernel)

private def box27919_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram6_right.bind (run row27919Orientation.signs 32 0x96a496739753945395b24372645263527632653242b1b2815321b49097402130321063b964a9528792b664858175857382739073965394539253705396b265b24372b3526352b281b081b05142314031b321532150219740213063203210528782732173b07380736052437132717031))).map Grid.toRows)
private def box27919_5_gram8_run0 : Option (Grid 12) := box27919_5_gram8_run0Rows.map Grid.ofRows
private theorem box27919_5_gram8_run0_eq : (box27919_5_gram6_right.bind (run row27919Orientation.signs 32 0x96a496739753945395b24372645263527632653242b1b2815321b49097402130321063b964a9528792b664858175857382739073965394539253705396b265b24372b3526352b281b081b05142314031b321532150219740213063203210528782732173b07380736052437132717031)) = box27919_5_gram8_run0 := by decide +kernel

private def box27919_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram8_run0.bind (run row27919Orientation.signs 24 0x96a496739753945395b24372645263527632653242b1b2815321b49097402130321063b964a9528792b6648581758573))).map Grid.toRows)
private def box27919_5_gram8_run32 : Option (Grid 12) := box27919_5_gram8_run32Rows.map Grid.ofRows
private theorem box27919_5_gram8_run32_eq : (box27919_5_gram8_run0.bind (run row27919Orientation.signs 24 0x96a496739753945395b24372645263527632653242b1b2815321b49097402130321063b964a9528792b6648581758573)) = box27919_5_gram8_run32 := by decide +kernel

private theorem box27919_5_gram8_run : box27919_5_gram6_right.bind (run row27919Orientation.signs 56 0x96a496739753945395b24372645263527632653242b1b2815321b49097402130321063b964a9528792b664858175857382739073965394539253705396b265b24372b3526352b281b081b05142314031b321532150219740213063203210528782732173b07380736052437132717031) = box27919_5_gram8_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x96a496739753945395b24372645263527632653242b1b2815321b49097402130321063b964a9528792b664858175857382739073965394539253705396b265b24372b3526352b281b081b05142314031b321532150219740213063203210528782732173b07380736052437132717031 box27919_5_gram8_run0_eq (box27919_5_gram8_run32_eq)

def box27919_5_gram8 : Tree 12 := .close 56 0x96a496739753945395b24372645263527632653242b1b2815321b49097402130321063b964a9528792b664858175857382739073965394539253705396b265b24372b3526352b281b081b05142314031b321532150219740213063203210528782732173b07380736052437132717031
private theorem box27919_5_gram8_checked : box27919_5_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram8_run (by decide +kernel)

def box27919_5_gram6 : Tree 12 := .split 45 0x9753925360b2b352b05140514031b321532150219450435021303210504140315021435021303210528792b676b265b22130321085b7b28782b1b751b451425140518541504150212130321021b5b175b7815471437182713271 3 7 (34654628380892) box27919_5_gram7 box27919_5_gram8
private theorem box27919_5_gram6_checked : box27919_5_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram6_run box27919_5_gram6_left_eq box27919_5_gram6_right_eq box27919_5_gram7_checked box27919_5_gram8_checked

private def box27919_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_5_gram9_run0 : Option (Grid 12) := box27919_5_gram9_run0Rows.map Grid.ofRows
private theorem box27919_5_gram9_run0_eq : (box27919_5_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_5_gram9_run0 := by decide +kernel

private theorem box27919_5_gram9_run : box27919_5_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_5_gram9_run0 :=
  box27919_5_gram9_run0_eq

private def box27919_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram9_run0 0 0 3 7 (34654628380892) false).map Grid.toRows)
private def box27919_5_gram9_left : Option (Grid 12) := box27919_5_gram9_leftRows.map Grid.ofRows
private theorem box27919_5_gram9_left_eq : splitChild? row27919Orientation.signs box27919_5_gram9_run0 0 0 3 7 (34654628380892) false = box27919_5_gram9_left := by decide +kernel

private def box27919_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram9_run0 0 0 3 7 (34654628380892) true).map Grid.toRows)
private def box27919_5_gram9_right : Option (Grid 12) := box27919_5_gram9_rightRows.map Grid.ofRows
private theorem box27919_5_gram9_right_eq : splitChild? row27919Orientation.signs box27919_5_gram9_run0 0 0 3 7 (34654628380892) true = box27919_5_gram9_right := by decide +kernel

private def box27919_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram9_left.bind (run row27919Orientation.signs 9 0x917321739753615253414031437553414371))).map Grid.toRows)
private def box27919_5_gram10_run0 : Option (Grid 12) := box27919_5_gram10_run0Rows.map Grid.ofRows
private theorem box27919_5_gram10_run0_eq : (box27919_5_gram9_left.bind (run row27919Orientation.signs 9 0x917321739753615253414031437553414371)) = box27919_5_gram10_run0 := by decide +kernel

private theorem box27919_5_gram10_run : box27919_5_gram9_left.bind (run row27919Orientation.signs 9 0x917321739753615253414031437553414371) = box27919_5_gram10_run0 :=
  box27919_5_gram10_run0_eq

private def box27919_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram10_run0 0 0 1 7 (-122523613289660) false).map Grid.toRows)
private def box27919_5_gram10_left : Option (Grid 12) := box27919_5_gram10_leftRows.map Grid.ofRows
private theorem box27919_5_gram10_left_eq : splitChild? row27919Orientation.signs box27919_5_gram10_run0 0 0 1 7 (-122523613289660) false = box27919_5_gram10_left := by decide +kernel

private def box27919_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram10_run0 0 0 1 7 (-122523613289660) true).map Grid.toRows)
private def box27919_5_gram10_right : Option (Grid 12) := box27919_5_gram10_rightRows.map Grid.ofRows
private theorem box27919_5_gram10_right_eq : splitChild? row27919Orientation.signs box27919_5_gram10_run0 0 0 1 7 (-122523613289660) true = box27919_5_gram10_right := by decide +kernel

private def box27919_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram10_left.bind (run row27919Orientation.signs 32 0x312032b921a9a2b6b2a692a5b375a574a17452739173a763a25392537681a7415341ba219740213063b961a96387a395a295b3754375a574a17476835273917390739753965365b2b352a791534140313270974063b996b76387b287b375b175a194527391739073945392539143b352b7817681547143718271327170313210))).map Grid.toRows)
private def box27919_5_gram11_run0 : Option (Grid 12) := box27919_5_gram11_run0Rows.map Grid.ofRows
private theorem box27919_5_gram11_run0_eq : (box27919_5_gram10_left.bind (run row27919Orientation.signs 32 0x312032b921a9a2b6b2a692a5b375a574a17452739173a763a25392537681a7415341ba219740213063b961a96387a395a295b3754375a574a17476835273917390739753965365b2b352a791534140313270974063b996b76387b287b375b175a194527391739073945392539143b352b7817681547143718271327170313210)) = box27919_5_gram11_run0 := by decide +kernel

private def box27919_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram11_run0.bind (run row27919Orientation.signs 32 0x312032b921a9a2b6b2a692a5b375a574a17452739173a763a25392537681a7415341ba219740213063b961a96387a395a295b3754375a574a174768352739173))).map Grid.toRows)
private def box27919_5_gram11_run32 : Option (Grid 12) := box27919_5_gram11_run32Rows.map Grid.ofRows
private theorem box27919_5_gram11_run32_eq : (box27919_5_gram11_run0.bind (run row27919Orientation.signs 32 0x312032b921a9a2b6b2a692a5b375a574a17452739173a763a25392537681a7415341ba219740213063b961a96387a395a295b3754375a574a174768352739173)) = box27919_5_gram11_run32 := by decide +kernel

private theorem box27919_5_gram11_run : box27919_5_gram10_left.bind (run row27919Orientation.signs 64 0x312032b921a9a2b6b2a692a5b375a574a17452739173a763a25392537681a7415341ba219740213063b961a96387a395a295b3754375a574a17476835273917390739753965365b2b352a791534140313270974063b996b76387b287b375b175a194527391739073945392539143b352b7817681547143718271327170313210) = box27919_5_gram11_run32 :=
  run_from_eq row27919Orientation.signs 32 32 0x312032b921a9a2b6b2a692a5b375a574a17452739173a763a25392537681a7415341ba219740213063b961a96387a395a295b3754375a574a17476835273917390739753965365b2b352a791534140313270974063b996b76387b287b375b175a194527391739073945392539143b352b7817681547143718271327170313210 box27919_5_gram11_run0_eq (box27919_5_gram11_run32_eq)

def box27919_5_gram11 : Tree 12 := .close 64 0x312032b921a9a2b6b2a692a5b375a574a17452739173a763a25392537681a7415341ba219740213063b961a96387a395a295b3754375a574a17476835273917390739753965365b2b352a791534140313270974063b996b76387b287b375b175a194527391739073945392539143b352b7817681547143718271327170313210
private theorem box27919_5_gram11_checked : box27919_5_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram11_run (by decide +kernel)

private def box27919_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram10_right.bind (run row27919Orientation.signs 29 0xa231a3212130321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19452739073945391435471437170313210))).map Grid.toRows)
private def box27919_5_gram12_run0 : Option (Grid 12) := box27919_5_gram12_run0Rows.map Grid.ofRows
private theorem box27919_5_gram12_run0_eq : (box27919_5_gram10_right.bind (run row27919Orientation.signs 29 0xa231a3212130321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19452739073945391435471437170313210)) = box27919_5_gram12_run0 := by decide +kernel

private theorem box27919_5_gram12_run : box27919_5_gram10_right.bind (run row27919Orientation.signs 29 0xa231a3212130321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19452739073945391435471437170313210) = box27919_5_gram12_run0 :=
  box27919_5_gram12_run0_eq

def box27919_5_gram12 : Tree 12 := .close 29 0xa231a3212130321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19452739073945391435471437170313210
private theorem box27919_5_gram12_checked : box27919_5_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram12_run (by decide +kernel)

def box27919_5_gram10 : Tree 12 := .split 9 0x917321739753615253414031437553414371 1 7 (-122523613289660) box27919_5_gram11 box27919_5_gram12
private theorem box27919_5_gram10_checked : box27919_5_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram10_run box27919_5_gram10_left_eq box27919_5_gram10_right_eq box27919_5_gram11_checked box27919_5_gram12_checked

private def box27919_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram9_right.bind (run row27919Orientation.signs 10 0x3210527321303210917397535341213043713271))).map Grid.toRows)
private def box27919_5_gram13_run0 : Option (Grid 12) := box27919_5_gram13_run0Rows.map Grid.ofRows
private theorem box27919_5_gram13_run0_eq : (box27919_5_gram9_right.bind (run row27919Orientation.signs 10 0x3210527321303210917397535341213043713271)) = box27919_5_gram13_run0 := by decide +kernel

private theorem box27919_5_gram13_run : box27919_5_gram9_right.bind (run row27919Orientation.signs 10 0x3210527321303210917397535341213043713271) = box27919_5_gram13_run0 :=
  box27919_5_gram13_run0_eq

private def box27919_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram13_run0 0 0 1 7 (-122523613289660) false).map Grid.toRows)
private def box27919_5_gram13_left : Option (Grid 12) := box27919_5_gram13_leftRows.map Grid.ofRows
private theorem box27919_5_gram13_left_eq : splitChild? row27919Orientation.signs box27919_5_gram13_run0 0 0 1 7 (-122523613289660) false = box27919_5_gram13_left := by decide +kernel

private def box27919_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram13_run0 0 0 1 7 (-122523613289660) true).map Grid.toRows)
private def box27919_5_gram13_right : Option (Grid 12) := box27919_5_gram13_rightRows.map Grid.ofRows
private theorem box27919_5_gram13_right_eq : splitChild? row27919Orientation.signs box27919_5_gram13_run0 0 0 1 7 (-122523613289660) true = box27919_5_gram13_right := by decide +kernel

private def box27919_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram13_left.bind (run row27919Orientation.signs 32 0x32a5a395a593a372a562a790a7409740a54032105287a395a295a09592a4a0948573827352739073a2539253a54365b2a0626052b2814231a0319740854021303210a395a2955273507397539453a25392539053a5434251a541854153414031502121303210b175a394a1945273217380739453b78154714371827132717031))).map Grid.toRows)
private def box27919_5_gram14_run0 : Option (Grid 12) := box27919_5_gram14_run0Rows.map Grid.ofRows
private theorem box27919_5_gram14_run0_eq : (box27919_5_gram13_left.bind (run row27919Orientation.signs 32 0x32a5a395a593a372a562a790a7409740a54032105287a395a295a09592a4a0948573827352739073a2539253a54365b2a0626052b2814231a0319740854021303210a395a2955273507397539453a25392539053a5434251a541854153414031502121303210b175a394a1945273217380739453b78154714371827132717031)) = box27919_5_gram14_run0 := by decide +kernel

private def box27919_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram14_run0.bind (run row27919Orientation.signs 32 0x32a5a395a593a372a562a790a7409740a54032105287a395a295a09592a4a0948573827352739073a2539253a54365b2a0626052b2814231a031974085402130))).map Grid.toRows)
private def box27919_5_gram14_run32 : Option (Grid 12) := box27919_5_gram14_run32Rows.map Grid.ofRows
private theorem box27919_5_gram14_run32_eq : (box27919_5_gram14_run0.bind (run row27919Orientation.signs 32 0x32a5a395a593a372a562a790a7409740a54032105287a395a295a09592a4a0948573827352739073a2539253a54365b2a0626052b2814231a031974085402130)) = box27919_5_gram14_run32 := by decide +kernel

private theorem box27919_5_gram14_run : box27919_5_gram13_left.bind (run row27919Orientation.signs 64 0x32a5a395a593a372a562a790a7409740a54032105287a395a295a09592a4a0948573827352739073a2539253a54365b2a0626052b2814231a0319740854021303210a395a2955273507397539453a25392539053a5434251a541854153414031502121303210b175a394a1945273217380739453b78154714371827132717031) = box27919_5_gram14_run32 :=
  run_from_eq row27919Orientation.signs 32 32 0x32a5a395a593a372a562a790a7409740a54032105287a395a295a09592a4a0948573827352739073a2539253a54365b2a0626052b2814231a0319740854021303210a395a2955273507397539453a25392539053a5434251a541854153414031502121303210b175a394a1945273217380739453b78154714371827132717031 box27919_5_gram14_run0_eq (box27919_5_gram14_run32_eq)

def box27919_5_gram14 : Tree 12 := .close 64 0x32a5a395a593a372a562a790a7409740a54032105287a395a295a09592a4a0948573827352739073a2539253a54365b2a0626052b2814231a0319740854021303210a395a2955273507397539453a25392539053a5434251a541854153414031502121303210b175a394a1945273217380739453b78154714371827132717031
private theorem box27919_5_gram14_checked : box27919_5_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram14_run (by decide +kernel)

private def box27919_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram13_right.bind (run row27919Orientation.signs 32 0xa062a231a0316021213061a832a5a3956184a574a174a872a372a790a74081739073a253a053a843a543a06261526052a791504140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341a03140313270a394a19494539143547143717031))).map Grid.toRows)
private def box27919_5_gram15_run0 : Option (Grid 12) := box27919_5_gram15_run0Rows.map Grid.ofRows
private theorem box27919_5_gram15_run0_eq : (box27919_5_gram13_right.bind (run row27919Orientation.signs 32 0xa062a231a0316021213061a832a5a3956184a574a174a872a372a790a74081739073a253a053a843a543a06261526052a791504140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341a03140313270a394a19494539143547143717031)) = box27919_5_gram15_run0 := by decide +kernel

private def box27919_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram15_run0.bind (run row27919Orientation.signs 29 0xa062a231a0316021213061a832a5a3956184a574a174a872a372a790a74081739073a253a053a843a543a06261526052a7915041403150219740))).map Grid.toRows)
private def box27919_5_gram15_run32 : Option (Grid 12) := box27919_5_gram15_run32Rows.map Grid.ofRows
private theorem box27919_5_gram15_run32_eq : (box27919_5_gram15_run0.bind (run row27919Orientation.signs 29 0xa062a231a0316021213061a832a5a3956184a574a174a872a372a790a74081739073a253a053a843a543a06261526052a7915041403150219740)) = box27919_5_gram15_run32 := by decide +kernel

private theorem box27919_5_gram15_run : box27919_5_gram13_right.bind (run row27919Orientation.signs 61 0xa062a231a0316021213061a832a5a3956184a574a174a872a372a790a74081739073a253a053a843a543a06261526052a791504140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341a03140313270a394a19494539143547143717031) = box27919_5_gram15_run32 :=
  run_from_eq row27919Orientation.signs 32 29 0xa062a231a0316021213061a832a5a3956184a574a174a872a372a790a74081739073a253a053a843a543a06261526052a791504140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341a03140313270a394a19494539143547143717031 box27919_5_gram15_run0_eq (box27919_5_gram15_run32_eq)

def box27919_5_gram15 : Tree 12 := .close 61 0xa062a231a0316021213061a832a5a3956184a574a174a872a372a790a74081739073a253a053a843a543a06261526052a791504140315021974021305287a395a295847543758175a574857382735273907397539453a2539253a543a7918571a54185415341a03140313270a394a19494539143547143717031
private theorem box27919_5_gram15_checked : box27919_5_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram15_run (by decide +kernel)

def box27919_5_gram13 : Tree 12 := .split 10 0x3210527321303210917397535341213043713271 1 7 (-122523613289660) box27919_5_gram14 box27919_5_gram15
private theorem box27919_5_gram13_checked : box27919_5_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram13_run box27919_5_gram13_left_eq box27919_5_gram13_right_eq box27919_5_gram14_checked box27919_5_gram15_checked

def box27919_5_gram9 : Tree 12 := .split 3 0x945043755471 3 7 (34654628380892) box27919_5_gram10 box27919_5_gram13
private theorem box27919_5_gram9_checked : box27919_5_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram9_run box27919_5_gram9_left_eq box27919_5_gram9_right_eq box27919_5_gram10_checked box27919_5_gram13_checked

def box27919_5_gram5 : Tree 12 := .split 1 0x9783 1 7 (-132553200170421) box27919_5_gram6 box27919_5_gram9
private theorem box27919_5_gram5_checked : box27919_5_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram5_run box27919_5_gram5_left_eq box27919_5_gram5_right_eq box27919_5_gram6_checked box27919_5_gram9_checked

private def box27919_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram4_right.bind (run row27919Orientation.signs 10 0x5021321082732130321021303210213097833271))).map Grid.toRows)
private def box27919_5_gram16_run0 : Option (Grid 12) := box27919_5_gram16_run0Rows.map Grid.ofRows
private theorem box27919_5_gram16_run0_eq : (box27919_5_gram4_right.bind (run row27919Orientation.signs 10 0x5021321082732130321021303210213097833271)) = box27919_5_gram16_run0 := by decide +kernel

private theorem box27919_5_gram16_run : box27919_5_gram4_right.bind (run row27919Orientation.signs 10 0x5021321082732130321021303210213097833271) = box27919_5_gram16_run0 :=
  box27919_5_gram16_run0_eq

private def box27919_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram16_run0 0 0 1 7 (-132553200170421) false).map Grid.toRows)
private def box27919_5_gram16_left : Option (Grid 12) := box27919_5_gram16_leftRows.map Grid.ofRows
private theorem box27919_5_gram16_left_eq : splitChild? row27919Orientation.signs box27919_5_gram16_run0 0 0 1 7 (-132553200170421) false = box27919_5_gram16_left := by decide +kernel

private def box27919_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram16_run0 0 0 1 7 (-132553200170421) true).map Grid.toRows)
private def box27919_5_gram16_right : Option (Grid 12) := box27919_5_gram16_rightRows.map Grid.ofRows
private theorem box27919_5_gram16_right_eq : splitChild? row27919Orientation.signs box27919_5_gram16_run0 0 0 1 7 (-132553200170421) true = box27919_5_gram16_right := by decide +kernel

private def box27919_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram16_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_5_gram17_run0 : Option (Grid 12) := box27919_5_gram17_run0Rows.map Grid.ofRows
private theorem box27919_5_gram17_run0_eq : (box27919_5_gram16_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_5_gram17_run0 := by decide +kernel

private theorem box27919_5_gram17_run : box27919_5_gram16_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_5_gram17_run0 :=
  box27919_5_gram17_run0_eq

def box27919_5_gram17 : Tree 12 := .close 1 0x3271
private theorem box27919_5_gram17_checked : box27919_5_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram17_run (by decide +kernel)

private def box27919_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram16_right.bind (run row27919Orientation.signs 5 0x85415321528754718521))).map Grid.toRows)
private def box27919_5_gram18_run0 : Option (Grid 12) := box27919_5_gram18_run0Rows.map Grid.ofRows
private theorem box27919_5_gram18_run0_eq : (box27919_5_gram16_right.bind (run row27919Orientation.signs 5 0x85415321528754718521)) = box27919_5_gram18_run0 := by decide +kernel

private theorem box27919_5_gram18_run : box27919_5_gram16_right.bind (run row27919Orientation.signs 5 0x85415321528754718521) = box27919_5_gram18_run0 :=
  box27919_5_gram18_run0_eq

private def box27919_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram18_run0 0 0 3 7 (65996776667305) false).map Grid.toRows)
private def box27919_5_gram18_left : Option (Grid 12) := box27919_5_gram18_leftRows.map Grid.ofRows
private theorem box27919_5_gram18_left_eq : splitChild? row27919Orientation.signs box27919_5_gram18_run0 0 0 3 7 (65996776667305) false = box27919_5_gram18_left := by decide +kernel

private def box27919_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram18_run0 0 0 3 7 (65996776667305) true).map Grid.toRows)
private def box27919_5_gram18_right : Option (Grid 12) := box27919_5_gram18_rightRows.map Grid.ofRows
private theorem box27919_5_gram18_right_eq : splitChild? row27919Orientation.signs box27919_5_gram18_run0 0 0 3 7 (65996776667305) true = box27919_5_gram18_right := by decide +kernel

private def box27919_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram18_left.bind (run row27919Orientation.signs 10 0x5321435052878573915242515321528785739253))).map Grid.toRows)
private def box27919_5_gram19_run0 : Option (Grid 12) := box27919_5_gram19_run0Rows.map Grid.ofRows
private theorem box27919_5_gram19_run0_eq : (box27919_5_gram18_left.bind (run row27919Orientation.signs 10 0x5321435052878573915242515321528785739253)) = box27919_5_gram19_run0 := by decide +kernel

private theorem box27919_5_gram19_run : box27919_5_gram18_left.bind (run row27919Orientation.signs 10 0x5321435052878573915242515321528785739253) = box27919_5_gram19_run0 :=
  box27919_5_gram19_run0_eq

private def box27919_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram19_run0 0 0 1 7 (-122523613289660) false).map Grid.toRows)
private def box27919_5_gram19_left : Option (Grid 12) := box27919_5_gram19_leftRows.map Grid.ofRows
private theorem box27919_5_gram19_left_eq : splitChild? row27919Orientation.signs box27919_5_gram19_run0 0 0 1 7 (-122523613289660) false = box27919_5_gram19_left := by decide +kernel

private def box27919_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram19_run0 0 0 1 7 (-122523613289660) true).map Grid.toRows)
private def box27919_5_gram19_right : Option (Grid 12) := box27919_5_gram19_rightRows.map Grid.ofRows
private theorem box27919_5_gram19_right_eq : splitChild? row27919Orientation.signs box27919_5_gram19_run0 0 0 1 7 (-122523613289660) true = box27919_5_gram19_right := by decide +kernel

private def box27919_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram19_left.bind (run row27919Orientation.signs 30 0xa592a5625287a29592a485739453a2539253a54365b24372b2814251a541854153212130321052878175a39421739453437254714371827142713271))).map Grid.toRows)
private def box27919_5_gram20_run0 : Option (Grid 12) := box27919_5_gram20_run0Rows.map Grid.ofRows
private theorem box27919_5_gram20_run0_eq : (box27919_5_gram19_left.bind (run row27919Orientation.signs 30 0xa592a5625287a29592a485739453a2539253a54365b24372b2814251a541854153212130321052878175a39421739453437254714371827142713271)) = box27919_5_gram20_run0 := by decide +kernel

private theorem box27919_5_gram20_run : box27919_5_gram19_left.bind (run row27919Orientation.signs 30 0xa592a5625287a29592a485739453a2539253a54365b24372b2814251a541854153212130321052878175a39421739453437254714371827142713271) = box27919_5_gram20_run0 :=
  box27919_5_gram20_run0_eq

def box27919_5_gram20 : Tree 12 := .close 30 0xa592a5625287a29592a485739453a2539253a54365b24372b2814251a541854153212130321052878175a39421739453437254714371827142713271
private theorem box27919_5_gram20_checked : box27919_5_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram20_run (by decide +kernel)

private def box27919_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram19_right.bind (run row27919Orientation.signs 32 0xa395a36563a495a365a3a593a54364a2a592a372a532a790a740632063a95287a395a295a09592a46084a25392539053a54365b2a0626052b281847142518541a0315287a395a29592a485738173807350739753945392537053a5434251a5418541534140318175a394a1949453547143717031))).map Grid.toRows)
private def box27919_5_gram21_run0 : Option (Grid 12) := box27919_5_gram21_run0Rows.map Grid.ofRows
private theorem box27919_5_gram21_run0_eq : (box27919_5_gram19_right.bind (run row27919Orientation.signs 32 0xa395a36563a495a365a3a593a54364a2a592a372a532a790a740632063a95287a395a295a09592a46084a25392539053a54365b2a0626052b281847142518541a0315287a395a29592a485738173807350739753945392537053a5434251a5418541534140318175a394a1949453547143717031)) = box27919_5_gram21_run0 := by decide +kernel

private def box27919_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram21_run0.bind (run row27919Orientation.signs 26 0xa395a36563a495a365a3a593a54364a2a592a372a532a790a740632063a95287a395a295a09592a46084a25392539053a54365b2))).map Grid.toRows)
private def box27919_5_gram21_run32 : Option (Grid 12) := box27919_5_gram21_run32Rows.map Grid.ofRows
private theorem box27919_5_gram21_run32_eq : (box27919_5_gram21_run0.bind (run row27919Orientation.signs 26 0xa395a36563a495a365a3a593a54364a2a592a372a532a790a740632063a95287a395a295a09592a46084a25392539053a54365b2)) = box27919_5_gram21_run32 := by decide +kernel

private theorem box27919_5_gram21_run : box27919_5_gram19_right.bind (run row27919Orientation.signs 58 0xa395a36563a495a365a3a593a54364a2a592a372a532a790a740632063a95287a395a295a09592a46084a25392539053a54365b2a0626052b281847142518541a0315287a395a29592a485738173807350739753945392537053a5434251a5418541534140318175a394a1949453547143717031) = box27919_5_gram21_run32 :=
  run_from_eq row27919Orientation.signs 32 26 0xa395a36563a495a365a3a593a54364a2a592a372a532a790a740632063a95287a395a295a09592a46084a25392539053a54365b2a0626052b281847142518541a0315287a395a29592a485738173807350739753945392537053a5434251a5418541534140318175a394a1949453547143717031 box27919_5_gram21_run0_eq (box27919_5_gram21_run32_eq)

def box27919_5_gram21 : Tree 12 := .close 58 0xa395a36563a495a365a3a593a54364a2a592a372a532a790a740632063a95287a395a295a09592a46084a25392539053a54365b2a0626052b281847142518541a0315287a395a29592a485738173807350739753945392537053a5434251a5418541534140318175a394a1949453547143717031
private theorem box27919_5_gram21_checked : box27919_5_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram21_run (by decide +kernel)

def box27919_5_gram19 : Tree 12 := .split 10 0x5321435052878573915242515321528785739253 1 7 (-122523613289660) box27919_5_gram20 box27919_5_gram21
private theorem box27919_5_gram19_checked : box27919_5_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram19_run box27919_5_gram19_left_eq box27919_5_gram19_right_eq box27919_5_gram20_checked box27919_5_gram21_checked

private def box27919_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram18_right.bind (run row27919Orientation.signs 32 0x926596a4965394536453925365b2659243726352b28142818471547143714251732153212130321063b9b387528792b6b7859683987385738273925365b26352b15281327132b2818541b321732153219870213063208120321052878573827321738073975360527032503232717031))).map Grid.toRows)
private def box27919_5_gram22_run0 : Option (Grid 12) := box27919_5_gram22_run0Rows.map Grid.ofRows
private theorem box27919_5_gram22_run0_eq : (box27919_5_gram18_right.bind (run row27919Orientation.signs 32 0x926596a4965394536453925365b2659243726352b28142818471547143714251732153212130321063b9b387528792b6b7859683987385738273925365b26352b15281327132b2818541b321732153219870213063208120321052878573827321738073975360527032503232717031)) = box27919_5_gram22_run0 := by decide +kernel

private def box27919_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram22_run0.bind (run row27919Orientation.signs 24 0x926596a4965394536453925365b2659243726352b28142818471547143714251732153212130321063b9b387528792b6))).map Grid.toRows)
private def box27919_5_gram22_run32 : Option (Grid 12) := box27919_5_gram22_run32Rows.map Grid.ofRows
private theorem box27919_5_gram22_run32_eq : (box27919_5_gram22_run0.bind (run row27919Orientation.signs 24 0x926596a4965394536453925365b2659243726352b28142818471547143714251732153212130321063b9b387528792b6)) = box27919_5_gram22_run32 := by decide +kernel

private theorem box27919_5_gram22_run : box27919_5_gram18_right.bind (run row27919Orientation.signs 56 0x926596a4965394536453925365b2659243726352b28142818471547143714251732153212130321063b9b387528792b6b7859683987385738273925365b26352b15281327132b2818541b321732153219870213063208120321052878573827321738073975360527032503232717031) = box27919_5_gram22_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x926596a4965394536453925365b2659243726352b28142818471547143714251732153212130321063b9b387528792b6b7859683987385738273925365b26352b15281327132b2818541b321732153219870213063208120321052878573827321738073975360527032503232717031 box27919_5_gram22_run0_eq (box27919_5_gram22_run32_eq)

def box27919_5_gram22 : Tree 12 := .close 56 0x926596a4965394536453925365b2659243726352b28142818471547143714251732153212130321063b9b387528792b6b7859683987385738273925365b26352b15281327132b2818541b321732153219870213063208120321052878573827321738073975360527032503232717031
private theorem box27919_5_gram22_checked : box27919_5_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram22_run (by decide +kernel)

def box27919_5_gram18 : Tree 12 := .split 5 0x85415321528754718521 3 7 (65996776667305) box27919_5_gram19 box27919_5_gram22
private theorem box27919_5_gram18_checked : box27919_5_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram18_run box27919_5_gram18_left_eq box27919_5_gram18_right_eq box27919_5_gram19_checked box27919_5_gram22_checked

def box27919_5_gram16 : Tree 12 := .split 10 0x5021321082732130321021303210213097833271 1 7 (-132553200170421) box27919_5_gram17 box27919_5_gram18
private theorem box27919_5_gram16_checked : box27919_5_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram16_run box27919_5_gram16_left_eq box27919_5_gram16_right_eq box27919_5_gram17_checked box27919_5_gram18_checked

def box27919_5_gram4 : Tree 12 := .split 1 0xb175 3 7 (50325702524099) box27919_5_gram5 box27919_5_gram16
private theorem box27919_5_gram4_checked : box27919_5_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram4_run box27919_5_gram4_left_eq box27919_5_gram4_right_eq box27919_5_gram5_checked box27919_5_gram16_checked

def box27919_5_gram2 : Tree 12 := .split 0 0x0 1 7 (-152612373931944) box27919_5_gram3 box27919_5_gram4
private theorem box27919_5_gram2_checked : box27919_5_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram2_run box27919_5_gram2_left_eq box27919_5_gram2_right_eq box27919_5_gram3_checked box27919_5_gram4_checked

private def box27919_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_5_gram23_run0 : Option (Grid 12) := box27919_5_gram23_run0Rows.map Grid.ofRows
private theorem box27919_5_gram23_run0_eq : (box27919_5_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_5_gram23_run0 := by decide +kernel

private theorem box27919_5_gram23_run : box27919_5_gram1_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_5_gram23_run0 :=
  box27919_5_gram23_run0_eq

def box27919_5_gram23 : Tree 12 := .close 3 0x321021733271
private theorem box27919_5_gram23_checked : box27919_5_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram23_run (by decide +kernel)

def box27919_5_gram1 : Tree 12 := .split 8 0x321092b621b5b175b287b78182717351 3 7 (81667850810512) box27919_5_gram2 box27919_5_gram23
theorem box27919_5_gram1_checked : box27919_5_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram1_run box27919_5_gram1_left_eq box27919_5_gram1_right_eq box27919_5_gram2_checked box27919_5_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
