module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

/-! # Gram checks for row 27919 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram0_left.bind (run row27919Orientation.signs 4 0x92b6b286b7818271))).map Grid.toRows)
private def box27919_3_gram1_run0 : Option (Grid 12) := box27919_3_gram1_run0Rows.map Grid.ofRows
private theorem box27919_3_gram1_run0_eq : (box27919_3_gram0_left.bind (run row27919Orientation.signs 4 0x92b6b286b7818271)) = box27919_3_gram1_run0 := by decide +kernel

private theorem box27919_3_gram1_run : box27919_3_gram0_left.bind (run row27919Orientation.signs 4 0x92b6b286b7818271) = box27919_3_gram1_run0 :=
  box27919_3_gram1_run0_eq

private def box27919_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram1_run0 0 0 3 7 (81895707081688) false).map Grid.toRows)
private def box27919_3_gram1_left : Option (Grid 12) := box27919_3_gram1_leftRows.map Grid.ofRows
private theorem box27919_3_gram1_left_eq : splitChild? row27919Orientation.signs box27919_3_gram1_run0 0 0 3 7 (81895707081688) false = box27919_3_gram1_left := by decide +kernel

private def box27919_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram1_run0 0 0 3 7 (81895707081688) true).map Grid.toRows)
private def box27919_3_gram1_right : Option (Grid 12) := box27919_3_gram1_rightRows.map Grid.ofRows
private theorem box27919_3_gram1_right_eq : splitChild? row27919Orientation.signs box27919_3_gram1_run0 0 0 3 7 (81895707081688) true = box27919_3_gram1_right := by decide +kernel

private theorem box27919_3_gram2_run : box27919_3_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram1_left

private def box27919_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram1_left 0 0 1 7 (-156530024248980) false).map Grid.toRows)
private def box27919_3_gram2_left : Option (Grid 12) := box27919_3_gram2_leftRows.map Grid.ofRows
private theorem box27919_3_gram2_left_eq : splitChild? row27919Orientation.signs box27919_3_gram1_left 0 0 1 7 (-156530024248980) false = box27919_3_gram2_left := by decide +kernel

private def box27919_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram1_left 0 0 1 7 (-156530024248980) true).map Grid.toRows)
private def box27919_3_gram2_right : Option (Grid 12) := box27919_3_gram2_rightRows.map Grid.ofRows
private theorem box27919_3_gram2_right_eq : splitChild? row27919Orientation.signs box27919_3_gram1_left 0 0 1 7 (-156530024248980) true = box27919_3_gram2_right := by decide +kernel

private def box27919_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram2_left.bind (run row27919Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27919_3_gram3_run0 : Option (Grid 12) := box27919_3_gram3_run0Rows.map Grid.ofRows
private theorem box27919_3_gram3_run0_eq : (box27919_3_gram2_left.bind (run row27919Orientation.signs 2 0x80628271)) = box27919_3_gram3_run0 := by decide +kernel

private theorem box27919_3_gram3_run : box27919_3_gram2_left.bind (run row27919Orientation.signs 2 0x80628271) = box27919_3_gram3_run0 :=
  box27919_3_gram3_run0_eq

def box27919_3_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27919_3_gram3_checked : box27919_3_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram3_run (by decide +kernel)

private def box27919_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram2_right.bind (run row27919Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27919_3_gram4_run0 : Option (Grid 12) := box27919_3_gram4_run0Rows.map Grid.ofRows
private theorem box27919_3_gram4_run0_eq : (box27919_3_gram2_right.bind (run row27919Orientation.signs 1 0xb175)) = box27919_3_gram4_run0 := by decide +kernel

private theorem box27919_3_gram4_run : box27919_3_gram2_right.bind (run row27919Orientation.signs 1 0xb175) = box27919_3_gram4_run0 :=
  box27919_3_gram4_run0_eq

private def box27919_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram4_run0 0 0 3 7 (49361986119165) false).map Grid.toRows)
private def box27919_3_gram4_left : Option (Grid 12) := box27919_3_gram4_leftRows.map Grid.ofRows
private theorem box27919_3_gram4_left_eq : splitChild? row27919Orientation.signs box27919_3_gram4_run0 0 0 3 7 (49361986119165) false = box27919_3_gram4_left := by decide +kernel

private def box27919_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram4_run0 0 0 3 7 (49361986119165) true).map Grid.toRows)
private def box27919_3_gram4_right : Option (Grid 12) := box27919_3_gram4_rightRows.map Grid.ofRows
private theorem box27919_3_gram4_right_eq : splitChild? row27919Orientation.signs box27919_3_gram4_run0 0 0 3 7 (49361986119165) true = box27919_3_gram4_right := by decide +kernel

private theorem box27919_3_gram5_run : box27919_3_gram4_left.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram4_left :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram4_left

private def box27919_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram4_left 0 0 1 7 (-133788485105212) false).map Grid.toRows)
private def box27919_3_gram5_left : Option (Grid 12) := box27919_3_gram5_leftRows.map Grid.ofRows
private theorem box27919_3_gram5_left_eq : splitChild? row27919Orientation.signs box27919_3_gram4_left 0 0 1 7 (-133788485105212) false = box27919_3_gram5_left := by decide +kernel

private def box27919_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram4_left 0 0 1 7 (-133788485105212) true).map Grid.toRows)
private def box27919_3_gram5_right : Option (Grid 12) := box27919_3_gram5_rightRows.map Grid.ofRows
private theorem box27919_3_gram5_right_eq : splitChild? row27919Orientation.signs box27919_3_gram4_left 0 0 1 7 (-133788485105212) true = box27919_3_gram5_right := by decide +kernel

private def box27919_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram5_left.bind (run row27919Orientation.signs 32 0x3210b321532150219450974021303210507397539253403153214350974021303210528792b6945021303210b28782b1b7514051854150212130321021b5b475b17585b2b78154714371827132717031))).map Grid.toRows)
private def box27919_3_gram6_run0 : Option (Grid 12) := box27919_3_gram6_run0Rows.map Grid.ofRows
private theorem box27919_3_gram6_run0_eq : (box27919_3_gram5_left.bind (run row27919Orientation.signs 32 0x3210b321532150219450974021303210507397539253403153214350974021303210528792b6945021303210b28782b1b7514051854150212130321021b5b475b17585b2b78154714371827132717031)) = box27919_3_gram6_run0 := by decide +kernel

private def box27919_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram6_run0.bind (run row27919Orientation.signs 8 0x3210b321532150219450974021303210))).map Grid.toRows)
private def box27919_3_gram6_run32 : Option (Grid 12) := box27919_3_gram6_run32Rows.map Grid.ofRows
private theorem box27919_3_gram6_run32_eq : (box27919_3_gram6_run0.bind (run row27919Orientation.signs 8 0x3210b321532150219450974021303210)) = box27919_3_gram6_run32 := by decide +kernel

private theorem box27919_3_gram6_run : box27919_3_gram5_left.bind (run row27919Orientation.signs 40 0x3210b321532150219450974021303210507397539253403153214350974021303210528792b6945021303210b28782b1b7514051854150212130321021b5b475b17585b2b78154714371827132717031) = box27919_3_gram6_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x3210b321532150219450974021303210507397539253403153214350974021303210528792b6945021303210b28782b1b7514051854150212130321021b5b475b17585b2b78154714371827132717031 box27919_3_gram6_run0_eq (box27919_3_gram6_run32_eq)

private def box27919_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram6_run32 0 0 3 7 (33095125637903) false).map Grid.toRows)
private def box27919_3_gram6_left : Option (Grid 12) := box27919_3_gram6_leftRows.map Grid.ofRows
private theorem box27919_3_gram6_left_eq : splitChild? row27919Orientation.signs box27919_3_gram6_run32 0 0 3 7 (33095125637903) false = box27919_3_gram6_left := by decide +kernel

private def box27919_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram6_run32 0 0 3 7 (33095125637903) true).map Grid.toRows)
private def box27919_3_gram6_right : Option (Grid 12) := box27919_3_gram6_rightRows.map Grid.ofRows
private theorem box27919_3_gram6_right_eq : splitChild? row27919Orientation.signs box27919_3_gram6_run32 0 0 3 7 (33095125637903) true = box27919_3_gram6_right := by decide +kernel

private def box27919_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram6_left.bind (run row27919Orientation.signs 32 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5a1945273917390735073965365b276b153219450974063b961b5917552739073507365b2b3526152403153219450974096b76387527390735073975343717031))).map Grid.toRows)
private def box27919_3_gram7_run0 : Option (Grid 12) := box27919_3_gram7_run0Rows.map Grid.ofRows
private theorem box27919_3_gram7_run0_eq : (box27919_3_gram6_left.bind (run row27919Orientation.signs 32 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5a1945273917390735073965365b276b153219450974063b961b5917552739073507365b2b3526152403153219450974096b76387527390735073975343717031)) = box27919_3_gram7_run0 := by decide +kernel

private def box27919_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram7_run0.bind (run row27919Orientation.signs 32 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5))).map Grid.toRows)
private def box27919_3_gram7_run32 : Option (Grid 12) := box27919_3_gram7_run32Rows.map Grid.ofRows
private theorem box27919_3_gram7_run32_eq : (box27919_3_gram7_run0.bind (run row27919Orientation.signs 32 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5)) = box27919_3_gram7_run32 := by decide +kernel

private def box27919_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram7_run32.bind (run row27919Orientation.signs 32 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a094527390735073))).map Grid.toRows)
private def box27919_3_gram7_run64 : Option (Grid 12) := box27919_3_gram7_run64Rows.map Grid.ofRows
private theorem box27919_3_gram7_run64_eq : (box27919_3_gram7_run32.bind (run row27919Orientation.signs 32 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a094527390735073)) = box27919_3_gram7_run64 := by decide +kernel

private def box27919_3_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram7_run64.bind (run row27919Orientation.signs 18 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a094))).map Grid.toRows)
private def box27919_3_gram7_run96 : Option (Grid 12) := box27919_3_gram7_run96Rows.map Grid.ofRows
private theorem box27919_3_gram7_run96_eq : (box27919_3_gram7_run64.bind (run row27919Orientation.signs 18 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a094)) = box27919_3_gram7_run96 := by decide +kernel

private theorem box27919_3_gram7_run : box27919_3_gram6_left.bind (run row27919Orientation.signs 114 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5a1945273917390735073965365b276b153219450974063b961b5917552739073507365b2b3526152403153219450974096b76387527390735073975343717031) = box27919_3_gram7_run96 :=
  run_from_eq row27919Orientation.signs 32 82 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5a1945273917390735073965365b276b153219450974063b961b5917552739073507365b2b3526152403153219450974096b76387527390735073975343717031 box27919_3_gram7_run0_eq (run_from_eq row27919Orientation.signs 32 50 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5 box27919_3_gram7_run32_eq (run_from_eq row27919Orientation.signs 32 18 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a094527390735073 box27919_3_gram7_run64_eq (box27919_3_gram7_run96_eq)))

def box27919_3_gram7 : Tree 12 := .close 114 0xa6b1ba81ba61a861ba2161a9a174a8739653a790a062a3b963b9a2b961b560959175a0949073507397539653925365b2ba2153219740954063b9a295a1745273917390739653b352a521532154909450a7409740954063b96387a295a0945273907350739653925365b276b1a2b1a541a031a52153215490945097409540a3b963b9a194527390735073965365b2b3526152a2b1ba21532154909450974063b9638761b5a1945273917390735073965365b276b153219450974063b961b5917552739073507365b2b3526152403153219450974096b76387527390735073975343717031
private theorem box27919_3_gram7_checked : box27919_3_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram7_run (by decide +kernel)

private def box27919_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram6_right.bind (run row27919Orientation.signs 32 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753705376b265b291b2b3529152b281b081b05140514031b7218521b32153215021945043509740213032105287a573827321739073807350737053437132717031))).map Grid.toRows)
private def box27919_3_gram8_run0 : Option (Grid 12) := box27919_3_gram8_run0Rows.map Grid.ofRows
private theorem box27919_3_gram8_run0_eq : (box27919_3_gram6_right.bind (run row27919Orientation.signs 32 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753705376b265b291b2b3529152b281b081b05140514031b7218521b32153215021945043509740213032105287a573827321739073807350737053437132717031)) = box27919_3_gram8_run0 := by decide +kernel

private def box27919_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram8_run0.bind (run row27919Orientation.signs 32 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753))).map Grid.toRows)
private def box27919_3_gram8_run32 : Option (Grid 12) := box27919_3_gram8_run32Rows.map Grid.ofRows
private theorem box27919_3_gram8_run32_eq : (box27919_3_gram8_run0.bind (run row27919Orientation.signs 32 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753)) = box27919_3_gram8_run32 := by decide +kernel

private def box27919_3_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram8_run32.bind (run row27919Orientation.signs 19 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a4827396536453))).map Grid.toRows)
private def box27919_3_gram8_run64 : Option (Grid 12) := box27919_3_gram8_run64Rows.map Grid.ofRows
private theorem box27919_3_gram8_run64_eq : (box27919_3_gram8_run32.bind (run row27919Orientation.signs 19 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a4827396536453)) = box27919_3_gram8_run64 := by decide +kernel

private theorem box27919_3_gram8_run : box27919_3_gram6_right.bind (run row27919Orientation.signs 83 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753705376b265b291b2b3529152b281b081b05140514031b7218521b32153215021945043509740213032105287a573827321739073807350737053437132717031) = box27919_3_gram8_run64 :=
  run_from_eq row27919Orientation.signs 32 51 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753705376b265b291b2b3529152b281b081b05140514031b7218521b32153215021945043509740213032105287a573827321739073807350737053437132717031 box27919_3_gram8_run0_eq (run_from_eq row27919Orientation.signs 32 19 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753 box27919_3_gram8_run32_eq (box27919_3_gram8_run64_eq))

def box27919_3_gram8 : Tree 12 := .close 83 0xa162a1526152a5326532532121303210a3b963b9a2b932b9528792a6a29596a48273965364539253a54365b243726352ba42a2b142b1b281b4514251a541ba21b3215321b4905490945021306320321063b996b752878175a394a19485738273907350739753705376b265b291b2b3529152b281b081b05140514031b7218521b32153215021945043509740213032105287a573827321739073807350737053437132717031
private theorem box27919_3_gram8_checked : box27919_3_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram8_run (by decide +kernel)

def box27919_3_gram6 : Tree 12 := .split 40 0x3210b321532150219450974021303210507397539253403153214350974021303210528792b6945021303210b28782b1b7514051854150212130321021b5b475b17585b2b78154714371827132717031 3 7 (33095125637903) box27919_3_gram7 box27919_3_gram8
private theorem box27919_3_gram6_checked : box27919_3_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram6_run box27919_3_gram6_left_eq box27919_3_gram6_right_eq box27919_3_gram7_checked box27919_3_gram8_checked

private def box27919_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_3_gram9_run0 : Option (Grid 12) := box27919_3_gram9_run0Rows.map Grid.ofRows
private theorem box27919_3_gram9_run0_eq : (box27919_3_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_3_gram9_run0 := by decide +kernel

private theorem box27919_3_gram9_run : box27919_3_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_3_gram9_run0 :=
  box27919_3_gram9_run0_eq

private def box27919_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram9_run0 0 0 3 7 (33095125637903) false).map Grid.toRows)
private def box27919_3_gram9_left : Option (Grid 12) := box27919_3_gram9_leftRows.map Grid.ofRows
private theorem box27919_3_gram9_left_eq : splitChild? row27919Orientation.signs box27919_3_gram9_run0 0 0 3 7 (33095125637903) false = box27919_3_gram9_left := by decide +kernel

private def box27919_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram9_run0 0 0 3 7 (33095125637903) true).map Grid.toRows)
private def box27919_3_gram9_right : Option (Grid 12) := box27919_3_gram9_rightRows.map Grid.ofRows
private theorem box27919_3_gram9_right_eq : splitChild? row27919Orientation.signs box27919_3_gram9_run0 0 0 3 7 (33095125637903) true = box27919_3_gram9_right := by decide +kernel

private def box27919_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram9_left.bind (run row27919Orientation.signs 10 0x9173975353414031437553419740945343717031))).map Grid.toRows)
private def box27919_3_gram10_run0 : Option (Grid 12) := box27919_3_gram10_run0Rows.map Grid.ofRows
private theorem box27919_3_gram10_run0_eq : (box27919_3_gram9_left.bind (run row27919Orientation.signs 10 0x9173975353414031437553419740945343717031)) = box27919_3_gram10_run0 := by decide +kernel

private theorem box27919_3_gram10_run : box27919_3_gram9_left.bind (run row27919Orientation.signs 10 0x9173975353414031437553419740945343717031) = box27919_3_gram10_run0 :=
  box27919_3_gram10_run0_eq

private def box27919_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram10_run0 0 0 1 7 (-122417715533328) false).map Grid.toRows)
private def box27919_3_gram10_left : Option (Grid 12) := box27919_3_gram10_leftRows.map Grid.ofRows
private theorem box27919_3_gram10_left_eq : splitChild? row27919Orientation.signs box27919_3_gram10_run0 0 0 1 7 (-122417715533328) false = box27919_3_gram10_left := by decide +kernel

private def box27919_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram10_run0 0 0 1 7 (-122417715533328) true).map Grid.toRows)
private def box27919_3_gram10_right : Option (Grid 12) := box27919_3_gram10_rightRows.map Grid.ofRows
private theorem box27919_3_gram10_right_eq : splitChild? row27919Orientation.signs box27919_3_gram10_run0 0 0 1 7 (-122417715533328) true = box27919_3_gram10_right := by decide +kernel

private def box27919_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram10_left.bind (run row27919Orientation.signs 28 0x321021a992a532a5a395a295a574a1749253a791a741a17491745273917321739753a791534132709740a194945391435471437132717031))).map Grid.toRows)
private def box27919_3_gram11_run0 : Option (Grid 12) := box27919_3_gram11_run0Rows.map Grid.ofRows
private theorem box27919_3_gram11_run0_eq : (box27919_3_gram10_left.bind (run row27919Orientation.signs 28 0x321021a992a532a5a395a295a574a1749253a791a741a17491745273917321739753a791534132709740a194945391435471437132717031)) = box27919_3_gram11_run0 := by decide +kernel

private theorem box27919_3_gram11_run : box27919_3_gram10_left.bind (run row27919Orientation.signs 28 0x321021a992a532a5a395a295a574a1749253a791a741a17491745273917321739753a791534132709740a194945391435471437132717031) = box27919_3_gram11_run0 :=
  box27919_3_gram11_run0_eq

def box27919_3_gram11 : Tree 12 := .close 28 0x321021a992a532a5a395a295a574a1749253a791a741a17491745273917321739753a791534132709740a194945391435471437132717031
private theorem box27919_3_gram11_checked : box27919_3_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram11_run (by decide +kernel)

private def box27919_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram10_right.bind (run row27919Orientation.signs 23 0x321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19494539143547143717031))).map Grid.toRows)
private def box27919_3_gram12_run0 : Option (Grid 12) := box27919_3_gram12_run0Rows.map Grid.ofRows
private theorem box27919_3_gram12_run0_eq : (box27919_3_gram10_right.bind (run row27919Orientation.signs 23 0x321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19494539143547143717031)) = box27919_3_gram12_run0 := by decide +kernel

private theorem box27919_3_gram12_run : box27919_3_gram10_right.bind (run row27919Orientation.signs 23 0x321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19494539143547143717031) = box27919_3_gram12_run0 :=
  box27919_3_gram12_run0_eq

def box27919_3_gram12 : Tree 12 := .close 23 0x321021a992a532a5a395a295a574a17452739173217397539253a791534132709740a19494539143547143717031
private theorem box27919_3_gram12_checked : box27919_3_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram12_run (by decide +kernel)

def box27919_3_gram10 : Tree 12 := .split 10 0x9173975353414031437553419740945343717031 1 7 (-122417715533328) box27919_3_gram11 box27919_3_gram12
private theorem box27919_3_gram10_checked : box27919_3_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram10_run box27919_3_gram10_left_eq box27919_3_gram10_right_eq box27919_3_gram11_checked box27919_3_gram12_checked

private def box27919_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram9_right.bind (run row27919Orientation.signs 10 0x4031974032109753945353412130437132717031))).map Grid.toRows)
private def box27919_3_gram13_run0 : Option (Grid 12) := box27919_3_gram13_run0Rows.map Grid.ofRows
private theorem box27919_3_gram13_run0_eq : (box27919_3_gram9_right.bind (run row27919Orientation.signs 10 0x4031974032109753945353412130437132717031)) = box27919_3_gram13_run0 := by decide +kernel

private theorem box27919_3_gram13_run : box27919_3_gram9_right.bind (run row27919Orientation.signs 10 0x4031974032109753945353412130437132717031) = box27919_3_gram13_run0 :=
  box27919_3_gram13_run0_eq

private def box27919_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram13_run0 0 0 1 7 (-122417715533328) false).map Grid.toRows)
private def box27919_3_gram13_left : Option (Grid 12) := box27919_3_gram13_leftRows.map Grid.ofRows
private theorem box27919_3_gram13_left_eq : splitChild? row27919Orientation.signs box27919_3_gram13_run0 0 0 1 7 (-122417715533328) false = box27919_3_gram13_left := by decide +kernel

private def box27919_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram13_run0 0 0 1 7 (-122417715533328) true).map Grid.toRows)
private def box27919_3_gram13_right : Option (Grid 12) := box27919_3_gram13_rightRows.map Grid.ofRows
private theorem box27919_3_gram13_right_eq : splitChild? row27919Orientation.signs box27919_3_gram13_run0 0 0 1 7 (-122417715533328) true = box27919_3_gram13_right := by decide +kernel

private def box27919_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram13_left.bind (run row27919Orientation.signs 32 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6a395a194527391739073507397539453a543b2814051a5418541534140315021974021303210b175a394a1942173807394539143b78154714371827132717031))).map Grid.toRows)
private def box27919_3_gram14_run0 : Option (Grid 12) := box27919_3_gram14_run0Rows.map Grid.ofRows
private theorem box27919_3_gram14_run0_eq : (box27919_3_gram13_left.bind (run row27919Orientation.signs 32 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6a395a194527391739073507397539453a543b2814051a5418541534140315021974021303210b175a394a1942173807394539143b78154714371827132717031)) = box27919_3_gram14_run0 := by decide +kernel

private def box27919_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram14_run0.bind (run row27919Orientation.signs 32 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6))).map Grid.toRows)
private def box27919_3_gram14_run32 : Option (Grid 12) := box27919_3_gram14_run32Rows.map Grid.ofRows
private theorem box27919_3_gram14_run32_eq : (box27919_3_gram14_run0.bind (run row27919Orientation.signs 32 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6)) = box27919_3_gram14_run32 := by decide +kernel

private def box27919_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram14_run32.bind (run row27919Orientation.signs 4 0xa354a593a372a562))).map Grid.toRows)
private def box27919_3_gram14_run64 : Option (Grid 12) := box27919_3_gram14_run64Rows.map Grid.ofRows
private theorem box27919_3_gram14_run64_eq : (box27919_3_gram14_run32.bind (run row27919Orientation.signs 4 0xa354a593a372a562)) = box27919_3_gram14_run64 := by decide +kernel

private theorem box27919_3_gram14_run : box27919_3_gram13_left.bind (run row27919Orientation.signs 68 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6a395a194527391739073507397539453a543b2814051a5418541534140315021974021303210b175a394a1942173807394539143b78154714371827132717031) = box27919_3_gram14_run64 :=
  run_from_eq row27919Orientation.signs 32 36 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6a395a194527391739073507397539453a543b2814051a5418541534140315021974021303210b175a394a1942173807394539143b78154714371827132717031 box27919_3_gram14_run0_eq (run_from_eq row27919Orientation.signs 32 4 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6 box27919_3_gram14_run32_eq (box27919_3_gram14_run64_eq))

def box27919_3_gram14 : Tree 12 := .close 68 0xa354a593a372a562a790a7403210a2b992b6b2a6925365b2a0626052ba21213032105287b2a6a295a094a17485738273527390739253a543a791a031ba21974085402130321092b6a395a194527391739073507397539453a543b2814051a5418541534140315021974021303210b175a394a1942173807394539143b78154714371827132717031
private theorem box27919_3_gram14_checked : box27919_3_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram14_run (by decide +kernel)

private def box27919_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram13_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a1749173a2539253a532a790a5402130a395a094a57490739453a0626052a7919740a295a5745273917390739753a2539253a543a791a54153415041a031403132709740a394a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_3_gram15_run0 : Option (Grid 12) := box27919_3_gram15_run0Rows.map Grid.ofRows
private theorem box27919_3_gram15_run0_eq : (box27919_3_gram13_right.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a1749173a2539253a532a790a5402130a395a094a57490739453a0626052a7919740a295a5745273917390739753a2539253a543a791a54153415041a031403132709740a394a19452739173975394535471537143717031)) = box27919_3_gram15_run0 := by decide +kernel

private def box27919_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram15_run0.bind (run row27919Orientation.signs 18 0x321021a992a532a5a395a574a1749173a2539253a532a790a5402130a395a094a5749073))).map Grid.toRows)
private def box27919_3_gram15_run32 : Option (Grid 12) := box27919_3_gram15_run32Rows.map Grid.ofRows
private theorem box27919_3_gram15_run32_eq : (box27919_3_gram15_run0.bind (run row27919Orientation.signs 18 0x321021a992a532a5a395a574a1749173a2539253a532a790a5402130a395a094a5749073)) = box27919_3_gram15_run32 := by decide +kernel

private theorem box27919_3_gram15_run : box27919_3_gram13_right.bind (run row27919Orientation.signs 50 0x321021a992a532a5a395a574a1749173a2539253a532a790a5402130a395a094a57490739453a0626052a7919740a295a5745273917390739753a2539253a543a791a54153415041a031403132709740a394a19452739173975394535471537143717031) = box27919_3_gram15_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x321021a992a532a5a395a574a1749173a2539253a532a790a5402130a395a094a57490739453a0626052a7919740a295a5745273917390739753a2539253a543a791a54153415041a031403132709740a394a19452739173975394535471537143717031 box27919_3_gram15_run0_eq (box27919_3_gram15_run32_eq)

def box27919_3_gram15 : Tree 12 := .close 50 0x321021a992a532a5a395a574a1749173a2539253a532a790a5402130a395a094a57490739453a0626052a7919740a295a5745273917390739753a2539253a543a791a54153415041a031403132709740a394a19452739173975394535471537143717031
private theorem box27919_3_gram15_checked : box27919_3_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram15_run (by decide +kernel)

def box27919_3_gram13 : Tree 12 := .split 10 0x4031974032109753945353412130437132717031 1 7 (-122417715533328) box27919_3_gram14 box27919_3_gram15
private theorem box27919_3_gram13_checked : box27919_3_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram13_run box27919_3_gram13_left_eq box27919_3_gram13_right_eq box27919_3_gram14_checked box27919_3_gram15_checked

def box27919_3_gram9 : Tree 12 := .split 3 0x945043755471 3 7 (33095125637903) box27919_3_gram10 box27919_3_gram13
private theorem box27919_3_gram9_checked : box27919_3_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram9_run box27919_3_gram9_left_eq box27919_3_gram9_right_eq box27919_3_gram10_checked box27919_3_gram13_checked

def box27919_3_gram5 : Tree 12 := .split 0 0x0 1 7 (-133788485105212) box27919_3_gram6 box27919_3_gram9
private theorem box27919_3_gram5_checked : box27919_3_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram5_run box27919_3_gram5_left_eq box27919_3_gram5_right_eq box27919_3_gram6_checked box27919_3_gram9_checked

private def box27919_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram4_right.bind (run row27919Orientation.signs 10 0x8521502121303210827321303210213032103271))).map Grid.toRows)
private def box27919_3_gram16_run0 : Option (Grid 12) := box27919_3_gram16_run0Rows.map Grid.ofRows
private theorem box27919_3_gram16_run0_eq : (box27919_3_gram4_right.bind (run row27919Orientation.signs 10 0x8521502121303210827321303210213032103271)) = box27919_3_gram16_run0 := by decide +kernel

private theorem box27919_3_gram16_run : box27919_3_gram4_right.bind (run row27919Orientation.signs 10 0x8521502121303210827321303210213032103271) = box27919_3_gram16_run0 :=
  box27919_3_gram16_run0_eq

private def box27919_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram16_run0 0 0 1 7 (-133788485105212) false).map Grid.toRows)
private def box27919_3_gram16_left : Option (Grid 12) := box27919_3_gram16_leftRows.map Grid.ofRows
private theorem box27919_3_gram16_left_eq : splitChild? row27919Orientation.signs box27919_3_gram16_run0 0 0 1 7 (-133788485105212) false = box27919_3_gram16_left := by decide +kernel

private def box27919_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram16_run0 0 0 1 7 (-133788485105212) true).map Grid.toRows)
private def box27919_3_gram16_right : Option (Grid 12) := box27919_3_gram16_rightRows.map Grid.ofRows
private theorem box27919_3_gram16_right_eq : splitChild? row27919Orientation.signs box27919_3_gram16_run0 0 0 1 7 (-133788485105212) true = box27919_3_gram16_right := by decide +kernel

private def box27919_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram16_left.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_3_gram17_run0 : Option (Grid 12) := box27919_3_gram17_run0Rows.map Grid.ofRows
private theorem box27919_3_gram17_run0_eq : (box27919_3_gram16_left.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_3_gram17_run0 := by decide +kernel

private theorem box27919_3_gram17_run : box27919_3_gram16_left.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_3_gram17_run0 :=
  box27919_3_gram17_run0_eq

def box27919_3_gram17 : Tree 12 := .close 3 0x321021733271
private theorem box27919_3_gram17_checked : box27919_3_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram17_run (by decide +kernel)

private def box27919_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram16_right.bind (run row27919Orientation.signs 9 0x984085414031435080735073547143717031))).map Grid.toRows)
private def box27919_3_gram18_run0 : Option (Grid 12) := box27919_3_gram18_run0Rows.map Grid.ofRows
private theorem box27919_3_gram18_run0_eq : (box27919_3_gram16_right.bind (run row27919Orientation.signs 9 0x984085414031435080735073547143717031)) = box27919_3_gram18_run0 := by decide +kernel

private theorem box27919_3_gram18_run : box27919_3_gram16_right.bind (run row27919Orientation.signs 9 0x984085414031435080735073547143717031) = box27919_3_gram18_run0 :=
  box27919_3_gram18_run0_eq

private def box27919_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram18_run0 0 0 3 7 (65628846600426) false).map Grid.toRows)
private def box27919_3_gram18_left : Option (Grid 12) := box27919_3_gram18_leftRows.map Grid.ofRows
private theorem box27919_3_gram18_left_eq : splitChild? row27919Orientation.signs box27919_3_gram18_run0 0 0 3 7 (65628846600426) false = box27919_3_gram18_left := by decide +kernel

private def box27919_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram18_run0 0 0 3 7 (65628846600426) true).map Grid.toRows)
private def box27919_3_gram18_right : Option (Grid 12) := box27919_3_gram18_rightRows.map Grid.ofRows
private theorem box27919_3_gram18_right_eq : splitChild? row27919Orientation.signs box27919_3_gram18_run0 0 0 3 7 (65628846600426) true = box27919_3_gram18_right := by decide +kernel

private def box27919_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram18_left.bind (run row27919Orientation.signs 8 0x85739152532192535287857353218273))).map Grid.toRows)
private def box27919_3_gram19_run0 : Option (Grid 12) := box27919_3_gram19_run0Rows.map Grid.ofRows
private theorem box27919_3_gram19_run0_eq : (box27919_3_gram18_left.bind (run row27919Orientation.signs 8 0x85739152532192535287857353218273)) = box27919_3_gram19_run0 := by decide +kernel

private theorem box27919_3_gram19_run : box27919_3_gram18_left.bind (run row27919Orientation.signs 8 0x85739152532192535287857353218273) = box27919_3_gram19_run0 :=
  box27919_3_gram19_run0_eq

private def box27919_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram19_run0 0 0 1 7 (-122417715533328) false).map Grid.toRows)
private def box27919_3_gram19_left : Option (Grid 12) := box27919_3_gram19_leftRows.map Grid.ofRows
private theorem box27919_3_gram19_left_eq : splitChild? row27919Orientation.signs box27919_3_gram19_run0 0 0 1 7 (-122417715533328) false = box27919_3_gram19_left := by decide +kernel

private def box27919_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram19_run0 0 0 1 7 (-122417715533328) true).map Grid.toRows)
private def box27919_3_gram19_right : Option (Grid 12) := box27919_3_gram19_rightRows.map Grid.ofRows
private theorem box27919_3_gram19_right_eq : splitChild? row27919Orientation.signs box27919_3_gram19_run0 0 0 1 7 (-122417715533328) true = box27919_3_gram19_right := by decide +kernel

private def box27919_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram19_left.bind (run row27919Orientation.signs 32 0x42a9a2b692a5a29592a494539253a543a5624352b2814251ba215321213032105287a395a295817592a4a394a1948573827394539253a54365b243729152b2814251a54185415321213032105287b1758175a394a174217394539253b7815471437182713271))).map Grid.toRows)
private def box27919_3_gram20_run0 : Option (Grid 12) := box27919_3_gram20_run0Rows.map Grid.ofRows
private theorem box27919_3_gram20_run0_eq : (box27919_3_gram19_left.bind (run row27919Orientation.signs 32 0x42a9a2b692a5a29592a494539253a543a5624352b2814251ba215321213032105287a395a295817592a4a394a1948573827394539253a54365b243729152b2814251a54185415321213032105287b1758175a394a174217394539253b7815471437182713271)) = box27919_3_gram20_run0 := by decide +kernel

private def box27919_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram20_run0.bind (run row27919Orientation.signs 19 0x42a9a2b692a5a29592a494539253a543a5624352b2814251ba215321213032105287a395a295))).map Grid.toRows)
private def box27919_3_gram20_run32 : Option (Grid 12) := box27919_3_gram20_run32Rows.map Grid.ofRows
private theorem box27919_3_gram20_run32_eq : (box27919_3_gram20_run0.bind (run row27919Orientation.signs 19 0x42a9a2b692a5a29592a494539253a543a5624352b2814251ba215321213032105287a395a295)) = box27919_3_gram20_run32 := by decide +kernel

private theorem box27919_3_gram20_run : box27919_3_gram19_left.bind (run row27919Orientation.signs 51 0x42a9a2b692a5a29592a494539253a543a5624352b2814251ba215321213032105287a395a295817592a4a394a1948573827394539253a54365b243729152b2814251a54185415321213032105287b1758175a394a174217394539253b7815471437182713271) = box27919_3_gram20_run32 :=
  run_from_eq row27919Orientation.signs 32 19 0x42a9a2b692a5a29592a494539253a543a5624352b2814251ba215321213032105287a395a295817592a4a394a1948573827394539253a54365b243729152b2814251a54185415321213032105287b1758175a394a174217394539253b7815471437182713271 box27919_3_gram20_run0_eq (box27919_3_gram20_run32_eq)

def box27919_3_gram20 : Tree 12 := .close 51 0x42a9a2b692a5a29592a494539253a543a5624352b2814251ba215321213032105287a395a295817592a4a394a1948573827394539253a54365b243729152b2814251a54185415321213032105287b1758175a394a174217394539253b7815471437182713271
private theorem box27919_3_gram20_checked : box27919_3_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram20_run (by decide +kernel)

private def box27919_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram19_right.bind (run row27919Orientation.signs 32 0xa053a543a062a532a3956084a253a54364a2a53284714251a395a29592a48173a2539253a5435287a3958175857350739453a5434251a541854153414031a394a194807394535471537143717031))).map Grid.toRows)
private def box27919_3_gram21_run0 : Option (Grid 12) := box27919_3_gram21_run0Rows.map Grid.ofRows
private theorem box27919_3_gram21_run0_eq : (box27919_3_gram19_right.bind (run row27919Orientation.signs 32 0xa053a543a062a532a3956084a253a54364a2a53284714251a395a29592a48173a2539253a5435287a3958175857350739453a5434251a541854153414031a394a194807394535471537143717031)) = box27919_3_gram21_run0 := by decide +kernel

private def box27919_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram21_run0.bind (run row27919Orientation.signs 7 0xa053a543a062a532a3956084a253))).map Grid.toRows)
private def box27919_3_gram21_run32 : Option (Grid 12) := box27919_3_gram21_run32Rows.map Grid.ofRows
private theorem box27919_3_gram21_run32_eq : (box27919_3_gram21_run0.bind (run row27919Orientation.signs 7 0xa053a543a062a532a3956084a253)) = box27919_3_gram21_run32 := by decide +kernel

private theorem box27919_3_gram21_run : box27919_3_gram19_right.bind (run row27919Orientation.signs 39 0xa053a543a062a532a3956084a253a54364a2a53284714251a395a29592a48173a2539253a5435287a3958175857350739453a5434251a541854153414031a394a194807394535471537143717031) = box27919_3_gram21_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0xa053a543a062a532a3956084a253a54364a2a53284714251a395a29592a48173a2539253a5435287a3958175857350739453a5434251a541854153414031a394a194807394535471537143717031 box27919_3_gram21_run0_eq (box27919_3_gram21_run32_eq)

def box27919_3_gram21 : Tree 12 := .close 39 0xa053a543a062a532a3956084a253a54364a2a53284714251a395a29592a48173a2539253a5435287a3958175857350739453a5434251a541854153414031a394a194807394535471537143717031
private theorem box27919_3_gram21_checked : box27919_3_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram21_run (by decide +kernel)

def box27919_3_gram19 : Tree 12 := .split 8 0x85739152532192535287857353218273 1 7 (-122417715533328) box27919_3_gram20 box27919_3_gram21
private theorem box27919_3_gram19_checked : box27919_3_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram19_run box27919_3_gram19_left_eq box27919_3_gram19_right_eq box27919_3_gram20_checked box27919_3_gram21_checked

private def box27919_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram18_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a291321092b6a19496539453925365b243729152b28142515321213063203210528760849683987385738273975392536352813240315321987043502130632032105287608497838573827321738073507397537032437132717031))).map Grid.toRows)
private def box27919_3_gram22_run0 : Option (Grid 12) := box27919_3_gram22_run0Rows.map Grid.ofRows
private theorem box27919_3_gram22_run0_eq : (box27919_3_gram18_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a291321092b6a19496539453925365b243729152b28142515321213063203210528760849683987385738273975392536352813240315321987043502130632032105287608497838573827321738073507397537032437132717031)) = box27919_3_gram22_run0 := by decide +kernel

private def box27919_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram22_run0.bind (run row27919Orientation.signs 17 0x91a4a1929132a291321092b6a19496539453925365b243729152b281425153212130))).map Grid.toRows)
private def box27919_3_gram22_run32 : Option (Grid 12) := box27919_3_gram22_run32Rows.map Grid.ofRows
private theorem box27919_3_gram22_run32_eq : (box27919_3_gram22_run0.bind (run row27919Orientation.signs 17 0x91a4a1929132a291321092b6a19496539453925365b243729152b281425153212130)) = box27919_3_gram22_run32 := by decide +kernel

private theorem box27919_3_gram22_run : box27919_3_gram18_right.bind (run row27919Orientation.signs 49 0x91a4a1929132a291321092b6a19496539453925365b243729152b28142515321213063203210528760849683987385738273975392536352813240315321987043502130632032105287608497838573827321738073507397537032437132717031) = box27919_3_gram22_run32 :=
  run_from_eq row27919Orientation.signs 32 17 0x91a4a1929132a291321092b6a19496539453925365b243729152b28142515321213063203210528760849683987385738273975392536352813240315321987043502130632032105287608497838573827321738073507397537032437132717031 box27919_3_gram22_run0_eq (box27919_3_gram22_run32_eq)

def box27919_3_gram22 : Tree 12 := .close 49 0x91a4a1929132a291321092b6a19496539453925365b243729152b28142515321213063203210528760849683987385738273975392536352813240315321987043502130632032105287608497838573827321738073507397537032437132717031
private theorem box27919_3_gram22_checked : box27919_3_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram22_run (by decide +kernel)

def box27919_3_gram18 : Tree 12 := .split 9 0x984085414031435080735073547143717031 3 7 (65628846600426) box27919_3_gram19 box27919_3_gram22
private theorem box27919_3_gram18_checked : box27919_3_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram18_run box27919_3_gram18_left_eq box27919_3_gram18_right_eq box27919_3_gram19_checked box27919_3_gram22_checked

def box27919_3_gram16 : Tree 12 := .split 10 0x8521502121303210827321303210213032103271 1 7 (-133788485105212) box27919_3_gram17 box27919_3_gram18
private theorem box27919_3_gram16_checked : box27919_3_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram16_run box27919_3_gram16_left_eq box27919_3_gram16_right_eq box27919_3_gram17_checked box27919_3_gram18_checked

def box27919_3_gram4 : Tree 12 := .split 1 0xb175 3 7 (49361986119165) box27919_3_gram5 box27919_3_gram16
private theorem box27919_3_gram4_checked : box27919_3_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram4_run box27919_3_gram4_left_eq box27919_3_gram4_right_eq box27919_3_gram5_checked box27919_3_gram16_checked

def box27919_3_gram2 : Tree 12 := .split 0 0x0 1 7 (-156530024248980) box27919_3_gram3 box27919_3_gram4
private theorem box27919_3_gram2_checked : box27919_3_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram2_run box27919_3_gram2_left_eq box27919_3_gram2_right_eq box27919_3_gram3_checked box27919_3_gram4_checked

private def box27919_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram1_right.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_3_gram23_run0 : Option (Grid 12) := box27919_3_gram23_run0Rows.map Grid.ofRows
private theorem box27919_3_gram23_run0_eq : (box27919_3_gram1_right.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_3_gram23_run0 := by decide +kernel

private theorem box27919_3_gram23_run : box27919_3_gram1_right.bind (run row27919Orientation.signs 2 0x31203271) = box27919_3_gram23_run0 :=
  box27919_3_gram23_run0_eq

def box27919_3_gram23 : Tree 12 := .close 2 0x31203271
private theorem box27919_3_gram23_checked : box27919_3_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram23_run (by decide +kernel)

def box27919_3_gram1 : Tree 12 := .split 4 0x92b6b286b7818271 3 7 (81895707081688) box27919_3_gram2 box27919_3_gram23
theorem box27919_3_gram1_checked : box27919_3_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram1_run box27919_3_gram1_left_eq box27919_3_gram1_right_eq box27919_3_gram2_checked box27919_3_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
