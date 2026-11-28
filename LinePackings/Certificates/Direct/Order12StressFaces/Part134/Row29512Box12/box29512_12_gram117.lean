module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

/-! # Gram checks for row 29512 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_12_gram117_run : box29512_12_gram65_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram65_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram65_right

private def box29512_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram65_right 0 0 0 8 (186348308375781) false).map Grid.toRows)
private def box29512_12_gram117_left : Option (Grid 12) := box29512_12_gram117_leftRows.map Grid.ofRows
private theorem box29512_12_gram117_left_eq : splitChild? row29512Orientation.signs box29512_12_gram65_right 0 0 0 8 (186348308375781) false = box29512_12_gram117_left := by decide +kernel

private def box29512_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram65_right 0 0 0 8 (186348308375781) true).map Grid.toRows)
private def box29512_12_gram117_right : Option (Grid 12) := box29512_12_gram117_rightRows.map Grid.ofRows
private theorem box29512_12_gram117_right_eq : splitChild? row29512Orientation.signs box29512_12_gram65_right 0 0 0 8 (186348308375781) true = box29512_12_gram117_right := by decide +kernel

private def box29512_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram117_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_12_gram118_run0 : Option (Grid 12) := box29512_12_gram118_run0Rows.map Grid.ofRows
private theorem box29512_12_gram118_run0_eq : (box29512_12_gram117_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_12_gram118_run0 := by decide +kernel

private theorem box29512_12_gram118_run : box29512_12_gram117_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_12_gram118_run0 :=
  box29512_12_gram118_run0_eq

private def box29512_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram118_run0 0 0 4 8 (-83463907873266) false).map Grid.toRows)
private def box29512_12_gram118_left : Option (Grid 12) := box29512_12_gram118_leftRows.map Grid.ofRows
private theorem box29512_12_gram118_left_eq : splitChild? row29512Orientation.signs box29512_12_gram118_run0 0 0 4 8 (-83463907873266) false = box29512_12_gram118_left := by decide +kernel

private def box29512_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram118_run0 0 0 4 8 (-83463907873266) true).map Grid.toRows)
private def box29512_12_gram118_right : Option (Grid 12) := box29512_12_gram118_rightRows.map Grid.ofRows
private theorem box29512_12_gram118_right_eq : splitChild? row29512Orientation.signs box29512_12_gram118_run0 0 0 4 8 (-83463907873266) true = box29512_12_gram118_right := by decide +kernel

private def box29512_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram118_left.bind (run row29512Orientation.signs 11 0x61a5a184a1876187a685a78471848740874242808140))).map Grid.toRows)
private def box29512_12_gram119_run0 : Option (Grid 12) := box29512_12_gram119_run0Rows.map Grid.ofRows
private theorem box29512_12_gram119_run0_eq : (box29512_12_gram118_left.bind (run row29512Orientation.signs 11 0x61a5a184a1876187a685a78471848740874242808140)) = box29512_12_gram119_run0 := by decide +kernel

private theorem box29512_12_gram119_run : box29512_12_gram118_left.bind (run row29512Orientation.signs 11 0x61a5a184a1876187a685a78471848740874242808140) = box29512_12_gram119_run0 :=
  box29512_12_gram119_run0_eq

private def box29512_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram119_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box29512_12_gram119_left : Option (Grid 12) := box29512_12_gram119_leftRows.map Grid.ofRows
private theorem box29512_12_gram119_left_eq : splitChild? row29512Orientation.signs box29512_12_gram119_run0 0 0 0 8 (175227187599351) false = box29512_12_gram119_left := by decide +kernel

private def box29512_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram119_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box29512_12_gram119_right : Option (Grid 12) := box29512_12_gram119_rightRows.map Grid.ofRows
private theorem box29512_12_gram119_right_eq : splitChild? row29512Orientation.signs box29512_12_gram119_run0 0 0 0 8 (175227187599351) true = box29512_12_gram119_right := by decide +kernel

private def box29512_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram119_left.bind (run row29512Orientation.signs 22 0x41a8817661a5a1657681a651a140618761a5a165a18471846184a08464727681a651a0418721428087408140))).map Grid.toRows)
private def box29512_12_gram120_run0 : Option (Grid 12) := box29512_12_gram120_run0Rows.map Grid.ofRows
private theorem box29512_12_gram120_run0_eq : (box29512_12_gram119_left.bind (run row29512Orientation.signs 22 0x41a8817661a5a1657681a651a140618761a5a165a18471846184a08464727681a651a0418721428087408140)) = box29512_12_gram120_run0 := by decide +kernel

private theorem box29512_12_gram120_run : box29512_12_gram119_left.bind (run row29512Orientation.signs 22 0x41a8817661a5a1657681a651a140618761a5a165a18471846184a08464727681a651a0418721428087408140) = box29512_12_gram120_run0 :=
  box29512_12_gram120_run0_eq

def box29512_12_gram120 : Tree 12 := .close 22 0x41a8817661a5a1657681a651a140618761a5a165a18471846184a08464727681a651a0418721428087408140
private theorem box29512_12_gram120_checked : box29512_12_gram120.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram120_run (by decide +kernel)

private def box29512_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram119_right.bind (run row29512Orientation.signs 12 0xa651648761a5a165a651618761a5a18471847681a6518140))).map Grid.toRows)
private def box29512_12_gram121_run0 : Option (Grid 12) := box29512_12_gram121_run0Rows.map Grid.ofRows
private theorem box29512_12_gram121_run0_eq : (box29512_12_gram119_right.bind (run row29512Orientation.signs 12 0xa651648761a5a165a651618761a5a18471847681a6518140)) = box29512_12_gram121_run0 := by decide +kernel

private theorem box29512_12_gram121_run : box29512_12_gram119_right.bind (run row29512Orientation.signs 12 0xa651648761a5a165a651618761a5a18471847681a6518140) = box29512_12_gram121_run0 :=
  box29512_12_gram121_run0_eq

private def box29512_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram121_run0 0 0 4 8 (-89151482512147) false).map Grid.toRows)
private def box29512_12_gram121_left : Option (Grid 12) := box29512_12_gram121_leftRows.map Grid.ofRows
private theorem box29512_12_gram121_left_eq : splitChild? row29512Orientation.signs box29512_12_gram121_run0 0 0 4 8 (-89151482512147) false = box29512_12_gram121_left := by decide +kernel

private def box29512_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram121_run0 0 0 4 8 (-89151482512147) true).map Grid.toRows)
private def box29512_12_gram121_right : Option (Grid 12) := box29512_12_gram121_rightRows.map Grid.ofRows
private theorem box29512_12_gram121_right_eq : splitChild? row29512Orientation.signs box29512_12_gram121_run0 0 0 4 8 (-89151482512147) true = box29512_12_gram121_right := by decide +kernel

private def box29512_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram121_left.bind (run row29512Orientation.signs 32 0x876464728671876176b996b797b661a57684718496816481a651872196b797b661a5a1657684978196816481a651214096b7618761a5a1657684a184718461849183647297816481428083408140))).map Grid.toRows)
private def box29512_12_gram122_run0 : Option (Grid 12) := box29512_12_gram122_run0Rows.map Grid.ofRows
private theorem box29512_12_gram122_run0_eq : (box29512_12_gram121_left.bind (run row29512Orientation.signs 32 0x876464728671876176b996b797b661a57684718496816481a651872196b797b661a5a1657684978196816481a651214096b7618761a5a1657684a184718461849183647297816481428083408140)) = box29512_12_gram122_run0 := by decide +kernel

private def box29512_12_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram122_run0.bind (run row29512Orientation.signs 7 0x876464728671876176b996b797b6))).map Grid.toRows)
private def box29512_12_gram122_run32 : Option (Grid 12) := box29512_12_gram122_run32Rows.map Grid.ofRows
private theorem box29512_12_gram122_run32_eq : (box29512_12_gram122_run0.bind (run row29512Orientation.signs 7 0x876464728671876176b996b797b6)) = box29512_12_gram122_run32 := by decide +kernel

private theorem box29512_12_gram122_run : box29512_12_gram121_left.bind (run row29512Orientation.signs 39 0x876464728671876176b996b797b661a57684718496816481a651872196b797b661a5a1657684978196816481a651214096b7618761a5a1657684a184718461849183647297816481428083408140) = box29512_12_gram122_run32 :=
  run_from_eq row29512Orientation.signs 32 7 0x876464728671876176b996b797b661a57684718496816481a651872196b797b661a5a1657684978196816481a651214096b7618761a5a1657684a184718461849183647297816481428083408140 box29512_12_gram122_run0_eq (box29512_12_gram122_run32_eq)

def box29512_12_gram122 : Tree 12 := .close 39 0x876464728671876176b996b797b661a57684718496816481a651872196b797b661a5a1657684978196816481a651214096b7618761a5a1657684a184718461849183647297816481428083408140
private theorem box29512_12_gram122_checked : box29512_12_gram122.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram122_run (by decide +kernel)

private def box29512_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram121_right.bind (run row29512Orientation.signs 21 0x876176b996b797b661a57684978196816481a65196b76487618761a5a184718491839781874083408140))).map Grid.toRows)
private def box29512_12_gram123_run0 : Option (Grid 12) := box29512_12_gram123_run0Rows.map Grid.ofRows
private theorem box29512_12_gram123_run0_eq : (box29512_12_gram121_right.bind (run row29512Orientation.signs 21 0x876176b996b797b661a57684978196816481a65196b76487618761a5a184718491839781874083408140)) = box29512_12_gram123_run0 := by decide +kernel

private theorem box29512_12_gram123_run : box29512_12_gram121_right.bind (run row29512Orientation.signs 21 0x876176b996b797b661a57684978196816481a65196b76487618761a5a184718491839781874083408140) = box29512_12_gram123_run0 :=
  box29512_12_gram123_run0_eq

def box29512_12_gram123 : Tree 12 := .close 21 0x876176b996b797b661a57684978196816481a65196b76487618761a5a184718491839781874083408140
private theorem box29512_12_gram123_checked : box29512_12_gram123.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram123_run (by decide +kernel)

def box29512_12_gram121 : Tree 12 := .split 12 0xa651648761a5a165a651618761a5a18471847681a6518140 4 8 (-89151482512147) box29512_12_gram122 box29512_12_gram123
private theorem box29512_12_gram121_checked : box29512_12_gram121.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram119_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram121_run box29512_12_gram121_left_eq box29512_12_gram121_right_eq box29512_12_gram122_checked box29512_12_gram123_checked

def box29512_12_gram119 : Tree 12 := .split 11 0x61a5a184a1876187a685a78471848740874242808140 0 8 (175227187599351) box29512_12_gram120 box29512_12_gram121
private theorem box29512_12_gram119_checked : box29512_12_gram119.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram118_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram119_run box29512_12_gram119_left_eq box29512_12_gram119_right_eq box29512_12_gram120_checked box29512_12_gram121_checked

private def box29512_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram118_right.bind (run row29512Orientation.signs 32 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487618761a5a1657684a184a65364816381a6516380a740a340a13064876187a7847184a08460847682a0826472768187406320a284648287314280328083408140))).map Grid.toRows)
private def box29512_12_gram124_run0 : Option (Grid 12) := box29512_12_gram124_run0Rows.map Grid.ofRows
private theorem box29512_12_gram124_run0_eq : (box29512_12_gram118_right.bind (run row29512Orientation.signs 32 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487618761a5a1657684a184a65364816381a6516380a740a340a13064876187a7847184a08460847682a0826472768187406320a284648287314280328083408140)) = box29512_12_gram124_run0 := by decide +kernel

private def box29512_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram124_run0.bind (run row29512Orientation.signs 32 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487))).map Grid.toRows)
private def box29512_12_gram124_run32 : Option (Grid 12) := box29512_12_gram124_run32Rows.map Grid.ofRows
private theorem box29512_12_gram124_run32_eq : (box29512_12_gram124_run0.bind (run row29512Orientation.signs 32 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487)) = box29512_12_gram124_run32 := by decide +kernel

private def box29512_12_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram124_run32.bind (run row29512Orientation.signs 32 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4))).map Grid.toRows)
private def box29512_12_gram124_run64 : Option (Grid 12) := box29512_12_gram124_run64Rows.map Grid.ofRows
private theorem box29512_12_gram124_run64_eq : (box29512_12_gram124_run32.bind (run row29512Orientation.signs 32 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4)) = box29512_12_gram124_run64 := by decide +kernel

private def box29512_12_gram124_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram124_run64.bind (run row29512Orientation.signs 8 0x876276818671876176b996b797b661a5))).map Grid.toRows)
private def box29512_12_gram124_run96 : Option (Grid 12) := box29512_12_gram124_run96Rows.map Grid.ofRows
private theorem box29512_12_gram124_run96_eq : (box29512_12_gram124_run64.bind (run row29512Orientation.signs 8 0x876276818671876176b996b797b661a5)) = box29512_12_gram124_run96 := by decide +kernel

private theorem box29512_12_gram124_run : box29512_12_gram118_right.bind (run row29512Orientation.signs 104 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487618761a5a1657684a184a65364816381a6516380a740a340a13064876187a7847184a08460847682a0826472768187406320a284648287314280328083408140) = box29512_12_gram124_run96 :=
  run_from_eq row29512Orientation.signs 32 72 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487618761a5a1657684a184a65364816381a6516380a740a340a13064876187a7847184a08460847682a0826472768187406320a284648287314280328083408140 box29512_12_gram124_run0_eq (run_from_eq row29512Orientation.signs 32 40 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487 box29512_12_gram124_run32_eq (run_from_eq row29512Orientation.signs 32 8 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4 box29512_12_gram124_run64_eq (box29512_12_gram124_run96_eq)))

def box29512_12_gram124 : Tree 12 := .close 104 0x876276818671876176b996b797b661a57684718487b1b891978196816481a651a14096b76487618797b6b1a6ba7661a5b165a16581a4978196817681a651a041a14096b76187b5a6ba7661a5a16581a4768497816481a651a041ba70a14064876187b0a661a5a16581a476846084b0726481a651a041ba70a14064876187b27661a5a16581a476846481a651a0416487618761a5a1657684a184a65364816381a6516380a740a340a13064876187a7847184a08460847682a0826472768187406320a284648287314280328083408140
private theorem box29512_12_gram124_checked : box29512_12_gram124.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram124_run (by decide +kernel)

def box29512_12_gram118 : Tree 12 := .split 1 0x8130 4 8 (-83463907873266) box29512_12_gram119 box29512_12_gram124
private theorem box29512_12_gram118_checked : box29512_12_gram118.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram118_run box29512_12_gram118_left_eq box29512_12_gram118_right_eq box29512_12_gram119_checked box29512_12_gram124_checked

private def box29512_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram117_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_12_gram125_run0 : Option (Grid 12) := box29512_12_gram125_run0Rows.map Grid.ofRows
private theorem box29512_12_gram125_run0_eq : (box29512_12_gram117_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_12_gram125_run0 := by decide +kernel

private theorem box29512_12_gram125_run : box29512_12_gram117_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_12_gram125_run0 :=
  box29512_12_gram125_run0_eq

private def box29512_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram125_run0 0 0 4 8 (-83463907873266) false).map Grid.toRows)
private def box29512_12_gram125_left : Option (Grid 12) := box29512_12_gram125_leftRows.map Grid.ofRows
private theorem box29512_12_gram125_left_eq : splitChild? row29512Orientation.signs box29512_12_gram125_run0 0 0 4 8 (-83463907873266) false = box29512_12_gram125_left := by decide +kernel

private def box29512_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram125_run0 0 0 4 8 (-83463907873266) true).map Grid.toRows)
private def box29512_12_gram125_right : Option (Grid 12) := box29512_12_gram125_rightRows.map Grid.ofRows
private theorem box29512_12_gram125_right_eq : splitChild? row29512Orientation.signs box29512_12_gram125_run0 0 0 4 8 (-83463907873266) true = box29512_12_gram125_right := by decide +kernel

private theorem box29512_12_gram126_run : box29512_12_gram125_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram125_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram125_left

private def box29512_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram125_left 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram126_left : Option (Grid 12) := box29512_12_gram126_leftRows.map Grid.ofRows
private theorem box29512_12_gram126_left_eq : splitChild? row29512Orientation.signs box29512_12_gram125_left 0 0 0 8 (197469429152210) false = box29512_12_gram126_left := by decide +kernel

private def box29512_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram125_left 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram126_right : Option (Grid 12) := box29512_12_gram126_rightRows.map Grid.ofRows
private theorem box29512_12_gram126_right_eq : splitChild? row29512Orientation.signs box29512_12_gram125_left 0 0 0 8 (197469429152210) true = box29512_12_gram126_right := by decide +kernel

private def box29512_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram126_left.bind (run row29512Orientation.signs 14 0x6472768161a5a685a184a174a7848742853242803280834081408130))).map Grid.toRows)
private def box29512_12_gram127_run0 : Option (Grid 12) := box29512_12_gram127_run0Rows.map Grid.ofRows
private theorem box29512_12_gram127_run0_eq : (box29512_12_gram126_left.bind (run row29512Orientation.signs 14 0x6472768161a5a685a184a174a7848742853242803280834081408130)) = box29512_12_gram127_run0 := by decide +kernel

private theorem box29512_12_gram127_run : box29512_12_gram126_left.bind (run row29512Orientation.signs 14 0x6472768161a5a685a184a174a7848742853242803280834081408130) = box29512_12_gram127_run0 :=
  box29512_12_gram127_run0_eq

private def box29512_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram127_run0 0 0 4 8 (-89151482512147) false).map Grid.toRows)
private def box29512_12_gram127_left : Option (Grid 12) := box29512_12_gram127_leftRows.map Grid.ofRows
private theorem box29512_12_gram127_left_eq : splitChild? row29512Orientation.signs box29512_12_gram127_run0 0 0 4 8 (-89151482512147) false = box29512_12_gram127_left := by decide +kernel

private def box29512_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram127_run0 0 0 4 8 (-89151482512147) true).map Grid.toRows)
private def box29512_12_gram127_right : Option (Grid 12) := box29512_12_gram127_rightRows.map Grid.ofRows
private theorem box29512_12_gram127_right_eq : splitChild? row29512Orientation.signs box29512_12_gram127_run0 0 0 4 8 (-89151482512147) true = box29512_12_gram127_right := by decide +kernel

private def box29512_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram127_left.bind (run row29512Orientation.signs 5 0x61a5a684a18464818140))).map Grid.toRows)
private def box29512_12_gram128_run0 : Option (Grid 12) := box29512_12_gram128_run0Rows.map Grid.ofRows
private theorem box29512_12_gram128_run0_eq : (box29512_12_gram127_left.bind (run row29512Orientation.signs 5 0x61a5a684a18464818140)) = box29512_12_gram128_run0 := by decide +kernel

private theorem box29512_12_gram128_run : box29512_12_gram127_left.bind (run row29512Orientation.signs 5 0x61a5a684a18464818140) = box29512_12_gram128_run0 :=
  box29512_12_gram128_run0_eq

private def box29512_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram128_run0 0 0 0 8 (191908868763995) false).map Grid.toRows)
private def box29512_12_gram128_left : Option (Grid 12) := box29512_12_gram128_leftRows.map Grid.ofRows
private theorem box29512_12_gram128_left_eq : splitChild? row29512Orientation.signs box29512_12_gram128_run0 0 0 0 8 (191908868763995) false = box29512_12_gram128_left := by decide +kernel

private def box29512_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram128_run0 0 0 0 8 (191908868763995) true).map Grid.toRows)
private def box29512_12_gram128_right : Option (Grid 12) := box29512_12_gram128_rightRows.map Grid.ofRows
private theorem box29512_12_gram128_right_eq : splitChild? row29512Orientation.signs box29512_12_gram128_run0 0 0 0 8 (191908868763995) true = box29512_12_gram128_right := by decide +kernel

private def box29512_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram128_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_12_gram129_run0 : Option (Grid 12) := box29512_12_gram129_run0Rows.map Grid.ofRows
private theorem box29512_12_gram129_run0_eq : (box29512_12_gram128_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_12_gram129_run0 := by decide +kernel

private theorem box29512_12_gram129_run : box29512_12_gram128_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_12_gram129_run0 :=
  box29512_12_gram129_run0_eq

def box29512_12_gram129 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_12_gram129_checked : box29512_12_gram129.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram129_run (by decide +kernel)

private def box29512_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram128_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_12_gram130_run0 : Option (Grid 12) := box29512_12_gram130_run0Rows.map Grid.ofRows
private theorem box29512_12_gram130_run0_eq : (box29512_12_gram128_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_12_gram130_run0 := by decide +kernel

private theorem box29512_12_gram130_run : box29512_12_gram128_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_12_gram130_run0 :=
  box29512_12_gram130_run0_eq

def box29512_12_gram130 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_12_gram130_checked : box29512_12_gram130.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram130_run (by decide +kernel)

def box29512_12_gram128 : Tree 12 := .split 5 0x61a5a684a18464818140 0 8 (191908868763995) box29512_12_gram129 box29512_12_gram130
private theorem box29512_12_gram128_checked : box29512_12_gram128.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram128_run box29512_12_gram128_left_eq box29512_12_gram128_right_eq box29512_12_gram129_checked box29512_12_gram130_checked

private def box29512_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram127_right.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b661a57684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491836472978164814280874083408140))).map Grid.toRows)
private def box29512_12_gram131_run0 : Option (Grid 12) := box29512_12_gram131_run0Rows.map Grid.ofRows
private theorem box29512_12_gram131_run0_eq : (box29512_12_gram127_right.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b661a57684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491836472978164814280874083408140)) = box29512_12_gram131_run0 := by decide +kernel

private def box29512_12_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram131_run0.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b6))).map Grid.toRows)
private def box29512_12_gram131_run32 : Option (Grid 12) := box29512_12_gram131_run32Rows.map Grid.ofRows
private theorem box29512_12_gram131_run32_eq : (box29512_12_gram131_run0.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b6)) = box29512_12_gram131_run32 := by decide +kernel

private def box29512_12_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram131_run32.bind (run row29512Orientation.signs 16 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487))).map Grid.toRows)
private def box29512_12_gram131_run64 : Option (Grid 12) := box29512_12_gram131_run64Rows.map Grid.ofRows
private theorem box29512_12_gram131_run64_eq : (box29512_12_gram131_run32.bind (run row29512Orientation.signs 16 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487)) = box29512_12_gram131_run64 := by decide +kernel

private theorem box29512_12_gram131_run : box29512_12_gram127_right.bind (run row29512Orientation.signs 80 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b661a57684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491836472978164814280874083408140) = box29512_12_gram131_run64 :=
  run_from_eq row29512Orientation.signs 32 48 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b661a57684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491836472978164814280874083408140 box29512_12_gram131_run0_eq (run_from_eq row29512Orientation.signs 32 16 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b6 box29512_12_gram131_run32_eq (box29512_12_gram131_run64_eq))

def box29512_12_gram131 : Tree 12 := .close 80 0x976176b996b7618797b661a5768471848791978196816481a65176b996b7648797b661a57684718461848791978196816481a65196b7648797b661a5768471846184879196816481a65196b7648797b661a5768496816481a65196b7648797b661a57684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491836472978164814280874083408140
private theorem box29512_12_gram131_checked : box29512_12_gram131.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram131_run (by decide +kernel)

def box29512_12_gram127 : Tree 12 := .split 14 0x6472768161a5a685a184a174a7848742853242803280834081408130 4 8 (-89151482512147) box29512_12_gram128 box29512_12_gram131
private theorem box29512_12_gram127_checked : box29512_12_gram127.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram126_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram127_run box29512_12_gram127_left_eq box29512_12_gram127_right_eq box29512_12_gram128_checked box29512_12_gram131_checked

private def box29512_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram126_right.bind (run row29512Orientation.signs 12 0x6187a13287402130a2846482874242803280834081408130))).map Grid.toRows)
private def box29512_12_gram132_run0 : Option (Grid 12) := box29512_12_gram132_run0Rows.map Grid.ofRows
private theorem box29512_12_gram132_run0_eq : (box29512_12_gram126_right.bind (run row29512Orientation.signs 12 0x6187a13287402130a2846482874242803280834081408130)) = box29512_12_gram132_run0 := by decide +kernel

private theorem box29512_12_gram132_run : box29512_12_gram126_right.bind (run row29512Orientation.signs 12 0x6187a13287402130a2846482874242803280834081408130) = box29512_12_gram132_run0 :=
  box29512_12_gram132_run0_eq

private def box29512_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram132_run0 0 0 4 8 (-89151482512147) false).map Grid.toRows)
private def box29512_12_gram132_left : Option (Grid 12) := box29512_12_gram132_leftRows.map Grid.ofRows
private theorem box29512_12_gram132_left_eq : splitChild? row29512Orientation.signs box29512_12_gram132_run0 0 0 4 8 (-89151482512147) false = box29512_12_gram132_left := by decide +kernel

private def box29512_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram132_run0 0 0 4 8 (-89151482512147) true).map Grid.toRows)
private def box29512_12_gram132_right : Option (Grid 12) := box29512_12_gram132_rightRows.map Grid.ofRows
private theorem box29512_12_gram132_right_eq : splitChild? row29512Orientation.signs box29512_12_gram132_run0 0 0 4 8 (-89151482512147) true = box29512_12_gram132_right := by decide +kernel

private def box29512_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram132_left.bind (run row29512Orientation.signs 9 0x648761a576846481a65161a5a651a1848140))).map Grid.toRows)
private def box29512_12_gram133_run0 : Option (Grid 12) := box29512_12_gram133_run0Rows.map Grid.ofRows
private theorem box29512_12_gram133_run0_eq : (box29512_12_gram132_left.bind (run row29512Orientation.signs 9 0x648761a576846481a65161a5a651a1848140)) = box29512_12_gram133_run0 := by decide +kernel

private theorem box29512_12_gram133_run : box29512_12_gram132_left.bind (run row29512Orientation.signs 9 0x648761a576846481a65161a5a651a1848140) = box29512_12_gram133_run0 :=
  box29512_12_gram133_run0_eq

private def box29512_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram133_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box29512_12_gram133_left : Option (Grid 12) := box29512_12_gram133_leftRows.map Grid.ofRows
private theorem box29512_12_gram133_left_eq : splitChild? row29512Orientation.signs box29512_12_gram133_run0 0 0 0 8 (203029989540425) false = box29512_12_gram133_left := by decide +kernel

private def box29512_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram133_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box29512_12_gram133_right : Option (Grid 12) := box29512_12_gram133_rightRows.map Grid.ofRows
private theorem box29512_12_gram133_right_eq : splitChild? row29512Orientation.signs box29512_12_gram133_run0 0 0 0 8 (203029989540425) true = box29512_12_gram133_right := by decide +kernel

private def box29512_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram133_left.bind (run row29512Orientation.signs 21 0x867176b996b797b69781968161a5a6847684a18471846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_12_gram134_run0 : Option (Grid 12) := box29512_12_gram134_run0Rows.map Grid.ofRows
private theorem box29512_12_gram134_run0_eq : (box29512_12_gram133_left.bind (run row29512Orientation.signs 21 0x867176b996b797b69781968161a5a6847684a18471846184918364728742864264814280874083408140)) = box29512_12_gram134_run0 := by decide +kernel

private theorem box29512_12_gram134_run : box29512_12_gram133_left.bind (run row29512Orientation.signs 21 0x867176b996b797b69781968161a5a6847684a18471846184918364728742864264814280874083408140) = box29512_12_gram134_run0 :=
  box29512_12_gram134_run0_eq

def box29512_12_gram134 : Tree 12 := .close 21 0x867176b996b797b69781968161a5a6847684a18471846184918364728742864264814280874083408140
private theorem box29512_12_gram134_checked : box29512_12_gram134.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram134_run (by decide +kernel)

private def box29512_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram133_right.bind (run row29512Orientation.signs 29 0xa165a68461846472648176b996b797b661a59681a65196b797b67684864297819681648171846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_12_gram135_run0 : Option (Grid 12) := box29512_12_gram135_run0Rows.map Grid.ofRows
private theorem box29512_12_gram135_run0_eq : (box29512_12_gram133_right.bind (run row29512Orientation.signs 29 0xa165a68461846472648176b996b797b661a59681a65196b797b67684864297819681648171846184918364728742864264814280874083408140)) = box29512_12_gram135_run0 := by decide +kernel

private theorem box29512_12_gram135_run : box29512_12_gram133_right.bind (run row29512Orientation.signs 29 0xa165a68461846472648176b996b797b661a59681a65196b797b67684864297819681648171846184918364728742864264814280874083408140) = box29512_12_gram135_run0 :=
  box29512_12_gram135_run0_eq

def box29512_12_gram135 : Tree 12 := .close 29 0xa165a68461846472648176b996b797b661a59681a65196b797b67684864297819681648171846184918364728742864264814280874083408140
private theorem box29512_12_gram135_checked : box29512_12_gram135.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram135_run (by decide +kernel)

def box29512_12_gram133 : Tree 12 := .split 9 0x648761a576846481a65161a5a651a1848140 0 8 (203029989540425) box29512_12_gram134 box29512_12_gram135
private theorem box29512_12_gram133_checked : box29512_12_gram133.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram133_run box29512_12_gram133_left_eq box29512_12_gram133_right_eq box29512_12_gram134_checked box29512_12_gram135_checked

private def box29512_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram132_right.bind (run row29512Orientation.signs 7 0x61a5a6847684648161a5a1848140))).map Grid.toRows)
private def box29512_12_gram136_run0 : Option (Grid 12) := box29512_12_gram136_run0Rows.map Grid.ofRows
private theorem box29512_12_gram136_run0_eq : (box29512_12_gram132_right.bind (run row29512Orientation.signs 7 0x61a5a6847684648161a5a1848140)) = box29512_12_gram136_run0 := by decide +kernel

private theorem box29512_12_gram136_run : box29512_12_gram132_right.bind (run row29512Orientation.signs 7 0x61a5a6847684648161a5a1848140) = box29512_12_gram136_run0 :=
  box29512_12_gram136_run0_eq

private def box29512_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram136_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box29512_12_gram136_left : Option (Grid 12) := box29512_12_gram136_leftRows.map Grid.ofRows
private theorem box29512_12_gram136_left_eq : splitChild? row29512Orientation.signs box29512_12_gram136_run0 0 0 0 8 (203029989540425) false = box29512_12_gram136_left := by decide +kernel

private def box29512_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram136_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box29512_12_gram136_right : Option (Grid 12) := box29512_12_gram136_rightRows.map Grid.ofRows
private theorem box29512_12_gram136_right_eq : splitChild? row29512Orientation.signs box29512_12_gram136_run0 0 0 0 8 (203029989540425) true = box29512_12_gram136_right := by decide +kernel

private def box29512_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram136_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681618491836472874286426481428083408140))).map Grid.toRows)
private def box29512_12_gram137_run0 : Option (Grid 12) := box29512_12_gram137_run0Rows.map Grid.ofRows
private theorem box29512_12_gram137_run0_eq : (box29512_12_gram136_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681618491836472874286426481428083408140)) = box29512_12_gram137_run0 := by decide +kernel

private theorem box29512_12_gram137_run : box29512_12_gram136_left.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681618491836472874286426481428083408140) = box29512_12_gram137_run0 :=
  box29512_12_gram137_run0_eq

def box29512_12_gram137 : Tree 12 := .close 15 0x76b996b797b6768497819681618491836472874286426481428083408140
private theorem box29512_12_gram137_checked : box29512_12_gram137.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram137_run (by decide +kernel)

private def box29512_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram136_right.bind (run row29512Orientation.signs 21 0xa165a6846184647276b996b797b676849781968171846184918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_12_gram138_run0 : Option (Grid 12) := box29512_12_gram138_run0Rows.map Grid.ofRows
private theorem box29512_12_gram138_run0_eq : (box29512_12_gram136_right.bind (run row29512Orientation.signs 21 0xa165a6846184647276b996b797b676849781968171846184918364728742864264814280874083408140)) = box29512_12_gram138_run0 := by decide +kernel

private theorem box29512_12_gram138_run : box29512_12_gram136_right.bind (run row29512Orientation.signs 21 0xa165a6846184647276b996b797b676849781968171846184918364728742864264814280874083408140) = box29512_12_gram138_run0 :=
  box29512_12_gram138_run0_eq

def box29512_12_gram138 : Tree 12 := .close 21 0xa165a6846184647276b996b797b676849781968171846184918364728742864264814280874083408140
private theorem box29512_12_gram138_checked : box29512_12_gram138.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram138_run (by decide +kernel)

def box29512_12_gram136 : Tree 12 := .split 7 0x61a5a6847684648161a5a1848140 0 8 (203029989540425) box29512_12_gram137 box29512_12_gram138
private theorem box29512_12_gram136_checked : box29512_12_gram136.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram132_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram136_run box29512_12_gram136_left_eq box29512_12_gram136_right_eq box29512_12_gram137_checked box29512_12_gram138_checked

def box29512_12_gram132 : Tree 12 := .split 12 0x6187a13287402130a2846482874242803280834081408130 4 8 (-89151482512147) box29512_12_gram133 box29512_12_gram136
private theorem box29512_12_gram132_checked : box29512_12_gram132.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram126_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram132_run box29512_12_gram132_left_eq box29512_12_gram132_right_eq box29512_12_gram133_checked box29512_12_gram136_checked

def box29512_12_gram126 : Tree 12 := .split 0 0x0 0 8 (197469429152210) box29512_12_gram127 box29512_12_gram132
private theorem box29512_12_gram126_checked : box29512_12_gram126.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram126_run box29512_12_gram126_left_eq box29512_12_gram126_right_eq box29512_12_gram127_checked box29512_12_gram132_checked

private theorem box29512_12_gram139_run : box29512_12_gram125_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram125_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram125_right

private def box29512_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram125_right 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram139_left : Option (Grid 12) := box29512_12_gram139_leftRows.map Grid.ofRows
private theorem box29512_12_gram139_left_eq : splitChild? row29512Orientation.signs box29512_12_gram125_right 0 0 0 8 (197469429152210) false = box29512_12_gram139_left := by decide +kernel

private def box29512_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram125_right 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram139_right : Option (Grid 12) := box29512_12_gram139_rightRows.map Grid.ofRows
private theorem box29512_12_gram139_right_eq : splitChild? row29512Orientation.signs box29512_12_gram125_right 0 0 0 8 (197469429152210) true = box29512_12_gram139_right := by decide +kernel

private def box29512_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram139_left.bind (run row29512Orientation.signs 31 0x96b797b696b797b696b7768496816481648761a576846481a65161a5618464816487a18471846184a1746472978176818740a685a7848742428081408130))).map Grid.toRows)
private def box29512_12_gram140_run0 : Option (Grid 12) := box29512_12_gram140_run0Rows.map Grid.ofRows
private theorem box29512_12_gram140_run0_eq : (box29512_12_gram139_left.bind (run row29512Orientation.signs 31 0x96b797b696b797b696b7768496816481648761a576846481a65161a5618464816487a18471846184a1746472978176818740a685a7848742428081408130)) = box29512_12_gram140_run0 := by decide +kernel

private theorem box29512_12_gram140_run : box29512_12_gram139_left.bind (run row29512Orientation.signs 31 0x96b797b696b797b696b7768496816481648761a576846481a65161a5618464816487a18471846184a1746472978176818740a685a7848742428081408130) = box29512_12_gram140_run0 :=
  box29512_12_gram140_run0_eq

private def box29512_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram140_run0 0 0 4 8 (-77776333234385) false).map Grid.toRows)
private def box29512_12_gram140_left : Option (Grid 12) := box29512_12_gram140_leftRows.map Grid.ofRows
private theorem box29512_12_gram140_left_eq : splitChild? row29512Orientation.signs box29512_12_gram140_run0 0 0 4 8 (-77776333234385) false = box29512_12_gram140_left := by decide +kernel

private def box29512_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram140_run0 0 0 4 8 (-77776333234385) true).map Grid.toRows)
private def box29512_12_gram140_right : Option (Grid 12) := box29512_12_gram140_rightRows.map Grid.ofRows
private theorem box29512_12_gram140_right_eq : splitChild? row29512Orientation.signs box29512_12_gram140_run0 0 0 4 8 (-77776333234385) true = box29512_12_gram140_right := by decide +kernel

private def box29512_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram140_left.bind (run row29512Orientation.signs 25 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a18471846184918397819681648183408140))).map Grid.toRows)
private def box29512_12_gram141_run0 : Option (Grid 12) := box29512_12_gram141_run0Rows.map Grid.ofRows
private theorem box29512_12_gram141_run0_eq : (box29512_12_gram140_left.bind (run row29512Orientation.signs 25 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a18471846184918397819681648183408140)) = box29512_12_gram141_run0 := by decide +kernel

private theorem box29512_12_gram141_run : box29512_12_gram140_left.bind (run row29512Orientation.signs 25 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a18471846184918397819681648183408140) = box29512_12_gram141_run0 :=
  box29512_12_gram141_run0_eq

def box29512_12_gram141 : Tree 12 := .close 25 0x867176b996b797b661a57684978196816481a65196b7648797b661a5a6847684a18471846184918397819681648183408140
private theorem box29512_12_gram141_checked : box29512_12_gram141.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram140_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram141_run (by decide +kernel)

private def box29512_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram140_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681648196b76487718491839781874083408140))).map Grid.toRows)
private def box29512_12_gram142_run0 : Option (Grid 12) := box29512_12_gram142_run0Rows.map Grid.ofRows
private theorem box29512_12_gram142_run0_eq : (box29512_12_gram140_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681648196b76487718491839781874083408140)) = box29512_12_gram142_run0 := by decide +kernel

private theorem box29512_12_gram142_run : box29512_12_gram140_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681648196b76487718491839781874083408140) = box29512_12_gram142_run0 :=
  box29512_12_gram142_run0_eq

def box29512_12_gram142 : Tree 12 := .close 15 0x76b996b797b6768497819681648196b76487718491839781874083408140
private theorem box29512_12_gram142_checked : box29512_12_gram142.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram140_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram142_run (by decide +kernel)

def box29512_12_gram140 : Tree 12 := .split 31 0x96b797b696b797b696b7768496816481648761a576846481a65161a5618464816487a18471846184a1746472978176818740a685a7848742428081408130 4 8 (-77776333234385) box29512_12_gram141 box29512_12_gram142
private theorem box29512_12_gram140_checked : box29512_12_gram140.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram139_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram140_run box29512_12_gram140_left_eq box29512_12_gram140_right_eq box29512_12_gram141_checked box29512_12_gram142_checked

private def box29512_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram139_right.bind (run row29512Orientation.signs 13 0x64877681648161a5a685a184a187a78487408742428081408130))).map Grid.toRows)
private def box29512_12_gram143_run0 : Option (Grid 12) := box29512_12_gram143_run0Rows.map Grid.ofRows
private theorem box29512_12_gram143_run0_eq : (box29512_12_gram139_right.bind (run row29512Orientation.signs 13 0x64877681648161a5a685a184a187a78487408742428081408130)) = box29512_12_gram143_run0 := by decide +kernel

private theorem box29512_12_gram143_run : box29512_12_gram139_right.bind (run row29512Orientation.signs 13 0x64877681648161a5a685a184a187a78487408742428081408130) = box29512_12_gram143_run0 :=
  box29512_12_gram143_run0_eq

private def box29512_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram143_run0 0 0 4 8 (-77776333234385) false).map Grid.toRows)
private def box29512_12_gram143_left : Option (Grid 12) := box29512_12_gram143_leftRows.map Grid.ofRows
private theorem box29512_12_gram143_left_eq : splitChild? row29512Orientation.signs box29512_12_gram143_run0 0 0 4 8 (-77776333234385) false = box29512_12_gram143_left := by decide +kernel

private def box29512_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram143_run0 0 0 4 8 (-77776333234385) true).map Grid.toRows)
private def box29512_12_gram143_right : Option (Grid 12) := box29512_12_gram143_rightRows.map Grid.ofRows
private theorem box29512_12_gram143_right_eq : splitChild? row29512Orientation.signs box29512_12_gram143_run0 0 0 4 8 (-77776333234385) true = box29512_12_gram143_right := by decide +kernel

private def box29512_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram143_left.bind (run row29512Orientation.signs 7 0xa65161a56184a184918383408140))).map Grid.toRows)
private def box29512_12_gram144_run0 : Option (Grid 12) := box29512_12_gram144_run0Rows.map Grid.ofRows
private theorem box29512_12_gram144_run0_eq : (box29512_12_gram143_left.bind (run row29512Orientation.signs 7 0xa65161a56184a184918383408140)) = box29512_12_gram144_run0 := by decide +kernel

private theorem box29512_12_gram144_run : box29512_12_gram143_left.bind (run row29512Orientation.signs 7 0xa65161a56184a184918383408140) = box29512_12_gram144_run0 :=
  box29512_12_gram144_run0_eq

private def box29512_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram144_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box29512_12_gram144_left : Option (Grid 12) := box29512_12_gram144_leftRows.map Grid.ofRows
private theorem box29512_12_gram144_left_eq : splitChild? row29512Orientation.signs box29512_12_gram144_run0 0 0 0 8 (203029989540425) false = box29512_12_gram144_left := by decide +kernel

private def box29512_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram144_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box29512_12_gram144_right : Option (Grid 12) := box29512_12_gram144_rightRows.map Grid.ofRows
private theorem box29512_12_gram144_right_eq : splitChild? row29512Orientation.signs box29512_12_gram144_run0 0 0 0 8 (203029989540425) true = box29512_12_gram144_right := by decide +kernel

private def box29512_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram144_left.bind (run row29512Orientation.signs 28 0x64b996b7b49797b676849781968194816481943096b797b661a57684a1847184618491839083647287429781968164814280874083408140))).map Grid.toRows)
private def box29512_12_gram145_run0 : Option (Grid 12) := box29512_12_gram145_run0Rows.map Grid.ofRows
private theorem box29512_12_gram145_run0_eq : (box29512_12_gram144_left.bind (run row29512Orientation.signs 28 0x64b996b7b49797b676849781968194816481943096b797b661a57684a1847184618491839083647287429781968164814280874083408140)) = box29512_12_gram145_run0 := by decide +kernel

private theorem box29512_12_gram145_run : box29512_12_gram144_left.bind (run row29512Orientation.signs 28 0x64b996b7b49797b676849781968194816481943096b797b661a57684a1847184618491839083647287429781968164814280874083408140) = box29512_12_gram145_run0 :=
  box29512_12_gram145_run0_eq

def box29512_12_gram145 : Tree 12 := .close 28 0x64b996b7b49797b676849781968194816481943096b797b661a57684a1847184618491839083647287429781968164814280874083408140
private theorem box29512_12_gram145_checked : box29512_12_gram145.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram144_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram145_run (by decide +kernel)

private def box29512_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram144_right.bind (run row29512Orientation.signs 18 0x76b996b797b69781968196b7768471846184918364728742978164814280874083408140))).map Grid.toRows)
private def box29512_12_gram146_run0 : Option (Grid 12) := box29512_12_gram146_run0Rows.map Grid.ofRows
private theorem box29512_12_gram146_run0_eq : (box29512_12_gram144_right.bind (run row29512Orientation.signs 18 0x76b996b797b69781968196b7768471846184918364728742978164814280874083408140)) = box29512_12_gram146_run0 := by decide +kernel

private theorem box29512_12_gram146_run : box29512_12_gram144_right.bind (run row29512Orientation.signs 18 0x76b996b797b69781968196b7768471846184918364728742978164814280874083408140) = box29512_12_gram146_run0 :=
  box29512_12_gram146_run0_eq

def box29512_12_gram146 : Tree 12 := .close 18 0x76b996b797b69781968196b7768471846184918364728742978164814280874083408140
private theorem box29512_12_gram146_checked : box29512_12_gram146.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram144_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram146_run (by decide +kernel)

def box29512_12_gram144 : Tree 12 := .split 7 0xa65161a56184a184918383408140 0 8 (203029989540425) box29512_12_gram145 box29512_12_gram146
private theorem box29512_12_gram144_checked : box29512_12_gram144.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram143_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram144_run box29512_12_gram144_left_eq box29512_12_gram144_right_eq box29512_12_gram145_checked box29512_12_gram146_checked

private def box29512_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram143_right.bind (run row29512Orientation.signs 32 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b797b696b797b696b797b676849681648196b797b6768496b7648797b67684618497819681648196b7648761a57684a18471846184918397816481874083408140))).map Grid.toRows)
private def box29512_12_gram147_run0 : Option (Grid 12) := box29512_12_gram147_run0Rows.map Grid.ofRows
private theorem box29512_12_gram147_run0_eq : (box29512_12_gram143_right.bind (run row29512Orientation.signs 32 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b797b696b797b696b797b676849681648196b797b6768496b7648797b67684618497819681648196b7648761a57684a18471846184918397816481874083408140)) = box29512_12_gram147_run0 := by decide +kernel

private def box29512_12_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram147_run0.bind (run row29512Orientation.signs 32 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b7))).map Grid.toRows)
private def box29512_12_gram147_run32 : Option (Grid 12) := box29512_12_gram147_run32Rows.map Grid.ofRows
private theorem box29512_12_gram147_run32_eq : (box29512_12_gram147_run0.bind (run row29512Orientation.signs 32 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b7)) = box29512_12_gram147_run32 := by decide +kernel

private def box29512_12_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram147_run32.bind (run row29512Orientation.signs 19 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7))).map Grid.toRows)
private def box29512_12_gram147_run64 : Option (Grid 12) := box29512_12_gram147_run64Rows.map Grid.ofRows
private theorem box29512_12_gram147_run64_eq : (box29512_12_gram147_run32.bind (run row29512Orientation.signs 19 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7)) = box29512_12_gram147_run64 := by decide +kernel

private theorem box29512_12_gram147_run : box29512_12_gram143_right.bind (run row29512Orientation.signs 83 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b797b696b797b696b797b676849681648196b797b6768496b7648797b67684618497819681648196b7648761a57684a18471846184918397816481874083408140) = box29512_12_gram147_run64 :=
  run_from_eq row29512Orientation.signs 32 51 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b797b696b797b696b797b676849681648196b797b6768496b7648797b67684618497819681648196b7648761a57684a18471846184918397816481874083408140 box29512_12_gram147_run0_eq (run_from_eq row29512Orientation.signs 32 19 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b7 box29512_12_gram147_run32_eq (box29512_12_gram147_run64_eq))

private def box29512_12_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram147_run64 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box29512_12_gram147_left : Option (Grid 12) := box29512_12_gram147_leftRows.map Grid.ofRows
private theorem box29512_12_gram147_left_eq : splitChild? row29512Orientation.signs box29512_12_gram147_run64 0 0 0 8 (203029989540425) false = box29512_12_gram147_left := by decide +kernel

private def box29512_12_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram147_run64 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box29512_12_gram147_right : Option (Grid 12) := box29512_12_gram147_rightRows.map Grid.ofRows
private theorem box29512_12_gram147_right_eq : splitChild? row29512Orientation.signs box29512_12_gram147_run64 0 0 0 8 (203029989540425) true = box29512_12_gram147_right := by decide +kernel

private def box29512_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram147_left.bind (run row29512Orientation.signs 15 0x918797b67684718491836472874287919781968164814280874083408140))).map Grid.toRows)
private def box29512_12_gram148_run0 : Option (Grid 12) := box29512_12_gram148_run0Rows.map Grid.ofRows
private theorem box29512_12_gram148_run0_eq : (box29512_12_gram147_left.bind (run row29512Orientation.signs 15 0x918797b67684718491836472874287919781968164814280874083408140)) = box29512_12_gram148_run0 := by decide +kernel

private theorem box29512_12_gram148_run : box29512_12_gram147_left.bind (run row29512Orientation.signs 15 0x918797b67684718491836472874287919781968164814280874083408140) = box29512_12_gram148_run0 :=
  box29512_12_gram148_run0_eq

def box29512_12_gram148 : Tree 12 := .close 15 0x918797b67684718491836472874287919781968164814280874083408140
private theorem box29512_12_gram148_checked : box29512_12_gram148.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram147_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram148_run (by decide +kernel)

private def box29512_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram147_right.bind (run row29512Orientation.signs 9 0x76b996b797b6768487919781968164818140))).map Grid.toRows)
private def box29512_12_gram149_run0 : Option (Grid 12) := box29512_12_gram149_run0Rows.map Grid.ofRows
private theorem box29512_12_gram149_run0_eq : (box29512_12_gram147_right.bind (run row29512Orientation.signs 9 0x76b996b797b6768487919781968164818140)) = box29512_12_gram149_run0 := by decide +kernel

private theorem box29512_12_gram149_run : box29512_12_gram147_right.bind (run row29512Orientation.signs 9 0x76b996b797b6768487919781968164818140) = box29512_12_gram149_run0 :=
  box29512_12_gram149_run0_eq

def box29512_12_gram149 : Tree 12 := .close 9 0x76b996b797b6768487919781968164818140
private theorem box29512_12_gram149_checked : box29512_12_gram149.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram147_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram149_run (by decide +kernel)

def box29512_12_gram147 : Tree 12 := .split 83 0x76b996b797b67684718461848791978176b996b7648797b676847184879197819681648196b7648797b676847184618487919781968196b7648797b676847184618487919781968196b7648797b67684718461848791978196b7648797b676847184879196b797b696b797b696b797b676849681648196b797b6768496b7648797b67684618497819681648196b7648761a57684a18471846184918397816481874083408140 0 8 (203029989540425) box29512_12_gram148 box29512_12_gram149
private theorem box29512_12_gram147_checked : box29512_12_gram147.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram143_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram147_run box29512_12_gram147_left_eq box29512_12_gram147_right_eq box29512_12_gram148_checked box29512_12_gram149_checked

def box29512_12_gram143 : Tree 12 := .split 13 0x64877681648161a5a685a184a187a78487408742428081408130 4 8 (-77776333234385) box29512_12_gram144 box29512_12_gram147
private theorem box29512_12_gram143_checked : box29512_12_gram143.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram139_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram143_run box29512_12_gram143_left_eq box29512_12_gram143_right_eq box29512_12_gram144_checked box29512_12_gram147_checked

def box29512_12_gram139 : Tree 12 := .split 0 0x0 0 8 (197469429152210) box29512_12_gram140 box29512_12_gram143
private theorem box29512_12_gram139_checked : box29512_12_gram139.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram125_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram139_run box29512_12_gram139_left_eq box29512_12_gram139_right_eq box29512_12_gram140_checked box29512_12_gram143_checked

def box29512_12_gram125 : Tree 12 := .split 1 0x8320 4 8 (-83463907873266) box29512_12_gram126 box29512_12_gram139
private theorem box29512_12_gram125_checked : box29512_12_gram125.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram125_run box29512_12_gram125_left_eq box29512_12_gram125_right_eq box29512_12_gram126_checked box29512_12_gram139_checked

def box29512_12_gram117 : Tree 12 := .split 0 0x0 0 8 (186348308375781) box29512_12_gram118 box29512_12_gram125
theorem box29512_12_gram117_checked : box29512_12_gram117.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram117_run box29512_12_gram117_left_eq box29512_12_gram117_right_eq box29512_12_gram118_checked box29512_12_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
