module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11.Bounds

/-! # Gram checks for row 29512 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_11_gram107_run : box29512_11_gram65_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram65_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram65_right

private def box29512_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram65_right 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box29512_11_gram107_left : Option (Grid 12) := box29512_11_gram107_leftRows.map Grid.ofRows
private theorem box29512_11_gram107_left_eq : splitChild? row29512Orientation.signs box29512_11_gram65_right 0 0 0 8 (185896485884338) false = box29512_11_gram107_left := by decide +kernel

private def box29512_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram65_right 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box29512_11_gram107_right : Option (Grid 12) := box29512_11_gram107_rightRows.map Grid.ofRows
private theorem box29512_11_gram107_right_eq : splitChild? row29512Orientation.signs box29512_11_gram65_right 0 0 0 8 (185896485884338) true = box29512_11_gram107_right := by decide +kernel

private def box29512_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram107_left.bind (run row29512Orientation.signs 3 0x874242808130))).map Grid.toRows)
private def box29512_11_gram108_run0 : Option (Grid 12) := box29512_11_gram108_run0Rows.map Grid.ofRows
private theorem box29512_11_gram108_run0_eq : (box29512_11_gram107_left.bind (run row29512Orientation.signs 3 0x874242808130)) = box29512_11_gram108_run0 := by decide +kernel

private theorem box29512_11_gram108_run : box29512_11_gram107_left.bind (run row29512Orientation.signs 3 0x874242808130) = box29512_11_gram108_run0 :=
  box29512_11_gram108_run0_eq

private def box29512_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram108_run0 0 0 4 8 (-82597577785289) false).map Grid.toRows)
private def box29512_11_gram108_left : Option (Grid 12) := box29512_11_gram108_leftRows.map Grid.ofRows
private theorem box29512_11_gram108_left_eq : splitChild? row29512Orientation.signs box29512_11_gram108_run0 0 0 4 8 (-82597577785289) false = box29512_11_gram108_left := by decide +kernel

private def box29512_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram108_run0 0 0 4 8 (-82597577785289) true).map Grid.toRows)
private def box29512_11_gram108_right : Option (Grid 12) := box29512_11_gram108_rightRows.map Grid.ofRows
private theorem box29512_11_gram108_right_eq : splitChild? row29512Orientation.signs box29512_11_gram108_run0 0 0 4 8 (-82597577785289) true = box29512_11_gram108_right := by decide +kernel

private def box29512_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram108_left.bind (run row29512Orientation.signs 32 0x96b7618761a5a165768497816481a651a041a1406487618761a5a16576846481a651a041a140618781a461a5a16576846481a651a041a1406487618781a4768461a5a1656481a651a0416487618761a5a165a184a084a6537681648163816320a1876187a087a685a78471847681874083408140))).map Grid.toRows)
private def box29512_11_gram109_run0 : Option (Grid 12) := box29512_11_gram109_run0Rows.map Grid.ofRows
private theorem box29512_11_gram109_run0_eq : (box29512_11_gram108_left.bind (run row29512Orientation.signs 32 0x96b7618761a5a165768497816481a651a041a1406487618761a5a16576846481a651a041a140618781a461a5a16576846481a651a041a1406487618781a4768461a5a1656481a651a0416487618761a5a165a184a084a6537681648163816320a1876187a087a685a78471847681874083408140)) = box29512_11_gram109_run0 := by decide +kernel

private def box29512_11_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram109_run0.bind (run row29512Orientation.signs 26 0x96b7618761a5a165768497816481a651a041a1406487618761a5a16576846481a651a041a140618781a461a5a16576846481a651))).map Grid.toRows)
private def box29512_11_gram109_run32 : Option (Grid 12) := box29512_11_gram109_run32Rows.map Grid.ofRows
private theorem box29512_11_gram109_run32_eq : (box29512_11_gram109_run0.bind (run row29512Orientation.signs 26 0x96b7618761a5a165768497816481a651a041a1406487618761a5a16576846481a651a041a140618781a461a5a16576846481a651)) = box29512_11_gram109_run32 := by decide +kernel

private theorem box29512_11_gram109_run : box29512_11_gram108_left.bind (run row29512Orientation.signs 58 0x96b7618761a5a165768497816481a651a041a1406487618761a5a16576846481a651a041a140618781a461a5a16576846481a651a041a1406487618781a4768461a5a1656481a651a0416487618761a5a165a184a084a6537681648163816320a1876187a087a685a78471847681874083408140) = box29512_11_gram109_run32 :=
  run_from_eq row29512Orientation.signs 32 26 0x96b7618761a5a165768497816481a651a041a1406487618761a5a16576846481a651a041a140618781a461a5a16576846481a651a041a1406487618781a4768461a5a1656481a651a0416487618761a5a165a184a084a6537681648163816320a1876187a087a685a78471847681874083408140 box29512_11_gram109_run0_eq (box29512_11_gram109_run32_eq)

private def box29512_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram109_run32 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box29512_11_gram109_left : Option (Grid 12) := box29512_11_gram109_leftRows.map Grid.ofRows
private theorem box29512_11_gram109_left_eq : splitChild? row29512Orientation.signs box29512_11_gram109_run32 0 0 0 8 (174734171815654) false = box29512_11_gram109_left := by decide +kernel

private def box29512_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram109_run32 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box29512_11_gram109_right : Option (Grid 12) := box29512_11_gram109_rightRows.map Grid.ofRows
private theorem box29512_11_gram109_right_eq : splitChild? row29512Orientation.signs box29512_11_gram109_run32 0 0 0 8 (174734171815654) true = box29512_11_gram109_right := by decide +kernel

private def box29512_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram109_left.bind (run row29512Orientation.signs 8 0x8761618761a5a1847184872187408140))).map Grid.toRows)
private def box29512_11_gram110_run0 : Option (Grid 12) := box29512_11_gram110_run0Rows.map Grid.ofRows
private theorem box29512_11_gram110_run0_eq : (box29512_11_gram109_left.bind (run row29512Orientation.signs 8 0x8761618761a5a1847184872187408140)) = box29512_11_gram110_run0 := by decide +kernel

private theorem box29512_11_gram110_run : box29512_11_gram109_left.bind (run row29512Orientation.signs 8 0x8761618761a5a1847184872187408140) = box29512_11_gram110_run0 :=
  box29512_11_gram110_run0_eq

def box29512_11_gram110 : Tree 12 := .close 8 0x8761618761a5a1847184872187408140
private theorem box29512_11_gram110_checked : box29512_11_gram110.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram110_run (by decide +kernel)

private def box29512_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram109_right.bind (run row29512Orientation.signs 32 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041a14096b7618797b661a5a165978196817681a651a041a1402140943096b7618797b661a5a1657684718490839781968194816481a651a04132808340a1408140))).map Grid.toRows)
private def box29512_11_gram111_run0 : Option (Grid 12) := box29512_11_gram111_run0Rows.map Grid.ofRows
private theorem box29512_11_gram111_run0_eq : (box29512_11_gram109_right.bind (run row29512Orientation.signs 32 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041a14096b7618797b661a5a165978196817681a651a041a1402140943096b7618797b661a5a1657684718490839781968194816481a651a04132808340a1408140)) = box29512_11_gram111_run0 := by decide +kernel

private def box29512_11_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram111_run0.bind (run row29512Orientation.signs 32 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041))).map Grid.toRows)
private def box29512_11_gram111_run32 : Option (Grid 12) := box29512_11_gram111_run32Rows.map Grid.ofRows
private theorem box29512_11_gram111_run32_eq : (box29512_11_gram111_run0.bind (run row29512Orientation.signs 32 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041)) = box29512_11_gram111_run32 := by decide +kernel

private def box29512_11_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram111_run32.bind (run row29512Orientation.signs 32 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791))).map Grid.toRows)
private def box29512_11_gram111_run64 : Option (Grid 12) := box29512_11_gram111_run64Rows.map Grid.ofRows
private theorem box29512_11_gram111_run64_eq : (box29512_11_gram111_run32.bind (run row29512Orientation.signs 32 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791)) = box29512_11_gram111_run64 := by decide +kernel

private def box29512_11_gram111_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram111_run64.bind (run row29512Orientation.signs 8 0x86b1b8918671876176b996b7b19797b6))).map Grid.toRows)
private def box29512_11_gram111_run96 : Option (Grid 12) := box29512_11_gram111_run96Rows.map Grid.ofRows
private theorem box29512_11_gram111_run96_eq : (box29512_11_gram111_run64.bind (run row29512Orientation.signs 8 0x86b1b8918671876176b996b7b19797b6)) = box29512_11_gram111_run96 := by decide +kernel

private theorem box29512_11_gram111_run : box29512_11_gram109_right.bind (run row29512Orientation.signs 104 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041a14096b7618797b661a5a165978196817681a651a041a1402140943096b7618797b661a5a1657684718490839781968194816481a651a04132808340a1408140) = box29512_11_gram111_run96 :=
  run_from_eq row29512Orientation.signs 32 72 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041a14096b7618797b661a5a165978196817681a651a041a1402140943096b7618797b661a5a1657684718490839781968194816481a651a04132808340a1408140 box29512_11_gram111_run0_eq (run_from_eq row29512Orientation.signs 32 40 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041 box29512_11_gram111_run32_eq (run_from_eq row29512Orientation.signs 32 8 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791 box29512_11_gram111_run64_eq (box29512_11_gram111_run96_eq)))

def box29512_11_gram111 : Tree 12 := .close 104 0x86b1b8918671876176b996b7b19797b6718661a5b16576847184879197819681b5816481b8618561a651b52196b7b1976487618797b685a67186b27661a5b1657684b584b1847184526354a1b8918791968164816381b871a651a14096b7b4976487618797b661a5b165a16596817681a651a041a14096b7618797b685a6b586b18661a5a165968176818561a651a041a14096b7618797b661a5a165978196817681a651a041a1402140943096b7618797b661a5a1657684718490839781968194816481a651a04132808340a1408140
private theorem box29512_11_gram111_checked : box29512_11_gram111.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram111_run (by decide +kernel)

def box29512_11_gram109 : Tree 12 := .split 58 0x96b7618761a5a165768497816481a651a041a1406487618761a5a16576846481a651a041a140618781a461a5a16576846481a651a041a1406487618781a4768461a5a1656481a651a0416487618761a5a165a184a084a6537681648163816320a1876187a087a685a78471847681874083408140 0 8 (174734171815654) box29512_11_gram110 box29512_11_gram111
private theorem box29512_11_gram109_checked : box29512_11_gram109.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram108_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram109_run box29512_11_gram109_left_eq box29512_11_gram109_right_eq box29512_11_gram110_checked box29512_11_gram111_checked

private def box29512_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram108_right.bind (run row29512Orientation.signs 25 0x76b996b797b697819681768196b761a581a47681a65161a5a165a1849781a1876187a685a784718476818740873183408140))).map Grid.toRows)
private def box29512_11_gram112_run0 : Option (Grid 12) := box29512_11_gram112_run0Rows.map Grid.ofRows
private theorem box29512_11_gram112_run0_eq : (box29512_11_gram108_right.bind (run row29512Orientation.signs 25 0x76b996b797b697819681768196b761a581a47681a65161a5a165a1849781a1876187a685a784718476818740873183408140)) = box29512_11_gram112_run0 := by decide +kernel

private theorem box29512_11_gram112_run : box29512_11_gram108_right.bind (run row29512Orientation.signs 25 0x76b996b797b697819681768196b761a581a47681a65161a5a165a1849781a1876187a685a784718476818740873183408140) = box29512_11_gram112_run0 :=
  box29512_11_gram112_run0_eq

def box29512_11_gram112 : Tree 12 := .close 25 0x76b996b797b697819681768196b761a581a47681a65161a5a165a1849781a1876187a685a784718476818740873183408140
private theorem box29512_11_gram112_checked : box29512_11_gram112.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram108_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram112_run (by decide +kernel)

def box29512_11_gram108 : Tree 12 := .split 3 0x874242808130 4 8 (-82597577785289) box29512_11_gram109 box29512_11_gram112
private theorem box29512_11_gram108_checked : box29512_11_gram108.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram107_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram108_run box29512_11_gram108_left_eq box29512_11_gram108_right_eq box29512_11_gram109_checked box29512_11_gram112_checked

private def box29512_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram107_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_11_gram113_run0 : Option (Grid 12) := box29512_11_gram113_run0Rows.map Grid.ofRows
private theorem box29512_11_gram113_run0_eq : (box29512_11_gram107_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_11_gram113_run0 := by decide +kernel

private theorem box29512_11_gram113_run : box29512_11_gram107_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_11_gram113_run0 :=
  box29512_11_gram113_run0_eq

private def box29512_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram113_run0 0 0 4 8 (-82597577785289) false).map Grid.toRows)
private def box29512_11_gram113_left : Option (Grid 12) := box29512_11_gram113_leftRows.map Grid.ofRows
private theorem box29512_11_gram113_left_eq : splitChild? row29512Orientation.signs box29512_11_gram113_run0 0 0 4 8 (-82597577785289) false = box29512_11_gram113_left := by decide +kernel

private def box29512_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram113_run0 0 0 4 8 (-82597577785289) true).map Grid.toRows)
private def box29512_11_gram113_right : Option (Grid 12) := box29512_11_gram113_rightRows.map Grid.ofRows
private theorem box29512_11_gram113_right_eq : splitChild? row29512Orientation.signs box29512_11_gram113_run0 0 0 4 8 (-82597577785289) true = box29512_11_gram113_right := by decide +kernel

private theorem box29512_11_gram114_run : box29512_11_gram113_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram113_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram113_left

private def box29512_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram113_left 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram114_left : Option (Grid 12) := box29512_11_gram114_leftRows.map Grid.ofRows
private theorem box29512_11_gram114_left_eq : splitChild? row29512Orientation.signs box29512_11_gram113_left 0 0 0 8 (197058799953022) false = box29512_11_gram114_left := by decide +kernel

private def box29512_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram113_left 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram114_right : Option (Grid 12) := box29512_11_gram114_rightRows.map Grid.ofRows
private theorem box29512_11_gram114_right_eq : splitChild? row29512Orientation.signs box29512_11_gram113_left 0 0 0 8 (197058799953022) true = box29512_11_gram114_right := by decide +kernel

private def box29512_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram114_left.bind (run row29512Orientation.signs 21 0xa65161a56184a651648776846184648161a5a685a1846184a174647276818740a7848742428081408130))).map Grid.toRows)
private def box29512_11_gram115_run0 : Option (Grid 12) := box29512_11_gram115_run0Rows.map Grid.ofRows
private theorem box29512_11_gram115_run0_eq : (box29512_11_gram114_left.bind (run row29512Orientation.signs 21 0xa65161a56184a651648776846184648161a5a685a1846184a174647276818740a7848742428081408130)) = box29512_11_gram115_run0 := by decide +kernel

private theorem box29512_11_gram115_run : box29512_11_gram114_left.bind (run row29512Orientation.signs 21 0xa65161a56184a651648776846184648161a5a685a1846184a174647276818740a7848742428081408130) = box29512_11_gram115_run0 :=
  box29512_11_gram115_run0_eq

private def box29512_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram115_run0 0 0 4 8 (-88307738523308) false).map Grid.toRows)
private def box29512_11_gram115_left : Option (Grid 12) := box29512_11_gram115_leftRows.map Grid.ofRows
private theorem box29512_11_gram115_left_eq : splitChild? row29512Orientation.signs box29512_11_gram115_run0 0 0 4 8 (-88307738523308) false = box29512_11_gram115_left := by decide +kernel

private def box29512_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram115_run0 0 0 4 8 (-88307738523308) true).map Grid.toRows)
private def box29512_11_gram115_right : Option (Grid 12) := box29512_11_gram115_rightRows.map Grid.ofRows
private theorem box29512_11_gram115_right_eq : splitChild? row29512Orientation.signs box29512_11_gram115_run0 0 0 4 8 (-88307738523308) true = box29512_11_gram115_right := by decide +kernel

private def box29512_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram115_left.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487618797b661a5768471848791a65196b797b6768461849681648196b7648797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a18471846184918364729781968164814280874083408140))).map Grid.toRows)
private def box29512_11_gram116_run0 : Option (Grid 12) := box29512_11_gram116_run0Rows.map Grid.ofRows
private theorem box29512_11_gram116_run0_eq : (box29512_11_gram115_left.bind (run row29512Orientation.signs 32 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487618797b661a5768471848791a65196b797b6768461849681648196b7648797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a18471846184918364729781968164814280874083408140)) = box29512_11_gram116_run0 := by decide +kernel

private def box29512_11_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram116_run0.bind (run row29512Orientation.signs 31 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487618797b661a5768471848791a65196b797b6768461849681648196b76487))).map Grid.toRows)
private def box29512_11_gram116_run32 : Option (Grid 12) := box29512_11_gram116_run32Rows.map Grid.ofRows
private theorem box29512_11_gram116_run32_eq : (box29512_11_gram116_run0.bind (run row29512Orientation.signs 31 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487618797b661a5768471848791a65196b797b6768461849681648196b76487)) = box29512_11_gram116_run32 := by decide +kernel

private theorem box29512_11_gram116_run : box29512_11_gram115_left.bind (run row29512Orientation.signs 63 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487618797b661a5768471848791a65196b797b6768461849681648196b7648797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a18471846184918364729781968164814280874083408140) = box29512_11_gram116_run32 :=
  run_from_eq row29512Orientation.signs 32 31 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487618797b661a5768471848791a65196b797b6768461849681648196b7648797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a18471846184918364729781968164814280874083408140 box29512_11_gram116_run0_eq (box29512_11_gram116_run32_eq)

def box29512_11_gram116 : Tree 12 := .close 63 0x976176b996b7618797b661a5768471848791978196816481a65176b996b76487618797b661a5768471848791a65196b797b6768461849681648196b7648797b661a5768496816481a65196b797b661a576846184978196816481a65196b7648797b661a57684a18471846184918364729781968164814280874083408140
private theorem box29512_11_gram116_checked : box29512_11_gram116.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram115_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram116_run (by decide +kernel)

private def box29512_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram115_right.bind (run row29512Orientation.signs 32 0x7064708260826472768164818671876176b996b797b661a576846084978196816481a65196b76487618797b661a5a6847684a184718491839781968164814280874083408140))).map Grid.toRows)
private def box29512_11_gram117_run0 : Option (Grid 12) := box29512_11_gram117_run0Rows.map Grid.ofRows
private theorem box29512_11_gram117_run0_eq : (box29512_11_gram115_right.bind (run row29512Orientation.signs 32 0x7064708260826472768164818671876176b996b797b661a576846084978196816481a65196b76487618797b661a5a6847684a184718491839781968164814280874083408140)) = box29512_11_gram117_run0 := by decide +kernel

private def box29512_11_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram117_run0.bind (run row29512Orientation.signs 3 0x706470826082))).map Grid.toRows)
private def box29512_11_gram117_run32 : Option (Grid 12) := box29512_11_gram117_run32Rows.map Grid.ofRows
private theorem box29512_11_gram117_run32_eq : (box29512_11_gram117_run0.bind (run row29512Orientation.signs 3 0x706470826082)) = box29512_11_gram117_run32 := by decide +kernel

private theorem box29512_11_gram117_run : box29512_11_gram115_right.bind (run row29512Orientation.signs 35 0x7064708260826472768164818671876176b996b797b661a576846084978196816481a65196b76487618797b661a5a6847684a184718491839781968164814280874083408140) = box29512_11_gram117_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x7064708260826472768164818671876176b996b797b661a576846084978196816481a65196b76487618797b661a5a6847684a184718491839781968164814280874083408140 box29512_11_gram117_run0_eq (box29512_11_gram117_run32_eq)

def box29512_11_gram117 : Tree 12 := .close 35 0x7064708260826472768164818671876176b996b797b661a576846084978196816481a65196b76487618797b661a5a6847684a184718491839781968164814280874083408140
private theorem box29512_11_gram117_checked : box29512_11_gram117.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram115_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram117_run (by decide +kernel)

def box29512_11_gram115 : Tree 12 := .split 21 0xa65161a56184a651648776846184648161a5a685a1846184a174647276818740a7848742428081408130 4 8 (-88307738523308) box29512_11_gram116 box29512_11_gram117
private theorem box29512_11_gram115_checked : box29512_11_gram115.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram114_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram115_run box29512_11_gram115_left_eq box29512_11_gram115_right_eq box29512_11_gram116_checked box29512_11_gram117_checked

private def box29512_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram114_right.bind (run row29512Orientation.signs 9 0x61a5a685a184a174a7848742428081408130))).map Grid.toRows)
private def box29512_11_gram118_run0 : Option (Grid 12) := box29512_11_gram118_run0Rows.map Grid.ofRows
private theorem box29512_11_gram118_run0_eq : (box29512_11_gram114_right.bind (run row29512Orientation.signs 9 0x61a5a685a184a174a7848742428081408130)) = box29512_11_gram118_run0 := by decide +kernel

private theorem box29512_11_gram118_run : box29512_11_gram114_right.bind (run row29512Orientation.signs 9 0x61a5a685a184a174a7848742428081408130) = box29512_11_gram118_run0 :=
  box29512_11_gram118_run0_eq

private def box29512_11_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram118_run0 0 0 4 8 (-88307738523308) false).map Grid.toRows)
private def box29512_11_gram118_left : Option (Grid 12) := box29512_11_gram118_leftRows.map Grid.ofRows
private theorem box29512_11_gram118_left_eq : splitChild? row29512Orientation.signs box29512_11_gram118_run0 0 0 4 8 (-88307738523308) false = box29512_11_gram118_left := by decide +kernel

private def box29512_11_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram118_run0 0 0 4 8 (-88307738523308) true).map Grid.toRows)
private def box29512_11_gram118_right : Option (Grid 12) := box29512_11_gram118_rightRows.map Grid.ofRows
private theorem box29512_11_gram118_right_eq : splitChild? row29512Orientation.signs box29512_11_gram118_run0 0 0 4 8 (-88307738523308) true = box29512_11_gram118_right := by decide +kernel

private def box29512_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram118_left.bind (run row29512Orientation.signs 15 0x6184648761a57684a651618464816184648761a5a1847681648187408140))).map Grid.toRows)
private def box29512_11_gram119_run0 : Option (Grid 12) := box29512_11_gram119_run0Rows.map Grid.ofRows
private theorem box29512_11_gram119_run0_eq : (box29512_11_gram118_left.bind (run row29512Orientation.signs 15 0x6184648761a57684a651618464816184648761a5a1847681648187408140)) = box29512_11_gram119_run0 := by decide +kernel

private theorem box29512_11_gram119_run : box29512_11_gram118_left.bind (run row29512Orientation.signs 15 0x6184648761a57684a651618464816184648761a5a1847681648187408140) = box29512_11_gram119_run0 :=
  box29512_11_gram119_run0_eq

private def box29512_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram119_run0 0 0 0 8 (202639956987364) false).map Grid.toRows)
private def box29512_11_gram119_left : Option (Grid 12) := box29512_11_gram119_leftRows.map Grid.ofRows
private theorem box29512_11_gram119_left_eq : splitChild? row29512Orientation.signs box29512_11_gram119_run0 0 0 0 8 (202639956987364) false = box29512_11_gram119_left := by decide +kernel

private def box29512_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram119_run0 0 0 0 8 (202639956987364) true).map Grid.toRows)
private def box29512_11_gram119_right : Option (Grid 12) := box29512_11_gram119_rightRows.map Grid.ofRows
private theorem box29512_11_gram119_right_eq : splitChild? row29512Orientation.signs box29512_11_gram119_run0 0 0 0 8 (202639956987364) true = box29512_11_gram119_right := by decide +kernel

private def box29512_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram119_left.bind (run row29512Orientation.signs 14 0x876464818671876161a5a684a1847184647287428642648142808140))).map Grid.toRows)
private def box29512_11_gram120_run0 : Option (Grid 12) := box29512_11_gram120_run0Rows.map Grid.ofRows
private theorem box29512_11_gram120_run0_eq : (box29512_11_gram119_left.bind (run row29512Orientation.signs 14 0x876464818671876161a5a684a1847184647287428642648142808140)) = box29512_11_gram120_run0 := by decide +kernel

private theorem box29512_11_gram120_run : box29512_11_gram119_left.bind (run row29512Orientation.signs 14 0x876464818671876161a5a684a1847184647287428642648142808140) = box29512_11_gram120_run0 :=
  box29512_11_gram120_run0_eq

def box29512_11_gram120 : Tree 12 := .close 14 0x876464818671876161a5a684a1847184647287428642648142808140
private theorem box29512_11_gram120_checked : box29512_11_gram120.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram119_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram120_run (by decide +kernel)

private def box29512_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram119_right.bind (run row29512Orientation.signs 31 0x84728762867176b996b797b661a576848642978196816481a65196b797b661a57684a1847184618491836472874286429781968164814280874083408140))).map Grid.toRows)
private def box29512_11_gram121_run0 : Option (Grid 12) := box29512_11_gram121_run0Rows.map Grid.ofRows
private theorem box29512_11_gram121_run0_eq : (box29512_11_gram119_right.bind (run row29512Orientation.signs 31 0x84728762867176b996b797b661a576848642978196816481a65196b797b661a57684a1847184618491836472874286429781968164814280874083408140)) = box29512_11_gram121_run0 := by decide +kernel

private theorem box29512_11_gram121_run : box29512_11_gram119_right.bind (run row29512Orientation.signs 31 0x84728762867176b996b797b661a576848642978196816481a65196b797b661a57684a1847184618491836472874286429781968164814280874083408140) = box29512_11_gram121_run0 :=
  box29512_11_gram121_run0_eq

def box29512_11_gram121 : Tree 12 := .close 31 0x84728762867176b996b797b661a576848642978196816481a65196b797b661a57684a1847184618491836472874286429781968164814280874083408140
private theorem box29512_11_gram121_checked : box29512_11_gram121.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram119_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram121_run (by decide +kernel)

def box29512_11_gram119 : Tree 12 := .split 15 0x6184648761a57684a651618464816184648761a5a1847681648187408140 0 8 (202639956987364) box29512_11_gram120 box29512_11_gram121
private theorem box29512_11_gram119_checked : box29512_11_gram119.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram118_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram119_run box29512_11_gram119_left_eq box29512_11_gram119_right_eq box29512_11_gram120_checked box29512_11_gram121_checked

private def box29512_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram118_right.bind (run row29512Orientation.signs 13 0x61a561846481a6516184648761a5a18471847681648187408140))).map Grid.toRows)
private def box29512_11_gram122_run0 : Option (Grid 12) := box29512_11_gram122_run0Rows.map Grid.ofRows
private theorem box29512_11_gram122_run0_eq : (box29512_11_gram118_right.bind (run row29512Orientation.signs 13 0x61a561846481a6516184648761a5a18471847681648187408140)) = box29512_11_gram122_run0 := by decide +kernel

private theorem box29512_11_gram122_run : box29512_11_gram118_right.bind (run row29512Orientation.signs 13 0x61a561846481a6516184648761a5a18471847681648187408140) = box29512_11_gram122_run0 :=
  box29512_11_gram122_run0_eq

private def box29512_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram122_run0 0 0 0 8 (202639956987364) false).map Grid.toRows)
private def box29512_11_gram122_left : Option (Grid 12) := box29512_11_gram122_leftRows.map Grid.ofRows
private theorem box29512_11_gram122_left_eq : splitChild? row29512Orientation.signs box29512_11_gram122_run0 0 0 0 8 (202639956987364) false = box29512_11_gram122_left := by decide +kernel

private def box29512_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram122_run0 0 0 0 8 (202639956987364) true).map Grid.toRows)
private def box29512_11_gram122_right : Option (Grid 12) := box29512_11_gram122_rightRows.map Grid.ofRows
private theorem box29512_11_gram122_right_eq : splitChild? row29512Orientation.signs box29512_11_gram122_run0 0 0 0 8 (202639956987364) true = box29512_11_gram122_right := by decide +kernel

private def box29512_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram122_left.bind (run row29512Orientation.signs 25 0x96b797b67684864297819681648196b797b661a57684a1847184618491836472874286429781968164814280874083408140))).map Grid.toRows)
private def box29512_11_gram123_run0 : Option (Grid 12) := box29512_11_gram123_run0Rows.map Grid.ofRows
private theorem box29512_11_gram123_run0_eq : (box29512_11_gram122_left.bind (run row29512Orientation.signs 25 0x96b797b67684864297819681648196b797b661a57684a1847184618491836472874286429781968164814280874083408140)) = box29512_11_gram123_run0 := by decide +kernel

private theorem box29512_11_gram123_run : box29512_11_gram122_left.bind (run row29512Orientation.signs 25 0x96b797b67684864297819681648196b797b661a57684a1847184618491836472874286429781968164814280874083408140) = box29512_11_gram123_run0 :=
  box29512_11_gram123_run0_eq

def box29512_11_gram123 : Tree 12 := .close 25 0x96b797b67684864297819681648196b797b661a57684a1847184618491836472874286429781968164814280874083408140
private theorem box29512_11_gram123_checked : box29512_11_gram123.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram122_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram123_run (by decide +kernel)

private def box29512_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram122_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681918364728742864264814280874083408140))).map Grid.toRows)
private def box29512_11_gram124_run0 : Option (Grid 12) := box29512_11_gram124_run0Rows.map Grid.ofRows
private theorem box29512_11_gram124_run0_eq : (box29512_11_gram122_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681918364728742864264814280874083408140)) = box29512_11_gram124_run0 := by decide +kernel

private theorem box29512_11_gram124_run : box29512_11_gram122_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681918364728742864264814280874083408140) = box29512_11_gram124_run0 :=
  box29512_11_gram124_run0_eq

def box29512_11_gram124 : Tree 12 := .close 15 0x76b996b797b6768497819681918364728742864264814280874083408140
private theorem box29512_11_gram124_checked : box29512_11_gram124.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram122_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram124_run (by decide +kernel)

def box29512_11_gram122 : Tree 12 := .split 13 0x61a561846481a6516184648761a5a18471847681648187408140 0 8 (202639956987364) box29512_11_gram123 box29512_11_gram124
private theorem box29512_11_gram122_checked : box29512_11_gram122.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram118_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram122_run box29512_11_gram122_left_eq box29512_11_gram122_right_eq box29512_11_gram123_checked box29512_11_gram124_checked

def box29512_11_gram118 : Tree 12 := .split 9 0x61a5a685a184a174a7848742428081408130 4 8 (-88307738523308) box29512_11_gram119 box29512_11_gram122
private theorem box29512_11_gram118_checked : box29512_11_gram118.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram114_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram118_run box29512_11_gram118_left_eq box29512_11_gram118_right_eq box29512_11_gram119_checked box29512_11_gram122_checked

def box29512_11_gram114 : Tree 12 := .split 0 0x0 0 8 (197058799953022) box29512_11_gram115 box29512_11_gram118
private theorem box29512_11_gram114_checked : box29512_11_gram114.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram114_run box29512_11_gram114_left_eq box29512_11_gram114_right_eq box29512_11_gram115_checked box29512_11_gram118_checked

private theorem box29512_11_gram125_run : box29512_11_gram113_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram113_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram113_right

private def box29512_11_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram113_right 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram125_left : Option (Grid 12) := box29512_11_gram125_leftRows.map Grid.ofRows
private theorem box29512_11_gram125_left_eq : splitChild? row29512Orientation.signs box29512_11_gram113_right 0 0 0 8 (197058799953022) false = box29512_11_gram125_left := by decide +kernel

private def box29512_11_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram113_right 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram125_right : Option (Grid 12) := box29512_11_gram125_rightRows.map Grid.ofRows
private theorem box29512_11_gram125_right_eq : splitChild? row29512Orientation.signs box29512_11_gram113_right 0 0 0 8 (197058799953022) true = box29512_11_gram125_right := by decide +kernel

private def box29512_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram125_left.bind (run row29512Orientation.signs 32 0x76b996b797b676848674647287919681648176b996b797b661a5768496816481a65196b7648797b661a5a1657684618496816481a65196b76487618797b661a57684978196816481a651a1406487618761a5a1847184a084a082768164818740a1876187a685a784a2848742428081408130))).map Grid.toRows)
private def box29512_11_gram126_run0 : Option (Grid 12) := box29512_11_gram126_run0Rows.map Grid.ofRows
private theorem box29512_11_gram126_run0_eq : (box29512_11_gram125_left.bind (run row29512Orientation.signs 32 0x76b996b797b676848674647287919681648176b996b797b661a5768496816481a65196b7648797b661a5a1657684618496816481a65196b76487618797b661a57684978196816481a651a1406487618761a5a1847184a084a082768164818740a1876187a685a784a2848742428081408130)) = box29512_11_gram126_run0 := by decide +kernel

private def box29512_11_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram126_run0.bind (run row29512Orientation.signs 25 0x76b996b797b676848674647287919681648176b996b797b661a5768496816481a65196b7648797b661a5a165768461849681))).map Grid.toRows)
private def box29512_11_gram126_run32 : Option (Grid 12) := box29512_11_gram126_run32Rows.map Grid.ofRows
private theorem box29512_11_gram126_run32_eq : (box29512_11_gram126_run0.bind (run row29512Orientation.signs 25 0x76b996b797b676848674647287919681648176b996b797b661a5768496816481a65196b7648797b661a5a165768461849681)) = box29512_11_gram126_run32 := by decide +kernel

private theorem box29512_11_gram126_run : box29512_11_gram125_left.bind (run row29512Orientation.signs 57 0x76b996b797b676848674647287919681648176b996b797b661a5768496816481a65196b7648797b661a5a1657684618496816481a65196b76487618797b661a57684978196816481a651a1406487618761a5a1847184a084a082768164818740a1876187a685a784a2848742428081408130) = box29512_11_gram126_run32 :=
  run_from_eq row29512Orientation.signs 32 25 0x76b996b797b676848674647287919681648176b996b797b661a5768496816481a65196b7648797b661a5a1657684618496816481a65196b76487618797b661a57684978196816481a651a1406487618761a5a1847184a084a082768164818740a1876187a685a784a2848742428081408130 box29512_11_gram126_run0_eq (box29512_11_gram126_run32_eq)

def box29512_11_gram126 : Tree 12 := .close 57 0x76b996b797b676848674647287919681648176b996b797b661a5768496816481a65196b7648797b661a5a1657684618496816481a65196b76487618797b661a57684978196816481a651a1406487618761a5a1847184a084a082768164818740a1876187a685a784a2848742428081408130
private theorem box29512_11_gram126_checked : box29512_11_gram126.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram125_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram126_run (by decide +kernel)

private def box29512_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram125_right.bind (run row29512Orientation.signs 16 0x618464877681648161a5a685a140a130a084a0828740a2848742428081408130))).map Grid.toRows)
private def box29512_11_gram127_run0 : Option (Grid 12) := box29512_11_gram127_run0Rows.map Grid.ofRows
private theorem box29512_11_gram127_run0_eq : (box29512_11_gram125_right.bind (run row29512Orientation.signs 16 0x618464877681648161a5a685a140a130a084a0828740a2848742428081408130)) = box29512_11_gram127_run0 := by decide +kernel

private theorem box29512_11_gram127_run : box29512_11_gram125_right.bind (run row29512Orientation.signs 16 0x618464877681648161a5a685a140a130a084a0828740a2848742428081408130) = box29512_11_gram127_run0 :=
  box29512_11_gram127_run0_eq

private def box29512_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram127_run0 0 0 4 8 (-76887417047270) false).map Grid.toRows)
private def box29512_11_gram127_left : Option (Grid 12) := box29512_11_gram127_leftRows.map Grid.ofRows
private theorem box29512_11_gram127_left_eq : splitChild? row29512Orientation.signs box29512_11_gram127_run0 0 0 4 8 (-76887417047270) false = box29512_11_gram127_left := by decide +kernel

private def box29512_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram127_run0 0 0 4 8 (-76887417047270) true).map Grid.toRows)
private def box29512_11_gram127_right : Option (Grid 12) := box29512_11_gram127_rightRows.map Grid.ofRows
private theorem box29512_11_gram127_right_eq : splitChild? row29512Orientation.signs box29512_11_gram127_run0 0 0 4 8 (-76887417047270) true = box29512_11_gram127_right := by decide +kernel

private def box29512_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram127_left.bind (run row29512Orientation.signs 32 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b797b661a596b797b67684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140))).map Grid.toRows)
private def box29512_11_gram128_run0 : Option (Grid 12) := box29512_11_gram128_run0Rows.map Grid.ofRows
private theorem box29512_11_gram128_run0_eq : (box29512_11_gram127_left.bind (run row29512Orientation.signs 32 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b797b661a596b797b67684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140)) = box29512_11_gram128_run0 := by decide +kernel

private def box29512_11_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram128_run0.bind (run row29512Orientation.signs 32 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b7))).map Grid.toRows)
private def box29512_11_gram128_run32 : Option (Grid 12) := box29512_11_gram128_run32Rows.map Grid.ofRows
private theorem box29512_11_gram128_run32_eq : (box29512_11_gram128_run0.bind (run row29512Orientation.signs 32 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b7)) = box29512_11_gram128_run32 := by decide +kernel

private def box29512_11_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram128_run32.bind (run row29512Orientation.signs 5 0x876464818671874076b9))).map Grid.toRows)
private def box29512_11_gram128_run64 : Option (Grid 12) := box29512_11_gram128_run64Rows.map Grid.ofRows
private theorem box29512_11_gram128_run64_eq : (box29512_11_gram128_run32.bind (run row29512Orientation.signs 5 0x876464818671874076b9)) = box29512_11_gram128_run64 := by decide +kernel

private theorem box29512_11_gram128_run : box29512_11_gram127_left.bind (run row29512Orientation.signs 69 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b797b661a596b797b67684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140) = box29512_11_gram128_run64 :=
  run_from_eq row29512Orientation.signs 32 37 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b797b661a596b797b67684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140 box29512_11_gram128_run0_eq (run_from_eq row29512Orientation.signs 32 5 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b7 box29512_11_gram128_run32_eq (box29512_11_gram128_run64_eq))

def box29512_11_gram128 : Tree 12 := .close 69 0x876464818671874076b996b7648797b661a576847184618470628791978196816481a65176b996b7648797b676847184618460848791978196b7648797b67684718487919681648196b797b661a596b797b67684618496816481a65196b7648797b661a576846184978196816481a65196b7648761a5a6847684a1847184618491839781648183408140
private theorem box29512_11_gram128_checked : box29512_11_gram128.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram127_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram128_run (by decide +kernel)

private def box29512_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram127_right.bind (run row29512Orientation.signs 23 0x76b996b797b676b996b797b6768497819681648196b761a5a6847684a18471846184918397816481874083408140))).map Grid.toRows)
private def box29512_11_gram129_run0 : Option (Grid 12) := box29512_11_gram129_run0Rows.map Grid.ofRows
private theorem box29512_11_gram129_run0_eq : (box29512_11_gram127_right.bind (run row29512Orientation.signs 23 0x76b996b797b676b996b797b6768497819681648196b761a5a6847684a18471846184918397816481874083408140)) = box29512_11_gram129_run0 := by decide +kernel

private theorem box29512_11_gram129_run : box29512_11_gram127_right.bind (run row29512Orientation.signs 23 0x76b996b797b676b996b797b6768497819681648196b761a5a6847684a18471846184918397816481874083408140) = box29512_11_gram129_run0 :=
  box29512_11_gram129_run0_eq

def box29512_11_gram129 : Tree 12 := .close 23 0x76b996b797b676b996b797b6768497819681648196b761a5a6847684a18471846184918397816481874083408140
private theorem box29512_11_gram129_checked : box29512_11_gram129.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram129_run (by decide +kernel)

def box29512_11_gram127 : Tree 12 := .split 16 0x618464877681648161a5a685a140a130a084a0828740a2848742428081408130 4 8 (-76887417047270) box29512_11_gram128 box29512_11_gram129
private theorem box29512_11_gram127_checked : box29512_11_gram127.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram125_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram127_run box29512_11_gram127_left_eq box29512_11_gram127_right_eq box29512_11_gram128_checked box29512_11_gram129_checked

def box29512_11_gram125 : Tree 12 := .split 0 0x0 0 8 (197058799953022) box29512_11_gram126 box29512_11_gram127
private theorem box29512_11_gram125_checked : box29512_11_gram125.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram125_run box29512_11_gram125_left_eq box29512_11_gram125_right_eq box29512_11_gram126_checked box29512_11_gram127_checked

def box29512_11_gram113 : Tree 12 := .split 1 0x8320 4 8 (-82597577785289) box29512_11_gram114 box29512_11_gram125
private theorem box29512_11_gram113_checked : box29512_11_gram113.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram107_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram113_run box29512_11_gram113_left_eq box29512_11_gram113_right_eq box29512_11_gram114_checked box29512_11_gram125_checked

def box29512_11_gram107 : Tree 12 := .split 0 0x0 0 8 (185896485884338) box29512_11_gram108 box29512_11_gram113
theorem box29512_11_gram107_checked : box29512_11_gram107.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram107_run box29512_11_gram107_left_eq box29512_11_gram107_right_eq box29512_11_gram108_checked box29512_11_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
