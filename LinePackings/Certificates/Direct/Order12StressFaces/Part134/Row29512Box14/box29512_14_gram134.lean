module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram133_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_14_gram134_run0 : Option (Grid 12) := box29512_14_gram134_run0Rows.map Grid.ofRows
private theorem box29512_14_gram134_run0_eq : (box29512_14_gram133_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_14_gram134_run0 := by decide +kernel

private theorem box29512_14_gram134_run : box29512_14_gram133_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_14_gram134_run0 :=
  box29512_14_gram134_run0_eq

private def box29512_14_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram134_run0 0 0 4 8 (-85200568347397) false).map Grid.toRows)
private def box29512_14_gram134_left : Option (Grid 12) := box29512_14_gram134_leftRows.map Grid.ofRows
private theorem box29512_14_gram134_left_eq : splitChild? row29512Orientation.signs box29512_14_gram134_run0 0 0 4 8 (-85200568347397) false = box29512_14_gram134_left := by decide +kernel

private def box29512_14_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram134_run0 0 0 4 8 (-85200568347397) true).map Grid.toRows)
private def box29512_14_gram134_right : Option (Grid 12) := box29512_14_gram134_rightRows.map Grid.ofRows
private theorem box29512_14_gram134_right_eq : splitChild? row29512Orientation.signs box29512_14_gram134_run0 0 0 4 8 (-85200568347397) true = box29512_14_gram134_right := by decide +kernel

private def box29512_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram134_left.bind (run row29512Orientation.signs 3 0xa28487424280))).map Grid.toRows)
private def box29512_14_gram135_run0 : Option (Grid 12) := box29512_14_gram135_run0Rows.map Grid.ofRows
private theorem box29512_14_gram135_run0_eq : (box29512_14_gram134_left.bind (run row29512Orientation.signs 3 0xa28487424280)) = box29512_14_gram135_run0 := by decide +kernel

private theorem box29512_14_gram135_run : box29512_14_gram134_left.bind (run row29512Orientation.signs 3 0xa28487424280) = box29512_14_gram135_run0 :=
  box29512_14_gram135_run0_eq

private def box29512_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram135_run0 0 0 0 8 (176214689946537) false).map Grid.toRows)
private def box29512_14_gram135_left : Option (Grid 12) := box29512_14_gram135_leftRows.map Grid.ofRows
private theorem box29512_14_gram135_left_eq : splitChild? row29512Orientation.signs box29512_14_gram135_run0 0 0 0 8 (176214689946537) false = box29512_14_gram135_left := by decide +kernel

private def box29512_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram135_run0 0 0 0 8 (176214689946537) true).map Grid.toRows)
private def box29512_14_gram135_right : Option (Grid 12) := box29512_14_gram135_rightRows.map Grid.ofRows
private theorem box29512_14_gram135_right_eq : splitChild? row29512Orientation.signs box29512_14_gram135_run0 0 0 0 8 (176214689946537) true = box29512_14_gram135_right := by decide +kernel

private def box29512_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram135_left.bind (run row29512Orientation.signs 32 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a1657684b0726481a651a14064876187b27661a57681a651a04161a5a165a6536381a651a740a340a140a130632061877184a0847682a08287213280874083408140))).map Grid.toRows)
private def box29512_14_gram136_run0 : Option (Grid 12) := box29512_14_gram136_run0Rows.map Grid.ofRows
private theorem box29512_14_gram136_run0_eq : (box29512_14_gram135_left.bind (run row29512Orientation.signs 32 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a1657684b0726481a651a14064876187b27661a57681a651a04161a5a165a6536381a651a740a340a140a130632061877184a0847682a08287213280874083408140)) = box29512_14_gram136_run0 := by decide +kernel

private def box29512_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram136_run0.bind (run row29512Orientation.signs 32 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a165))).map Grid.toRows)
private def box29512_14_gram136_run32 : Option (Grid 12) := box29512_14_gram136_run32Rows.map Grid.ofRows
private theorem box29512_14_gram136_run32_eq : (box29512_14_gram136_run0.bind (run row29512Orientation.signs 32 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a165)) = box29512_14_gram136_run32 := by decide +kernel

private def box29512_14_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram136_run32.bind (run row29512Orientation.signs 32 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba76))).map Grid.toRows)
private def box29512_14_gram136_run64 : Option (Grid 12) := box29512_14_gram136_run64Rows.map Grid.ofRows
private theorem box29512_14_gram136_run64_eq : (box29512_14_gram136_run32.bind (run row29512Orientation.signs 32 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba76)) = box29512_14_gram136_run64 := by decide +kernel

private def box29512_14_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram136_run64.bind (run row29512Orientation.signs 14 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a4))).map Grid.toRows)
private def box29512_14_gram136_run96 : Option (Grid 12) := box29512_14_gram136_run96Rows.map Grid.ofRows
private theorem box29512_14_gram136_run96_eq : (box29512_14_gram136_run64.bind (run row29512Orientation.signs 14 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a4)) = box29512_14_gram136_run96 := by decide +kernel

private theorem box29512_14_gram136_run : box29512_14_gram135_left.bind (run row29512Orientation.signs 110 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a1657684b0726481a651a14064876187b27661a57681a651a04161a5a165a6536381a651a740a340a140a130632061877184a0847682a08287213280874083408140) = box29512_14_gram136_run96 :=
  run_from_eq row29512Orientation.signs 32 78 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a1657684b0726481a651a14064876187b27661a57681a651a04161a5a165a6536381a651a740a340a140a130632061877184a0847682a08287213280874083408140 box29512_14_gram136_run0_eq (run_from_eq row29512Orientation.signs 32 46 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a165 box29512_14_gram136_run32_eq (run_from_eq row29512Orientation.signs 32 14 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba76 box29512_14_gram136_run64_eq (box29512_14_gram136_run96_eq)))

def box29512_14_gram136 : Tree 12 := .close 110 0x817661a576847184867287b1b8916481a651a140b19761a5b16581a497b1b581b8718561a651a041a140b197b165a16597b1b8919781b581b1986187b1a6ba7661a5b16581a47684b8916481b8718561a651a041b5a685a6b1a6ba7661a5b165a165a651a1406187b5a6ba7661a5a16581a476846481a651a041ba7064876187b0a661a5a16581a4768460846481a651ba70a140a041618761a5a1657684b0726481a651a14064876187b27661a57681a651a04161a5a165a6536381a651a740a340a140a130632061877184a0847682a08287213280874083408140
private theorem box29512_14_gram136_checked : box29512_14_gram136.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram136_run (by decide +kernel)

private def box29512_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram135_right.bind (run row29512Orientation.signs 6 0xa1876187a784648287408140))).map Grid.toRows)
private def box29512_14_gram137_run0 : Option (Grid 12) := box29512_14_gram137_run0Rows.map Grid.ofRows
private theorem box29512_14_gram137_run0_eq : (box29512_14_gram135_right.bind (run row29512Orientation.signs 6 0xa1876187a784648287408140)) = box29512_14_gram137_run0 := by decide +kernel

private theorem box29512_14_gram137_run : box29512_14_gram135_right.bind (run row29512Orientation.signs 6 0xa1876187a784648287408140) = box29512_14_gram137_run0 :=
  box29512_14_gram137_run0_eq

private def box29512_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram137_run0 0 0 4 8 (-90842788956266) false).map Grid.toRows)
private def box29512_14_gram137_left : Option (Grid 12) := box29512_14_gram137_leftRows.map Grid.ofRows
private theorem box29512_14_gram137_left_eq : splitChild? row29512Orientation.signs box29512_14_gram137_run0 0 0 4 8 (-90842788956266) false = box29512_14_gram137_left := by decide +kernel

private def box29512_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram137_run0 0 0 4 8 (-90842788956266) true).map Grid.toRows)
private def box29512_14_gram137_right : Option (Grid 12) := box29512_14_gram137_rightRows.map Grid.ofRows
private theorem box29512_14_gram137_right_eq : splitChild? row29512Orientation.signs box29512_14_gram137_run0 0 0 4 8 (-90842788956266) true = box29512_14_gram137_right := by decide +kernel

private def box29512_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram137_left.bind (run row29512Orientation.signs 7 0x7684648161a5a65161a5a1848140))).map Grid.toRows)
private def box29512_14_gram138_run0 : Option (Grid 12) := box29512_14_gram138_run0Rows.map Grid.ofRows
private theorem box29512_14_gram138_run0_eq : (box29512_14_gram137_left.bind (run row29512Orientation.signs 7 0x7684648161a5a65161a5a1848140)) = box29512_14_gram138_run0 := by decide +kernel

private theorem box29512_14_gram138_run : box29512_14_gram137_left.bind (run row29512Orientation.signs 7 0x7684648161a5a65161a5a1848140) = box29512_14_gram138_run0 :=
  box29512_14_gram138_run0_eq

private def box29512_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram138_run0 0 0 0 8 (181733811912532) false).map Grid.toRows)
private def box29512_14_gram138_left : Option (Grid 12) := box29512_14_gram138_leftRows.map Grid.ofRows
private theorem box29512_14_gram138_left_eq : splitChild? row29512Orientation.signs box29512_14_gram138_run0 0 0 0 8 (181733811912532) false = box29512_14_gram138_left := by decide +kernel

private def box29512_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram138_run0 0 0 0 8 (181733811912532) true).map Grid.toRows)
private def box29512_14_gram138_right : Option (Grid 12) := box29512_14_gram138_rightRows.map Grid.ofRows
private theorem box29512_14_gram138_right_eq : splitChild? row29512Orientation.signs box29512_14_gram138_run0 0 0 0 8 (181733811912532) true = box29512_14_gram138_right := by decide +kernel

private def box29512_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram138_left.bind (run row29512Orientation.signs 6 0xa165a6846184647286424280))).map Grid.toRows)
private def box29512_14_gram139_run0 : Option (Grid 12) := box29512_14_gram139_run0Rows.map Grid.ofRows
private theorem box29512_14_gram139_run0_eq : (box29512_14_gram138_left.bind (run row29512Orientation.signs 6 0xa165a6846184647286424280)) = box29512_14_gram139_run0 := by decide +kernel

private theorem box29512_14_gram139_run : box29512_14_gram138_left.bind (run row29512Orientation.signs 6 0xa165a6846184647286424280) = box29512_14_gram139_run0 :=
  box29512_14_gram139_run0_eq

def box29512_14_gram139 : Tree 12 := .close 6 0xa165a6846184647286424280
private theorem box29512_14_gram139_checked : box29512_14_gram139.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram138_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram139_run (by decide +kernel)

private def box29512_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram138_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram140_run0 : Option (Grid 12) := box29512_14_gram140_run0Rows.map Grid.ofRows
private theorem box29512_14_gram140_run0_eq : (box29512_14_gram138_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_14_gram140_run0 := by decide +kernel

private theorem box29512_14_gram140_run : box29512_14_gram138_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_14_gram140_run0 :=
  box29512_14_gram140_run0_eq

def box29512_14_gram140 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_14_gram140_checked : box29512_14_gram140.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram138_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram140_run (by decide +kernel)

def box29512_14_gram138 : Tree 12 := .split 7 0x7684648161a5a65161a5a1848140 0 8 (181733811912532) box29512_14_gram139 box29512_14_gram140
private theorem box29512_14_gram138_checked : box29512_14_gram138.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram137_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram138_run box29512_14_gram138_left_eq box29512_14_gram138_right_eq box29512_14_gram139_checked box29512_14_gram140_checked

private def box29512_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram137_right.bind (run row29512Orientation.signs 15 0xa65161a5a65161a57684a65161a5a1846184647276816481428087408140))).map Grid.toRows)
private def box29512_14_gram141_run0 : Option (Grid 12) := box29512_14_gram141_run0Rows.map Grid.ofRows
private theorem box29512_14_gram141_run0_eq : (box29512_14_gram137_right.bind (run row29512Orientation.signs 15 0xa65161a5a65161a57684a65161a5a1846184647276816481428087408140)) = box29512_14_gram141_run0 := by decide +kernel

private theorem box29512_14_gram141_run : box29512_14_gram137_right.bind (run row29512Orientation.signs 15 0xa65161a5a65161a57684a65161a5a1846184647276816481428087408140) = box29512_14_gram141_run0 :=
  box29512_14_gram141_run0_eq

private def box29512_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram141_run0 0 0 0 8 (181733811912532) false).map Grid.toRows)
private def box29512_14_gram141_left : Option (Grid 12) := box29512_14_gram141_leftRows.map Grid.ofRows
private theorem box29512_14_gram141_left_eq : splitChild? row29512Orientation.signs box29512_14_gram141_run0 0 0 0 8 (181733811912532) false = box29512_14_gram141_left := by decide +kernel

private def box29512_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram141_run0 0 0 0 8 (181733811912532) true).map Grid.toRows)
private def box29512_14_gram141_right : Option (Grid 12) := box29512_14_gram141_rightRows.map Grid.ofRows
private theorem box29512_14_gram141_right_eq : splitChild? row29512Orientation.signs box29512_14_gram141_run0 0 0 0 8 (181733811912532) true = box29512_14_gram141_right := by decide +kernel

private def box29512_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram141_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_14_gram142_run0 : Option (Grid 12) := box29512_14_gram142_run0Rows.map Grid.ofRows
private theorem box29512_14_gram142_run0_eq : (box29512_14_gram141_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_14_gram142_run0 := by decide +kernel

private theorem box29512_14_gram142_run : box29512_14_gram141_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_14_gram142_run0 :=
  box29512_14_gram142_run0_eq

def box29512_14_gram142 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_14_gram142_checked : box29512_14_gram142.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram141_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram142_run (by decide +kernel)

private def box29512_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram141_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a18464728642648142808140))).map Grid.toRows)
private def box29512_14_gram143_run0 : Option (Grid 12) := box29512_14_gram143_run0Rows.map Grid.ofRows
private theorem box29512_14_gram143_run0_eq : (box29512_14_gram141_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a18464728642648142808140)) = box29512_14_gram143_run0 := by decide +kernel

private theorem box29512_14_gram143_run : box29512_14_gram141_right.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a18464728642648142808140) = box29512_14_gram143_run0 :=
  box29512_14_gram143_run0_eq

def box29512_14_gram143 : Tree 12 := .close 12 0xa165a68461848642648161a5a18464728642648142808140
private theorem box29512_14_gram143_checked : box29512_14_gram143.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram141_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram143_run (by decide +kernel)

def box29512_14_gram141 : Tree 12 := .split 15 0xa65161a5a65161a57684a65161a5a1846184647276816481428087408140 0 8 (181733811912532) box29512_14_gram142 box29512_14_gram143
private theorem box29512_14_gram141_checked : box29512_14_gram141.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram137_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram141_run box29512_14_gram141_left_eq box29512_14_gram141_right_eq box29512_14_gram142_checked box29512_14_gram143_checked

def box29512_14_gram137 : Tree 12 := .split 6 0xa1876187a784648287408140 4 8 (-90842788956266) box29512_14_gram138 box29512_14_gram141
private theorem box29512_14_gram137_checked : box29512_14_gram137.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram135_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram137_run box29512_14_gram137_left_eq box29512_14_gram137_right_eq box29512_14_gram138_checked box29512_14_gram141_checked

def box29512_14_gram135 : Tree 12 := .split 3 0xa28487424280 0 8 (176214689946537) box29512_14_gram136 box29512_14_gram137
private theorem box29512_14_gram135_checked : box29512_14_gram135.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram134_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram135_run box29512_14_gram135_left_eq box29512_14_gram135_right_eq box29512_14_gram136_checked box29512_14_gram137_checked

private def box29512_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram134_right.bind (run row29512Orientation.signs 14 0x6487768161a5a184a187a685a7847184a0828740a284874242808140))).map Grid.toRows)
private def box29512_14_gram144_run0 : Option (Grid 12) := box29512_14_gram144_run0Rows.map Grid.ofRows
private theorem box29512_14_gram144_run0_eq : (box29512_14_gram134_right.bind (run row29512Orientation.signs 14 0x6487768161a5a184a187a685a7847184a0828740a284874242808140)) = box29512_14_gram144_run0 := by decide +kernel

private theorem box29512_14_gram144_run : box29512_14_gram134_right.bind (run row29512Orientation.signs 14 0x6487768161a5a184a187a685a7847184a0828740a284874242808140) = box29512_14_gram144_run0 :=
  box29512_14_gram144_run0_eq

private def box29512_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram144_run0 0 0 0 8 (176214689946537) false).map Grid.toRows)
private def box29512_14_gram144_left : Option (Grid 12) := box29512_14_gram144_leftRows.map Grid.ofRows
private theorem box29512_14_gram144_left_eq : splitChild? row29512Orientation.signs box29512_14_gram144_run0 0 0 0 8 (176214689946537) false = box29512_14_gram144_left := by decide +kernel

private def box29512_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram144_run0 0 0 0 8 (176214689946537) true).map Grid.toRows)
private def box29512_14_gram144_right : Option (Grid 12) := box29512_14_gram144_rightRows.map Grid.ofRows
private theorem box29512_14_gram144_right_eq : splitChild? row29512Orientation.signs box29512_14_gram144_run0 0 0 0 8 (176214689946537) true = box29512_14_gram144_right := by decide +kernel

private def box29512_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram144_left.bind (run row29512Orientation.signs 32 0x41a8817661a5a16581a47681a651a140618761a5a16571847681a651a0418721a140618761a5a165a6847684a184718461842184a08464818721428087408140))).map Grid.toRows)
private def box29512_14_gram145_run0 : Option (Grid 12) := box29512_14_gram145_run0Rows.map Grid.ofRows
private theorem box29512_14_gram145_run0_eq : (box29512_14_gram144_left.bind (run row29512Orientation.signs 32 0x41a8817661a5a16581a47681a651a140618761a5a16571847681a651a0418721a140618761a5a165a6847684a184718461842184a08464818721428087408140)) = box29512_14_gram145_run0 := by decide +kernel

private theorem box29512_14_gram145_run : box29512_14_gram144_left.bind (run row29512Orientation.signs 32 0x41a8817661a5a16581a47681a651a140618761a5a16571847681a651a0418721a140618761a5a165a6847684a184718461842184a08464818721428087408140) = box29512_14_gram145_run0 :=
  box29512_14_gram145_run0_eq

def box29512_14_gram145 : Tree 12 := .close 32 0x41a8817661a5a16581a47681a651a140618761a5a16571847681a651a0418721a140618761a5a165a6847684a184718461842184a08464818721428087408140
private theorem box29512_14_gram145_checked : box29512_14_gram145.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram144_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram145_run (by decide +kernel)

private def box29512_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram144_right.bind (run row29512Orientation.signs 12 0x61a5a6516487618761a5a1657681a6516187a18471848140))).map Grid.toRows)
private def box29512_14_gram146_run0 : Option (Grid 12) := box29512_14_gram146_run0Rows.map Grid.ofRows
private theorem box29512_14_gram146_run0_eq : (box29512_14_gram144_right.bind (run row29512Orientation.signs 12 0x61a5a6516487618761a5a1657681a6516187a18471848140)) = box29512_14_gram146_run0 := by decide +kernel

private theorem box29512_14_gram146_run : box29512_14_gram144_right.bind (run row29512Orientation.signs 12 0x61a5a6516487618761a5a1657681a6516187a18471848140) = box29512_14_gram146_run0 :=
  box29512_14_gram146_run0_eq

private def box29512_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram146_run0 0 0 4 8 (-79558347738528) false).map Grid.toRows)
private def box29512_14_gram146_left : Option (Grid 12) := box29512_14_gram146_leftRows.map Grid.ofRows
private theorem box29512_14_gram146_left_eq : splitChild? row29512Orientation.signs box29512_14_gram146_run0 0 0 4 8 (-79558347738528) false = box29512_14_gram146_left := by decide +kernel

private def box29512_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram146_run0 0 0 4 8 (-79558347738528) true).map Grid.toRows)
private def box29512_14_gram146_right : Option (Grid 12) := box29512_14_gram146_rightRows.map Grid.ofRows
private theorem box29512_14_gram146_right_eq : splitChild? row29512Orientation.signs box29512_14_gram146_run0 0 0 4 8 (-79558347738528) true = box29512_14_gram146_right := by decide +kernel

private def box29512_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram146_left.bind (run row29512Orientation.signs 32 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b1657684968164818561a65196b76487618797b6b586b18661a5a165768454a39781968194816481b8718561a65196b76487618761a5a6847684a184718491839781648183408140))).map Grid.toRows)
private def box29512_14_gram147_run0 : Option (Grid 12) := box29512_14_gram147_run0Rows.map Grid.ofRows
private theorem box29512_14_gram147_run0_eq : (box29512_14_gram146_left.bind (run row29512Orientation.signs 32 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b1657684968164818561a65196b76487618797b6b586b18661a5a165768454a39781968194816481b8718561a65196b76487618761a5a6847684a184718491839781648183408140)) = box29512_14_gram147_run0 := by decide +kernel

private def box29512_14_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram147_run0.bind (run row29512Orientation.signs 32 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b165768496816481))).map Grid.toRows)
private def box29512_14_gram147_run32 : Option (Grid 12) := box29512_14_gram147_run32Rows.map Grid.ofRows
private theorem box29512_14_gram147_run32_eq : (box29512_14_gram147_run0.bind (run row29512Orientation.signs 32 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b165768496816481)) = box29512_14_gram147_run32 := by decide +kernel

private def box29512_14_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram147_run32.bind (run row29512Orientation.signs 1 0x7682))).map Grid.toRows)
private def box29512_14_gram147_run64 : Option (Grid 12) := box29512_14_gram147_run64Rows.map Grid.ofRows
private theorem box29512_14_gram147_run64_eq : (box29512_14_gram147_run32.bind (run row29512Orientation.signs 1 0x7682)) = box29512_14_gram147_run64 := by decide +kernel

private theorem box29512_14_gram147_run : box29512_14_gram146_left.bind (run row29512Orientation.signs 65 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b1657684968164818561a65196b76487618797b6b586b18661a5a165768454a39781968194816481b8718561a65196b76487618761a5a6847684a184718491839781648183408140) = box29512_14_gram147_run64 :=
  run_from_eq row29512Orientation.signs 32 33 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b1657684968164818561a65196b76487618797b6b586b18661a5a165768454a39781968194816481b8718561a65196b76487618761a5a6847684a184718491839781648183408140 box29512_14_gram147_run0_eq (run_from_eq row29512Orientation.signs 32 1 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b165768496816481 box29512_14_gram147_run32_eq (box29512_14_gram147_run64_eq))

def box29512_14_gram147 : Tree 12 := .close 65 0x768287b186b1b891b19797b6b165768471848791b58196b7b19797b6b1657684b584b18454a1b8919681648196b7b4976487618797b685a661a5b1657684968164818561a65196b76487618797b6b586b18661a5a165768454a39781968194816481b8718561a65196b76487618761a5a6847684a184718491839781648183408140
private theorem box29512_14_gram147_checked : box29512_14_gram147.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram146_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram147_run (by decide +kernel)

private def box29512_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram146_right.bind (run row29512Orientation.signs 32 0x91b7b17661a5b16576846481a651b52176b996b7b1976487618797b6b186b27661a5b165a16576849781968164815261a65196b764876187b58661a5a6847684a1847184218491839781648185614280874083408140))).map Grid.toRows)
private def box29512_14_gram148_run0 : Option (Grid 12) := box29512_14_gram148_run0Rows.map Grid.ofRows
private theorem box29512_14_gram148_run0_eq : (box29512_14_gram146_right.bind (run row29512Orientation.signs 32 0x91b7b17661a5b16576846481a651b52176b996b7b1976487618797b6b186b27661a5b165a16576849781968164815261a65196b764876187b58661a5a6847684a1847184218491839781648185614280874083408140)) = box29512_14_gram148_run0 := by decide +kernel

private def box29512_14_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram148_run0.bind (run row29512Orientation.signs 11 0x91b7b17661a5b16576846481a651b52176b996b7b197))).map Grid.toRows)
private def box29512_14_gram148_run32 : Option (Grid 12) := box29512_14_gram148_run32Rows.map Grid.ofRows
private theorem box29512_14_gram148_run32_eq : (box29512_14_gram148_run0.bind (run row29512Orientation.signs 11 0x91b7b17661a5b16576846481a651b52176b996b7b197)) = box29512_14_gram148_run32 := by decide +kernel

private theorem box29512_14_gram148_run : box29512_14_gram146_right.bind (run row29512Orientation.signs 43 0x91b7b17661a5b16576846481a651b52176b996b7b1976487618797b6b186b27661a5b165a16576849781968164815261a65196b764876187b58661a5a6847684a1847184218491839781648185614280874083408140) = box29512_14_gram148_run32 :=
  run_from_eq row29512Orientation.signs 32 11 0x91b7b17661a5b16576846481a651b52176b996b7b1976487618797b6b186b27661a5b165a16576849781968164815261a65196b764876187b58661a5a6847684a1847184218491839781648185614280874083408140 box29512_14_gram148_run0_eq (box29512_14_gram148_run32_eq)

def box29512_14_gram148 : Tree 12 := .close 43 0x91b7b17661a5b16576846481a651b52176b996b7b1976487618797b6b186b27661a5b165a16576849781968164815261a65196b764876187b58661a5a6847684a1847184218491839781648185614280874083408140
private theorem box29512_14_gram148_checked : box29512_14_gram148.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram146_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram148_run (by decide +kernel)

def box29512_14_gram146 : Tree 12 := .split 12 0x61a5a6516487618761a5a1657681a6516187a18471848140 4 8 (-79558347738528) box29512_14_gram147 box29512_14_gram148
private theorem box29512_14_gram146_checked : box29512_14_gram146.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram144_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram146_run box29512_14_gram146_left_eq box29512_14_gram146_right_eq box29512_14_gram147_checked box29512_14_gram148_checked

def box29512_14_gram144 : Tree 12 := .split 14 0x6487768161a5a184a187a685a7847184a0828740a284874242808140 0 8 (176214689946537) box29512_14_gram145 box29512_14_gram146
private theorem box29512_14_gram144_checked : box29512_14_gram144.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram134_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram144_run box29512_14_gram144_left_eq box29512_14_gram144_right_eq box29512_14_gram145_checked box29512_14_gram146_checked

def box29512_14_gram134 : Tree 12 := .split 1 0x8130 4 8 (-85200568347397) box29512_14_gram135 box29512_14_gram144
theorem box29512_14_gram134_checked : box29512_14_gram134.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram133_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram134_run box29512_14_gram134_left_eq box29512_14_gram134_right_eq box29512_14_gram135_checked box29512_14_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
