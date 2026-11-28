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
private theorem box29512_12_gram66_run : box29512_12_gram65_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram65_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram65_left

private def box29512_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram65_left 0 0 0 8 (186348308375781) false).map Grid.toRows)
private def box29512_12_gram66_left : Option (Grid 12) := box29512_12_gram66_leftRows.map Grid.ofRows
private theorem box29512_12_gram66_left_eq : splitChild? row29512Orientation.signs box29512_12_gram65_left 0 0 0 8 (186348308375781) false = box29512_12_gram66_left := by decide +kernel

private def box29512_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram65_left 0 0 0 8 (186348308375781) true).map Grid.toRows)
private def box29512_12_gram66_right : Option (Grid 12) := box29512_12_gram66_rightRows.map Grid.ofRows
private theorem box29512_12_gram66_right_eq : splitChild? row29512Orientation.signs box29512_12_gram65_left 0 0 0 8 (186348308375781) true = box29512_12_gram66_right := by decide +kernel

private theorem box29512_12_gram67_run : box29512_12_gram66_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram66_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram66_left

private def box29512_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram66_left 0 0 4 8 (-106214206428788) false).map Grid.toRows)
private def box29512_12_gram67_left : Option (Grid 12) := box29512_12_gram67_leftRows.map Grid.ofRows
private theorem box29512_12_gram67_left_eq : splitChild? row29512Orientation.signs box29512_12_gram66_left 0 0 4 8 (-106214206428788) false = box29512_12_gram67_left := by decide +kernel

private def box29512_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram66_left 0 0 4 8 (-106214206428788) true).map Grid.toRows)
private def box29512_12_gram67_right : Option (Grid 12) := box29512_12_gram67_rightRows.map Grid.ofRows
private theorem box29512_12_gram67_right_eq : splitChild? row29512Orientation.signs box29512_12_gram66_left 0 0 4 8 (-106214206428788) true = box29512_12_gram67_right := by decide +kernel

private def box29512_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram67_left.bind (run row29512Orientation.signs 2 0x87918140))).map Grid.toRows)
private def box29512_12_gram68_run0 : Option (Grid 12) := box29512_12_gram68_run0Rows.map Grid.ofRows
private theorem box29512_12_gram68_run0_eq : (box29512_12_gram67_left.bind (run row29512Orientation.signs 2 0x87918140)) = box29512_12_gram68_run0 := by decide +kernel

private theorem box29512_12_gram68_run : box29512_12_gram67_left.bind (run row29512Orientation.signs 2 0x87918140) = box29512_12_gram68_run0 :=
  box29512_12_gram68_run0_eq

private def box29512_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram68_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box29512_12_gram68_left : Option (Grid 12) := box29512_12_gram68_leftRows.map Grid.ofRows
private theorem box29512_12_gram68_left_eq : splitChild? row29512Orientation.signs box29512_12_gram68_run0 0 0 0 8 (175227187599351) false = box29512_12_gram68_left := by decide +kernel

private def box29512_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram68_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box29512_12_gram68_right : Option (Grid 12) := box29512_12_gram68_rightRows.map Grid.ofRows
private theorem box29512_12_gram68_right_eq : splitChild? row29512Orientation.signs box29512_12_gram68_run0 0 0 0 8 (175227187599351) true = box29512_12_gram68_right := by decide +kernel

private def box29512_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram68_left.bind (run row29512Orientation.signs 11 0x768161a5a685a1846420a187a7844280874081408130))).map Grid.toRows)
private def box29512_12_gram69_run0 : Option (Grid 12) := box29512_12_gram69_run0Rows.map Grid.ofRows
private theorem box29512_12_gram69_run0_eq : (box29512_12_gram68_left.bind (run row29512Orientation.signs 11 0x768161a5a685a1846420a187a7844280874081408130)) = box29512_12_gram69_run0 := by decide +kernel

private theorem box29512_12_gram69_run : box29512_12_gram68_left.bind (run row29512Orientation.signs 11 0x768161a5a685a1846420a187a7844280874081408130) = box29512_12_gram69_run0 :=
  box29512_12_gram69_run0_eq

private def box29512_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram69_run0 0 0 4 8 (-111901781067669) false).map Grid.toRows)
private def box29512_12_gram69_left : Option (Grid 12) := box29512_12_gram69_leftRows.map Grid.ofRows
private theorem box29512_12_gram69_left_eq : splitChild? row29512Orientation.signs box29512_12_gram69_run0 0 0 4 8 (-111901781067669) false = box29512_12_gram69_left := by decide +kernel

private def box29512_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram69_run0 0 0 4 8 (-111901781067669) true).map Grid.toRows)
private def box29512_12_gram69_right : Option (Grid 12) := box29512_12_gram69_rightRows.map Grid.ofRows
private theorem box29512_12_gram69_right_eq : splitChild? row29512Orientation.signs box29512_12_gram69_run0 0 0 4 8 (-111901781067669) true = box29512_12_gram69_right := by decide +kernel

private def box29512_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram69_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_12_gram70_run0 : Option (Grid 12) := box29512_12_gram70_run0Rows.map Grid.ofRows
private theorem box29512_12_gram70_run0_eq : (box29512_12_gram69_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_12_gram70_run0 := by decide +kernel

private theorem box29512_12_gram70_run : box29512_12_gram69_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_12_gram70_run0 :=
  box29512_12_gram70_run0_eq

def box29512_12_gram70 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_12_gram70_checked : box29512_12_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram70_run (by decide +kernel)

private def box29512_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram69_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_12_gram71_run0 : Option (Grid 12) := box29512_12_gram71_run0Rows.map Grid.ofRows
private theorem box29512_12_gram71_run0_eq : (box29512_12_gram69_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_12_gram71_run0 := by decide +kernel

private theorem box29512_12_gram71_run : box29512_12_gram69_right.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_12_gram71_run0 :=
  box29512_12_gram71_run0_eq

def box29512_12_gram71 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_12_gram71_checked : box29512_12_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram71_run (by decide +kernel)

def box29512_12_gram69 : Tree 12 := .split 11 0x768161a5a685a1846420a187a7844280874081408130 4 8 (-111901781067669) box29512_12_gram70 box29512_12_gram71
private theorem box29512_12_gram69_checked : box29512_12_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram69_run box29512_12_gram69_left_eq box29512_12_gram69_right_eq box29512_12_gram70_checked box29512_12_gram71_checked

private def box29512_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram68_right.bind (run row29512Orientation.signs 21 0xa65161a5a6516184647276816481a140618761a5a685a184a084a0746420a187a7848742428081408130))).map Grid.toRows)
private def box29512_12_gram72_run0 : Option (Grid 12) := box29512_12_gram72_run0Rows.map Grid.ofRows
private theorem box29512_12_gram72_run0_eq : (box29512_12_gram68_right.bind (run row29512Orientation.signs 21 0xa65161a5a6516184647276816481a140618761a5a685a184a084a0746420a187a7848742428081408130)) = box29512_12_gram72_run0 := by decide +kernel

private theorem box29512_12_gram72_run : box29512_12_gram68_right.bind (run row29512Orientation.signs 21 0xa65161a5a6516184647276816481a140618761a5a685a184a084a0746420a187a7848742428081408130) = box29512_12_gram72_run0 :=
  box29512_12_gram72_run0_eq

private def box29512_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram72_run0 0 0 4 8 (-111901781067669) false).map Grid.toRows)
private def box29512_12_gram72_left : Option (Grid 12) := box29512_12_gram72_leftRows.map Grid.ofRows
private theorem box29512_12_gram72_left_eq : splitChild? row29512Orientation.signs box29512_12_gram72_run0 0 0 4 8 (-111901781067669) false = box29512_12_gram72_left := by decide +kernel

private def box29512_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram72_run0 0 0 4 8 (-111901781067669) true).map Grid.toRows)
private def box29512_12_gram72_right : Option (Grid 12) := box29512_12_gram72_rightRows.map Grid.ofRows
private theorem box29512_12_gram72_right_eq : splitChild? row29512Orientation.signs box29512_12_gram72_run0 0 0 4 8 (-111901781067669) true = box29512_12_gram72_right := by decide +kernel

private def box29512_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram72_left.bind (run row29512Orientation.signs 32 0x70646043708276816481638186718761874163a7718661a5a165a6847684608486426481a65161a5a6846481a65161a5a1847184618464724280874083408140))).map Grid.toRows)
private def box29512_12_gram73_run0 : Option (Grid 12) := box29512_12_gram73_run0Rows.map Grid.ofRows
private theorem box29512_12_gram73_run0_eq : (box29512_12_gram72_left.bind (run row29512Orientation.signs 32 0x70646043708276816481638186718761874163a7718661a5a165a6847684608486426481a65161a5a6846481a65161a5a1847184618464724280874083408140)) = box29512_12_gram73_run0 := by decide +kernel

private theorem box29512_12_gram73_run : box29512_12_gram72_left.bind (run row29512Orientation.signs 32 0x70646043708276816481638186718761874163a7718661a5a165a6847684608486426481a65161a5a6846481a65161a5a1847184618464724280874083408140) = box29512_12_gram73_run0 :=
  box29512_12_gram73_run0_eq

def box29512_12_gram73 : Tree 12 := .close 32 0x70646043708276816481638186718761874163a7718661a5a165a6847684608486426481a65161a5a6846481a65161a5a1847184618464724280874083408140
private theorem box29512_12_gram73_checked : box29512_12_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram73_run (by decide +kernel)

private theorem box29512_12_gram74_run : box29512_12_gram72_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram72_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram72_right

private def box29512_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram72_right 0 0 0 8 (180787747987566) false).map Grid.toRows)
private def box29512_12_gram74_left : Option (Grid 12) := box29512_12_gram74_leftRows.map Grid.ofRows
private theorem box29512_12_gram74_left_eq : splitChild? row29512Orientation.signs box29512_12_gram72_right 0 0 0 8 (180787747987566) false = box29512_12_gram74_left := by decide +kernel

private def box29512_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram72_right 0 0 0 8 (180787747987566) true).map Grid.toRows)
private def box29512_12_gram74_right : Option (Grid 12) := box29512_12_gram74_rightRows.map Grid.ofRows
private theorem box29512_12_gram74_right_eq : splitChild? row29512Orientation.signs box29512_12_gram72_right 0 0 0 8 (180787747987566) true = box29512_12_gram74_right := by decide +kernel

private def box29512_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram74_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_12_gram75_run0 : Option (Grid 12) := box29512_12_gram75_run0Rows.map Grid.ofRows
private theorem box29512_12_gram75_run0_eq : (box29512_12_gram74_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_12_gram75_run0 := by decide +kernel

private theorem box29512_12_gram75_run : box29512_12_gram74_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_12_gram75_run0 :=
  box29512_12_gram75_run0_eq

def box29512_12_gram75 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_12_gram75_checked : box29512_12_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram75_run (by decide +kernel)

private def box29512_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram74_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_12_gram76_run0 : Option (Grid 12) := box29512_12_gram76_run0Rows.map Grid.ofRows
private theorem box29512_12_gram76_run0_eq : (box29512_12_gram74_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_12_gram76_run0 := by decide +kernel

private theorem box29512_12_gram76_run : box29512_12_gram74_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_12_gram76_run0 :=
  box29512_12_gram76_run0_eq

def box29512_12_gram76 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_12_gram76_checked : box29512_12_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram76_run (by decide +kernel)

def box29512_12_gram74 : Tree 12 := .split 0 0x0 0 8 (180787747987566) box29512_12_gram75 box29512_12_gram76
private theorem box29512_12_gram74_checked : box29512_12_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram72_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram74_run box29512_12_gram74_left_eq box29512_12_gram74_right_eq box29512_12_gram75_checked box29512_12_gram76_checked

def box29512_12_gram72 : Tree 12 := .split 21 0xa65161a5a6516184647276816481a140618761a5a685a184a084a0746420a187a7848742428081408130 4 8 (-111901781067669) box29512_12_gram73 box29512_12_gram74
private theorem box29512_12_gram72_checked : box29512_12_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram72_run box29512_12_gram72_left_eq box29512_12_gram72_right_eq box29512_12_gram73_checked box29512_12_gram74_checked

def box29512_12_gram68 : Tree 12 := .split 2 0x87918140 0 8 (175227187599351) box29512_12_gram69 box29512_12_gram72
private theorem box29512_12_gram68_checked : box29512_12_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram68_run box29512_12_gram68_left_eq box29512_12_gram68_right_eq box29512_12_gram69_checked box29512_12_gram72_checked

private def box29512_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram67_right.bind (run row29512Orientation.signs 3 0xa28487424280))).map Grid.toRows)
private def box29512_12_gram77_run0 : Option (Grid 12) := box29512_12_gram77_run0Rows.map Grid.ofRows
private theorem box29512_12_gram77_run0_eq : (box29512_12_gram67_right.bind (run row29512Orientation.signs 3 0xa28487424280)) = box29512_12_gram77_run0 := by decide +kernel

private theorem box29512_12_gram77_run : box29512_12_gram67_right.bind (run row29512Orientation.signs 3 0xa28487424280) = box29512_12_gram77_run0 :=
  box29512_12_gram77_run0_eq

private def box29512_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram77_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box29512_12_gram77_left : Option (Grid 12) := box29512_12_gram77_leftRows.map Grid.ofRows
private theorem box29512_12_gram77_left_eq : splitChild? row29512Orientation.signs box29512_12_gram77_run0 0 0 0 8 (175227187599351) false = box29512_12_gram77_left := by decide +kernel

private def box29512_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram77_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box29512_12_gram77_right : Option (Grid 12) := box29512_12_gram77_rightRows.map Grid.ofRows
private theorem box29512_12_gram77_right_eq : splitChild? row29512Orientation.signs box29512_12_gram77_run0 0 0 0 8 (175227187599351) true = box29512_12_gram77_right := by decide +kernel

private def box29512_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram77_left.bind (run row29512Orientation.signs 32 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586b186b27661a5a165768464818561a651618761a57681a651a14061a5a651a041a140a1876187a7847184a084a082647276818721428032808740834081408130))).map Grid.toRows)
private def box29512_12_gram78_run0 : Option (Grid 12) := box29512_12_gram78_run0Rows.map Grid.ofRows
private theorem box29512_12_gram78_run0_eq : (box29512_12_gram77_left.bind (run row29512Orientation.signs 32 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586b186b27661a5a165768464818561a651618761a57681a651a14061a5a651a041a140a1876187a7847184a084a082647276818721428032808740834081408130)) = box29512_12_gram78_run0 := by decide +kernel

private def box29512_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram78_run0.bind (run row29512Orientation.signs 32 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586))).map Grid.toRows)
private def box29512_12_gram78_run32 : Option (Grid 12) := box29512_12_gram78_run32Rows.map Grid.ofRows
private theorem box29512_12_gram78_run32_eq : (box29512_12_gram78_run0.bind (run row29512Orientation.signs 32 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586)) = box29512_12_gram78_run32 := by decide +kernel

private def box29512_12_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram78_run32.bind (run row29512Orientation.signs 32 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651))).map Grid.toRows)
private def box29512_12_gram78_run64 : Option (Grid 12) := box29512_12_gram78_run64Rows.map Grid.ofRows
private theorem box29512_12_gram78_run64_eq : (box29512_12_gram78_run32.bind (run row29512Orientation.signs 32 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651)) = box29512_12_gram78_run64 := by decide +kernel

private def box29512_12_gram78_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram78_run64.bind (run row29512Orientation.signs 9 0x876464818671876161a57184863287b1b891))).map Grid.toRows)
private def box29512_12_gram78_run96 : Option (Grid 12) := box29512_12_gram78_run96Rows.map Grid.ofRows
private theorem box29512_12_gram78_run96_eq : (box29512_12_gram78_run64.bind (run row29512Orientation.signs 9 0x876464818671876161a57184863287b1b891)) = box29512_12_gram78_run96 := by decide +kernel

private theorem box29512_12_gram78_run : box29512_12_gram77_left.bind (run row29512Orientation.signs 105 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586b186b27661a5a165768464818561a651618761a57681a651a14061a5a651a041a140a1876187a7847184a084a082647276818721428032808740834081408130) = box29512_12_gram78_run96 :=
  run_from_eq row29512Orientation.signs 32 73 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586b186b27661a5a165768464818561a651618761a57681a651a14061a5a651a041a140a1876187a7847184a084a082647276818721428032808740834081408130 box29512_12_gram78_run0_eq (run_from_eq row29512Orientation.signs 32 41 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586 box29512_12_gram78_run32_eq (run_from_eq row29512Orientation.signs 32 9 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651 box29512_12_gram78_run64_eq (box29512_12_gram78_run96_eq)))

def box29512_12_gram78 : Tree 12 := .close 105 0x876464818671876161a57184863287b1b8916381a140b19861a5b165b871a65163a76187b5a6b1a6ba7661a5b165a16581a4768464816381a651a041a1406187b5a67186ba7661a5a16581a476846481a651a041ba70a740a340a1406187b0a661a5a16581a476846084b8916481a651a041ba70a740a140618761a5b165a16581a47684b864b0726481a651a0416187b586b186b27661a5a165768464818561a651618761a57681a651a14061a5a651a041a140a1876187a7847184a084a082647276818721428032808740834081408130
private theorem box29512_12_gram78_checked : box29512_12_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram78_run (by decide +kernel)

private def box29512_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram77_right.bind (run row29512Orientation.signs 8 0x6420a1876187a7848742428081408130))).map Grid.toRows)
private def box29512_12_gram79_run0 : Option (Grid 12) := box29512_12_gram79_run0Rows.map Grid.ofRows
private theorem box29512_12_gram79_run0_eq : (box29512_12_gram77_right.bind (run row29512Orientation.signs 8 0x6420a1876187a7848742428081408130)) = box29512_12_gram79_run0 := by decide +kernel

private theorem box29512_12_gram79_run : box29512_12_gram77_right.bind (run row29512Orientation.signs 8 0x6420a1876187a7848742428081408130) = box29512_12_gram79_run0 :=
  box29512_12_gram79_run0_eq

private def box29512_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram79_run0 0 0 4 8 (-100526631789908) false).map Grid.toRows)
private def box29512_12_gram79_left : Option (Grid 12) := box29512_12_gram79_leftRows.map Grid.ofRows
private theorem box29512_12_gram79_left_eq : splitChild? row29512Orientation.signs box29512_12_gram79_run0 0 0 4 8 (-100526631789908) false = box29512_12_gram79_left := by decide +kernel

private def box29512_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram79_run0 0 0 4 8 (-100526631789908) true).map Grid.toRows)
private def box29512_12_gram79_right : Option (Grid 12) := box29512_12_gram79_rightRows.map Grid.ofRows
private theorem box29512_12_gram79_right_eq : splitChild? row29512Orientation.signs box29512_12_gram79_run0 0 0 4 8 (-100526631789908) true = box29512_12_gram79_right := by decide +kernel

private def box29512_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram79_left.bind (run row29512Orientation.signs 4 0x7684648161a5a184))).map Grid.toRows)
private def box29512_12_gram80_run0 : Option (Grid 12) := box29512_12_gram80_run0Rows.map Grid.ofRows
private theorem box29512_12_gram80_run0_eq : (box29512_12_gram79_left.bind (run row29512Orientation.signs 4 0x7684648161a5a184)) = box29512_12_gram80_run0 := by decide +kernel

private theorem box29512_12_gram80_run : box29512_12_gram79_left.bind (run row29512Orientation.signs 4 0x7684648161a5a184) = box29512_12_gram80_run0 :=
  box29512_12_gram80_run0_eq

private def box29512_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram80_run0 0 0 0 8 (180787747987566) false).map Grid.toRows)
private def box29512_12_gram80_left : Option (Grid 12) := box29512_12_gram80_leftRows.map Grid.ofRows
private theorem box29512_12_gram80_left_eq : splitChild? row29512Orientation.signs box29512_12_gram80_run0 0 0 0 8 (180787747987566) false = box29512_12_gram80_left := by decide +kernel

private def box29512_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram80_run0 0 0 0 8 (180787747987566) true).map Grid.toRows)
private def box29512_12_gram80_right : Option (Grid 12) := box29512_12_gram80_rightRows.map Grid.ofRows
private theorem box29512_12_gram80_right_eq : splitChild? row29512Orientation.signs box29512_12_gram80_run0 0 0 0 8 (180787747987566) true = box29512_12_gram80_right := by decide +kernel

private def box29512_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram80_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_12_gram81_run0 : Option (Grid 12) := box29512_12_gram81_run0Rows.map Grid.ofRows
private theorem box29512_12_gram81_run0_eq : (box29512_12_gram80_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_12_gram81_run0 := by decide +kernel

private theorem box29512_12_gram81_run : box29512_12_gram80_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_12_gram81_run0 :=
  box29512_12_gram81_run0_eq

def box29512_12_gram81 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_12_gram81_checked : box29512_12_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram81_run (by decide +kernel)

private def box29512_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram80_right.bind (run row29512Orientation.signs 6 0xa165a6846184647242808140))).map Grid.toRows)
private def box29512_12_gram82_run0 : Option (Grid 12) := box29512_12_gram82_run0Rows.map Grid.ofRows
private theorem box29512_12_gram82_run0_eq : (box29512_12_gram80_right.bind (run row29512Orientation.signs 6 0xa165a6846184647242808140)) = box29512_12_gram82_run0 := by decide +kernel

private theorem box29512_12_gram82_run : box29512_12_gram80_right.bind (run row29512Orientation.signs 6 0xa165a6846184647242808140) = box29512_12_gram82_run0 :=
  box29512_12_gram82_run0_eq

def box29512_12_gram82 : Tree 12 := .close 6 0xa165a6846184647242808140
private theorem box29512_12_gram82_checked : box29512_12_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram82_run (by decide +kernel)

def box29512_12_gram80 : Tree 12 := .split 4 0x7684648161a5a184 0 8 (180787747987566) box29512_12_gram81 box29512_12_gram82
private theorem box29512_12_gram80_checked : box29512_12_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram80_run box29512_12_gram80_left_eq box29512_12_gram80_right_eq box29512_12_gram81_checked box29512_12_gram82_checked

private def box29512_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram79_right.bind (run row29512Orientation.signs 5 0x7684648161a5a651a184))).map Grid.toRows)
private def box29512_12_gram83_run0 : Option (Grid 12) := box29512_12_gram83_run0Rows.map Grid.ofRows
private theorem box29512_12_gram83_run0_eq : (box29512_12_gram79_right.bind (run row29512Orientation.signs 5 0x7684648161a5a651a184)) = box29512_12_gram83_run0 := by decide +kernel

private theorem box29512_12_gram83_run : box29512_12_gram79_right.bind (run row29512Orientation.signs 5 0x7684648161a5a651a184) = box29512_12_gram83_run0 :=
  box29512_12_gram83_run0_eq

private def box29512_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram83_run0 0 0 0 8 (180787747987566) false).map Grid.toRows)
private def box29512_12_gram83_left : Option (Grid 12) := box29512_12_gram83_leftRows.map Grid.ofRows
private theorem box29512_12_gram83_left_eq : splitChild? row29512Orientation.signs box29512_12_gram83_run0 0 0 0 8 (180787747987566) false = box29512_12_gram83_left := by decide +kernel

private def box29512_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram83_run0 0 0 0 8 (180787747987566) true).map Grid.toRows)
private def box29512_12_gram83_right : Option (Grid 12) := box29512_12_gram83_rightRows.map Grid.ofRows
private theorem box29512_12_gram83_right_eq : splitChild? row29512Orientation.signs box29512_12_gram83_run0 0 0 0 8 (180787747987566) true = box29512_12_gram83_right := by decide +kernel

private def box29512_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram83_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_12_gram84_run0 : Option (Grid 12) := box29512_12_gram84_run0Rows.map Grid.ofRows
private theorem box29512_12_gram84_run0_eq : (box29512_12_gram83_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_12_gram84_run0 := by decide +kernel

private theorem box29512_12_gram84_run : box29512_12_gram83_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_12_gram84_run0 :=
  box29512_12_gram84_run0_eq

def box29512_12_gram84 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_12_gram84_checked : box29512_12_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram84_run (by decide +kernel)

private def box29512_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram83_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_12_gram85_run0 : Option (Grid 12) := box29512_12_gram85_run0Rows.map Grid.ofRows
private theorem box29512_12_gram85_run0_eq : (box29512_12_gram83_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_12_gram85_run0 := by decide +kernel

private theorem box29512_12_gram85_run : box29512_12_gram83_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_12_gram85_run0 :=
  box29512_12_gram85_run0_eq

def box29512_12_gram85 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_12_gram85_checked : box29512_12_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram85_run (by decide +kernel)

def box29512_12_gram83 : Tree 12 := .split 5 0x7684648161a5a651a184 0 8 (180787747987566) box29512_12_gram84 box29512_12_gram85
private theorem box29512_12_gram83_checked : box29512_12_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram79_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram83_run box29512_12_gram83_left_eq box29512_12_gram83_right_eq box29512_12_gram84_checked box29512_12_gram85_checked

def box29512_12_gram79 : Tree 12 := .split 8 0x6420a1876187a7848742428081408130 4 8 (-100526631789908) box29512_12_gram80 box29512_12_gram83
private theorem box29512_12_gram79_checked : box29512_12_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram77_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram79_run box29512_12_gram79_left_eq box29512_12_gram79_right_eq box29512_12_gram80_checked box29512_12_gram83_checked

def box29512_12_gram77 : Tree 12 := .split 3 0xa28487424280 0 8 (175227187599351) box29512_12_gram78 box29512_12_gram79
private theorem box29512_12_gram77_checked : box29512_12_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram77_run box29512_12_gram77_left_eq box29512_12_gram77_right_eq box29512_12_gram78_checked box29512_12_gram79_checked

def box29512_12_gram67 : Tree 12 := .split 0 0x0 4 8 (-106214206428788) box29512_12_gram68 box29512_12_gram77
private theorem box29512_12_gram67_checked : box29512_12_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram67_run box29512_12_gram67_left_eq box29512_12_gram67_right_eq box29512_12_gram68_checked box29512_12_gram77_checked

private def box29512_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram66_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_12_gram86_run0 : Option (Grid 12) := box29512_12_gram86_run0Rows.map Grid.ofRows
private theorem box29512_12_gram86_run0_eq : (box29512_12_gram66_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_12_gram86_run0 := by decide +kernel

private theorem box29512_12_gram86_run : box29512_12_gram66_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_12_gram86_run0 :=
  box29512_12_gram86_run0_eq

private def box29512_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram86_run0 0 0 4 8 (-106214206428788) false).map Grid.toRows)
private def box29512_12_gram86_left : Option (Grid 12) := box29512_12_gram86_leftRows.map Grid.ofRows
private theorem box29512_12_gram86_left_eq : splitChild? row29512Orientation.signs box29512_12_gram86_run0 0 0 4 8 (-106214206428788) false = box29512_12_gram86_left := by decide +kernel

private def box29512_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram86_run0 0 0 4 8 (-106214206428788) true).map Grid.toRows)
private def box29512_12_gram86_right : Option (Grid 12) := box29512_12_gram86_rightRows.map Grid.ofRows
private theorem box29512_12_gram86_right_eq : splitChild? row29512Orientation.signs box29512_12_gram86_run0 0 0 4 8 (-106214206428788) true = box29512_12_gram86_right := by decide +kernel

private def box29512_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram86_left.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_12_gram87_run0 : Option (Grid 12) := box29512_12_gram87_run0Rows.map Grid.ofRows
private theorem box29512_12_gram87_run0_eq : (box29512_12_gram86_left.bind (run row29512Orientation.signs 1 0xa284)) = box29512_12_gram87_run0 := by decide +kernel

private theorem box29512_12_gram87_run : box29512_12_gram86_left.bind (run row29512Orientation.signs 1 0xa284) = box29512_12_gram87_run0 :=
  box29512_12_gram87_run0_eq

private def box29512_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram87_run0 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram87_left : Option (Grid 12) := box29512_12_gram87_leftRows.map Grid.ofRows
private theorem box29512_12_gram87_left_eq : splitChild? row29512Orientation.signs box29512_12_gram87_run0 0 0 0 8 (197469429152210) false = box29512_12_gram87_left := by decide +kernel

private def box29512_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram87_run0 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram87_right : Option (Grid 12) := box29512_12_gram87_rightRows.map Grid.ofRows
private theorem box29512_12_gram87_right_eq : splitChild? row29512Orientation.signs box29512_12_gram87_run0 0 0 0 8 (197469429152210) true = box29512_12_gram87_right := by decide +kernel

private def box29512_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram87_left.bind (run row29512Orientation.signs 10 0x61a5a184a1322130a28487424280328083408130))).map Grid.toRows)
private def box29512_12_gram88_run0 : Option (Grid 12) := box29512_12_gram88_run0Rows.map Grid.ofRows
private theorem box29512_12_gram88_run0_eq : (box29512_12_gram87_left.bind (run row29512Orientation.signs 10 0x61a5a184a1322130a28487424280328083408130)) = box29512_12_gram88_run0 := by decide +kernel

private theorem box29512_12_gram88_run : box29512_12_gram87_left.bind (run row29512Orientation.signs 10 0x61a5a184a1322130a28487424280328083408130) = box29512_12_gram88_run0 :=
  box29512_12_gram88_run0_eq

private def box29512_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram88_run0 0 0 4 8 (-111901781067669) false).map Grid.toRows)
private def box29512_12_gram88_left : Option (Grid 12) := box29512_12_gram88_leftRows.map Grid.ofRows
private theorem box29512_12_gram88_left_eq : splitChild? row29512Orientation.signs box29512_12_gram88_run0 0 0 4 8 (-111901781067669) false = box29512_12_gram88_left := by decide +kernel

private def box29512_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram88_run0 0 0 4 8 (-111901781067669) true).map Grid.toRows)
private def box29512_12_gram88_right : Option (Grid 12) := box29512_12_gram88_rightRows.map Grid.ofRows
private theorem box29512_12_gram88_right_eq : splitChild? row29512Orientation.signs box29512_12_gram88_run0 0 0 4 8 (-111901781067669) true = box29512_12_gram88_right := by decide +kernel

private def box29512_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram88_left.bind (run row29512Orientation.signs 15 0x6184648786728740708276818740714061a5a685a1847082647287408140))).map Grid.toRows)
private def box29512_12_gram89_run0 : Option (Grid 12) := box29512_12_gram89_run0Rows.map Grid.ofRows
private theorem box29512_12_gram89_run0_eq : (box29512_12_gram88_left.bind (run row29512Orientation.signs 15 0x6184648786728740708276818740714061a5a685a1847082647287408140)) = box29512_12_gram89_run0 := by decide +kernel

private theorem box29512_12_gram89_run : box29512_12_gram88_left.bind (run row29512Orientation.signs 15 0x6184648786728740708276818740714061a5a685a1847082647287408140) = box29512_12_gram89_run0 :=
  box29512_12_gram89_run0_eq

private def box29512_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram89_run0 0 0 0 8 (191908868763995) false).map Grid.toRows)
private def box29512_12_gram89_left : Option (Grid 12) := box29512_12_gram89_leftRows.map Grid.ofRows
private theorem box29512_12_gram89_left_eq : splitChild? row29512Orientation.signs box29512_12_gram89_run0 0 0 0 8 (191908868763995) false = box29512_12_gram89_left := by decide +kernel

private def box29512_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram89_run0 0 0 0 8 (191908868763995) true).map Grid.toRows)
private def box29512_12_gram89_right : Option (Grid 12) := box29512_12_gram89_rightRows.map Grid.ofRows
private theorem box29512_12_gram89_right_eq : splitChild? row29512Orientation.signs box29512_12_gram89_run0 0 0 0 8 (191908868763995) true = box29512_12_gram89_right := by decide +kernel

private def box29512_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram89_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_12_gram90_run0 : Option (Grid 12) := box29512_12_gram90_run0Rows.map Grid.ofRows
private theorem box29512_12_gram90_run0_eq : (box29512_12_gram89_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_12_gram90_run0 := by decide +kernel

private theorem box29512_12_gram90_run : box29512_12_gram89_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_12_gram90_run0 :=
  box29512_12_gram90_run0_eq

def box29512_12_gram90 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_12_gram90_checked : box29512_12_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram90_run (by decide +kernel)

private def box29512_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram89_right.bind (run row29512Orientation.signs 9 0xa165a6846184867264726481428087408140))).map Grid.toRows)
private def box29512_12_gram91_run0 : Option (Grid 12) := box29512_12_gram91_run0Rows.map Grid.ofRows
private theorem box29512_12_gram91_run0_eq : (box29512_12_gram89_right.bind (run row29512Orientation.signs 9 0xa165a6846184867264726481428087408140)) = box29512_12_gram91_run0 := by decide +kernel

private theorem box29512_12_gram91_run : box29512_12_gram89_right.bind (run row29512Orientation.signs 9 0xa165a6846184867264726481428087408140) = box29512_12_gram91_run0 :=
  box29512_12_gram91_run0_eq

def box29512_12_gram91 : Tree 12 := .close 9 0xa165a6846184867264726481428087408140
private theorem box29512_12_gram91_checked : box29512_12_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram91_run (by decide +kernel)

def box29512_12_gram89 : Tree 12 := .split 15 0x6184648786728740708276818740714061a5a685a1847082647287408140 0 8 (191908868763995) box29512_12_gram90 box29512_12_gram91
private theorem box29512_12_gram89_checked : box29512_12_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram88_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram89_run box29512_12_gram89_left_eq box29512_12_gram89_right_eq box29512_12_gram90_checked box29512_12_gram91_checked

private def box29512_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram88_right.bind (run row29512Orientation.signs 10 0x61a5a65161a5a184618464727681428087408140))).map Grid.toRows)
private def box29512_12_gram92_run0 : Option (Grid 12) := box29512_12_gram92_run0Rows.map Grid.ofRows
private theorem box29512_12_gram92_run0_eq : (box29512_12_gram88_right.bind (run row29512Orientation.signs 10 0x61a5a65161a5a184618464727681428087408140)) = box29512_12_gram92_run0 := by decide +kernel

private theorem box29512_12_gram92_run : box29512_12_gram88_right.bind (run row29512Orientation.signs 10 0x61a5a65161a5a184618464727681428087408140) = box29512_12_gram92_run0 :=
  box29512_12_gram92_run0_eq

private def box29512_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram92_run0 0 0 0 8 (191908868763995) false).map Grid.toRows)
private def box29512_12_gram92_left : Option (Grid 12) := box29512_12_gram92_leftRows.map Grid.ofRows
private theorem box29512_12_gram92_left_eq : splitChild? row29512Orientation.signs box29512_12_gram92_run0 0 0 0 8 (191908868763995) false = box29512_12_gram92_left := by decide +kernel

private def box29512_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram92_run0 0 0 0 8 (191908868763995) true).map Grid.toRows)
private def box29512_12_gram92_right : Option (Grid 12) := box29512_12_gram92_rightRows.map Grid.ofRows
private theorem box29512_12_gram92_right_eq : splitChild? row29512Orientation.signs box29512_12_gram92_run0 0 0 0 8 (191908868763995) true = box29512_12_gram92_right := by decide +kernel

private def box29512_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram92_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_12_gram93_run0 : Option (Grid 12) := box29512_12_gram93_run0Rows.map Grid.ofRows
private theorem box29512_12_gram93_run0_eq : (box29512_12_gram92_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_12_gram93_run0 := by decide +kernel

private theorem box29512_12_gram93_run : box29512_12_gram92_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_12_gram93_run0 :=
  box29512_12_gram93_run0_eq

def box29512_12_gram93 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_12_gram93_checked : box29512_12_gram93.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram93_run (by decide +kernel)

private def box29512_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram92_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_12_gram94_run0 : Option (Grid 12) := box29512_12_gram94_run0Rows.map Grid.ofRows
private theorem box29512_12_gram94_run0_eq : (box29512_12_gram92_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_12_gram94_run0 := by decide +kernel

private theorem box29512_12_gram94_run : box29512_12_gram92_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_12_gram94_run0 :=
  box29512_12_gram94_run0_eq

def box29512_12_gram94 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_12_gram94_checked : box29512_12_gram94.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram92_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram94_run (by decide +kernel)

def box29512_12_gram92 : Tree 12 := .split 10 0x61a5a65161a5a184618464727681428087408140 0 8 (191908868763995) box29512_12_gram93 box29512_12_gram94
private theorem box29512_12_gram92_checked : box29512_12_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram92_run box29512_12_gram92_left_eq box29512_12_gram92_right_eq box29512_12_gram93_checked box29512_12_gram94_checked

def box29512_12_gram88 : Tree 12 := .split 10 0x61a5a184a1322130a28487424280328083408130 4 8 (-111901781067669) box29512_12_gram89 box29512_12_gram92
private theorem box29512_12_gram88_checked : box29512_12_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram88_run box29512_12_gram88_left_eq box29512_12_gram88_right_eq box29512_12_gram89_checked box29512_12_gram92_checked

private def box29512_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram87_right.bind (run row29512Orientation.signs 25 0x7082872171407082872171407082872161a587a4a740a084a041a685a184a1322130a2832183328087408340814081308320))).map Grid.toRows)
private def box29512_12_gram95_run0 : Option (Grid 12) := box29512_12_gram95_run0Rows.map Grid.ofRows
private theorem box29512_12_gram95_run0_eq : (box29512_12_gram87_right.bind (run row29512Orientation.signs 25 0x7082872171407082872171407082872161a587a4a740a084a041a685a184a1322130a2832183328087408340814081308320)) = box29512_12_gram95_run0 := by decide +kernel

private theorem box29512_12_gram95_run : box29512_12_gram87_right.bind (run row29512Orientation.signs 25 0x7082872171407082872171407082872161a587a4a740a084a041a685a184a1322130a2832183328087408340814081308320) = box29512_12_gram95_run0 :=
  box29512_12_gram95_run0_eq

private def box29512_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram95_run0 0 0 4 8 (-111901781067669) false).map Grid.toRows)
private def box29512_12_gram95_left : Option (Grid 12) := box29512_12_gram95_leftRows.map Grid.ofRows
private theorem box29512_12_gram95_left_eq : splitChild? row29512Orientation.signs box29512_12_gram95_run0 0 0 4 8 (-111901781067669) false = box29512_12_gram95_left := by decide +kernel

private def box29512_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram95_run0 0 0 4 8 (-111901781067669) true).map Grid.toRows)
private def box29512_12_gram95_right : Option (Grid 12) := box29512_12_gram95_rightRows.map Grid.ofRows
private theorem box29512_12_gram95_right_eq : splitChild? row29512Orientation.signs box29512_12_gram95_run0 0 0 4 8 (-111901781067669) true = box29512_12_gram95_right := by decide +kernel

private def box29512_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram95_left.bind (run row29512Orientation.signs 32 0x817661a5a165a68486726172768164818721714021303210648761a5a165a684218370828672617276816481872171402130321064878374708286726172768164818721734071402130321061a5a184218370828672768187218740834081407140))).map Grid.toRows)
private def box29512_12_gram96_run0 : Option (Grid 12) := box29512_12_gram96_run0Rows.map Grid.ofRows
private theorem box29512_12_gram96_run0_eq : (box29512_12_gram95_left.bind (run row29512Orientation.signs 32 0x817661a5a165a68486726172768164818721714021303210648761a5a165a684218370828672617276816481872171402130321064878374708286726172768164818721734071402130321061a5a184218370828672768187218740834081407140)) = box29512_12_gram96_run0 := by decide +kernel

private def box29512_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram96_run0.bind (run row29512Orientation.signs 17 0x817661a5a165a68486726172768164818721714021303210648761a5a165a6842183))).map Grid.toRows)
private def box29512_12_gram96_run32 : Option (Grid 12) := box29512_12_gram96_run32Rows.map Grid.ofRows
private theorem box29512_12_gram96_run32_eq : (box29512_12_gram96_run0.bind (run row29512Orientation.signs 17 0x817661a5a165a68486726172768164818721714021303210648761a5a165a6842183)) = box29512_12_gram96_run32 := by decide +kernel

private theorem box29512_12_gram96_run : box29512_12_gram95_left.bind (run row29512Orientation.signs 49 0x817661a5a165a68486726172768164818721714021303210648761a5a165a684218370828672617276816481872171402130321064878374708286726172768164818721734071402130321061a5a184218370828672768187218740834081407140) = box29512_12_gram96_run32 :=
  run_from_eq row29512Orientation.signs 32 17 0x817661a5a165a68486726172768164818721714021303210648761a5a165a684218370828672617276816481872171402130321064878374708286726172768164818721734071402130321061a5a184218370828672768187218740834081407140 box29512_12_gram96_run0_eq (box29512_12_gram96_run32_eq)

def box29512_12_gram96 : Tree 12 := .close 49 0x817661a5a165a68486726172768164818721714021303210648761a5a165a684218370828672617276816481872171402130321064878374708286726172768164818721734071402130321061a5a184218370828672768187218740834081407140
private theorem box29512_12_gram96_checked : box29512_12_gram96.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram96_run (by decide +kernel)

private def box29512_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram95_right.bind (run row29512Orientation.signs 18 0x6487867261728721714070827681872171402130321061a5a18421837082872181407140))).map Grid.toRows)
private def box29512_12_gram97_run0 : Option (Grid 12) := box29512_12_gram97_run0Rows.map Grid.ofRows
private theorem box29512_12_gram97_run0_eq : (box29512_12_gram95_right.bind (run row29512Orientation.signs 18 0x6487867261728721714070827681872171402130321061a5a18421837082872181407140)) = box29512_12_gram97_run0 := by decide +kernel

private theorem box29512_12_gram97_run : box29512_12_gram95_right.bind (run row29512Orientation.signs 18 0x6487867261728721714070827681872171402130321061a5a18421837082872181407140) = box29512_12_gram97_run0 :=
  box29512_12_gram97_run0_eq

private def box29512_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram97_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box29512_12_gram97_left : Option (Grid 12) := box29512_12_gram97_leftRows.map Grid.ofRows
private theorem box29512_12_gram97_left_eq : splitChild? row29512Orientation.signs box29512_12_gram97_run0 0 0 0 8 (203029989540425) false = box29512_12_gram97_left := by decide +kernel

private def box29512_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram97_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box29512_12_gram97_right : Option (Grid 12) := box29512_12_gram97_rightRows.map Grid.ofRows
private theorem box29512_12_gram97_right_eq : splitChild? row29512Orientation.signs box29512_12_gram97_run0 0 0 0 8 (203029989540425) true = box29512_12_gram97_right := by decide +kernel

private def box29512_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram97_left.bind (run row29512Orientation.signs 24 0x60747082768164818671876160416021213061a5a165a684a18461846084867264728742768164814280328087408140))).map Grid.toRows)
private def box29512_12_gram98_run0 : Option (Grid 12) := box29512_12_gram98_run0Rows.map Grid.ofRows
private theorem box29512_12_gram98_run0_eq : (box29512_12_gram97_left.bind (run row29512Orientation.signs 24 0x60747082768164818671876160416021213061a5a165a684a18461846084867264728742768164814280328087408140)) = box29512_12_gram98_run0 := by decide +kernel

private theorem box29512_12_gram98_run : box29512_12_gram97_left.bind (run row29512Orientation.signs 24 0x60747082768164818671876160416021213061a5a165a684a18461846084867264728742768164814280328087408140) = box29512_12_gram98_run0 :=
  box29512_12_gram98_run0_eq

def box29512_12_gram98 : Tree 12 := .close 24 0x60747082768164818671876160416021213061a5a165a684a18461846084867264728742768164814280328087408140
private theorem box29512_12_gram98_checked : box29512_12_gram98.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram97_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram98_run (by decide +kernel)

private def box29512_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram97_right.bind (run row29512Orientation.signs 26 0xa165a68486726472617276816481423187217140213061a5a6842183708286726472768164818721428032808740834081408320))).map Grid.toRows)
private def box29512_12_gram99_run0 : Option (Grid 12) := box29512_12_gram99_run0Rows.map Grid.ofRows
private theorem box29512_12_gram99_run0_eq : (box29512_12_gram97_right.bind (run row29512Orientation.signs 26 0xa165a68486726472617276816481423187217140213061a5a6842183708286726472768164818721428032808740834081408320)) = box29512_12_gram99_run0 := by decide +kernel

private theorem box29512_12_gram99_run : box29512_12_gram97_right.bind (run row29512Orientation.signs 26 0xa165a68486726472617276816481423187217140213061a5a6842183708286726472768164818721428032808740834081408320) = box29512_12_gram99_run0 :=
  box29512_12_gram99_run0_eq

def box29512_12_gram99 : Tree 12 := .close 26 0xa165a68486726472617276816481423187217140213061a5a6842183708286726472768164818721428032808740834081408320
private theorem box29512_12_gram99_checked : box29512_12_gram99.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram99_run (by decide +kernel)

def box29512_12_gram97 : Tree 12 := .split 18 0x6487867261728721714070827681872171402130321061a5a18421837082872181407140 0 8 (203029989540425) box29512_12_gram98 box29512_12_gram99
private theorem box29512_12_gram97_checked : box29512_12_gram97.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram97_run box29512_12_gram97_left_eq box29512_12_gram97_right_eq box29512_12_gram98_checked box29512_12_gram99_checked

def box29512_12_gram95 : Tree 12 := .split 25 0x7082872171407082872171407082872161a587a4a740a084a041a685a184a1322130a2832183328087408340814081308320 4 8 (-111901781067669) box29512_12_gram96 box29512_12_gram97
private theorem box29512_12_gram95_checked : box29512_12_gram95.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram87_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram95_run box29512_12_gram95_left_eq box29512_12_gram95_right_eq box29512_12_gram96_checked box29512_12_gram97_checked

def box29512_12_gram87 : Tree 12 := .split 1 0xa284 0 8 (197469429152210) box29512_12_gram88 box29512_12_gram95
private theorem box29512_12_gram87_checked : box29512_12_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram87_run box29512_12_gram87_left_eq box29512_12_gram87_right_eq box29512_12_gram88_checked box29512_12_gram95_checked

private theorem box29512_12_gram100_run : box29512_12_gram86_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram86_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram86_right

private def box29512_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram86_right 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram100_left : Option (Grid 12) := box29512_12_gram100_leftRows.map Grid.ofRows
private theorem box29512_12_gram100_left_eq : splitChild? row29512Orientation.signs box29512_12_gram86_right 0 0 0 8 (197469429152210) false = box29512_12_gram100_left := by decide +kernel

private def box29512_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram86_right 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram100_right : Option (Grid 12) := box29512_12_gram100_rightRows.map Grid.ofRows
private theorem box29512_12_gram100_right_eq : splitChild? row29512Orientation.signs box29512_12_gram86_right 0 0 0 8 (197469429152210) true = box29512_12_gram100_right := by decide +kernel

private def box29512_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram100_left.bind (run row29512Orientation.signs 7 0x6420a187a7848742428081408130))).map Grid.toRows)
private def box29512_12_gram101_run0 : Option (Grid 12) := box29512_12_gram101_run0Rows.map Grid.ofRows
private theorem box29512_12_gram101_run0_eq : (box29512_12_gram100_left.bind (run row29512Orientation.signs 7 0x6420a187a7848742428081408130)) = box29512_12_gram101_run0 := by decide +kernel

private theorem box29512_12_gram101_run : box29512_12_gram100_left.bind (run row29512Orientation.signs 7 0x6420a187a7848742428081408130) = box29512_12_gram101_run0 :=
  box29512_12_gram101_run0_eq

private def box29512_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram101_run0 0 0 4 8 (-100526631789908) false).map Grid.toRows)
private def box29512_12_gram101_left : Option (Grid 12) := box29512_12_gram101_leftRows.map Grid.ofRows
private theorem box29512_12_gram101_left_eq : splitChild? row29512Orientation.signs box29512_12_gram101_run0 0 0 4 8 (-100526631789908) false = box29512_12_gram101_left := by decide +kernel

private def box29512_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram101_run0 0 0 4 8 (-100526631789908) true).map Grid.toRows)
private def box29512_12_gram101_right : Option (Grid 12) := box29512_12_gram101_rightRows.map Grid.ofRows
private theorem box29512_12_gram101_right_eq : splitChild? row29512Orientation.signs box29512_12_gram101_run0 0 0 4 8 (-100526631789908) true = box29512_12_gram101_right := by decide +kernel

private def box29512_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram101_left.bind (run row29512Orientation.signs 10 0x61a5a65161a5a184618464727681428087408140))).map Grid.toRows)
private def box29512_12_gram102_run0 : Option (Grid 12) := box29512_12_gram102_run0Rows.map Grid.ofRows
private theorem box29512_12_gram102_run0_eq : (box29512_12_gram101_left.bind (run row29512Orientation.signs 10 0x61a5a65161a5a184618464727681428087408140)) = box29512_12_gram102_run0 := by decide +kernel

private theorem box29512_12_gram102_run : box29512_12_gram101_left.bind (run row29512Orientation.signs 10 0x61a5a65161a5a184618464727681428087408140) = box29512_12_gram102_run0 :=
  box29512_12_gram102_run0_eq

private def box29512_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram102_run0 0 0 0 8 (191908868763995) false).map Grid.toRows)
private def box29512_12_gram102_left : Option (Grid 12) := box29512_12_gram102_leftRows.map Grid.ofRows
private theorem box29512_12_gram102_left_eq : splitChild? row29512Orientation.signs box29512_12_gram102_run0 0 0 0 8 (191908868763995) false = box29512_12_gram102_left := by decide +kernel

private def box29512_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram102_run0 0 0 0 8 (191908868763995) true).map Grid.toRows)
private def box29512_12_gram102_right : Option (Grid 12) := box29512_12_gram102_rightRows.map Grid.ofRows
private theorem box29512_12_gram102_right_eq : splitChild? row29512Orientation.signs box29512_12_gram102_run0 0 0 0 8 (191908868763995) true = box29512_12_gram102_right := by decide +kernel

private def box29512_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram102_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_12_gram103_run0 : Option (Grid 12) := box29512_12_gram103_run0Rows.map Grid.ofRows
private theorem box29512_12_gram103_run0_eq : (box29512_12_gram102_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_12_gram103_run0 := by decide +kernel

private theorem box29512_12_gram103_run : box29512_12_gram102_left.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_12_gram103_run0 :=
  box29512_12_gram103_run0_eq

def box29512_12_gram103 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_12_gram103_checked : box29512_12_gram103.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram103_run (by decide +kernel)

private def box29512_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram102_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280))).map Grid.toRows)
private def box29512_12_gram104_run0 : Option (Grid 12) := box29512_12_gram104_run0Rows.map Grid.ofRows
private theorem box29512_12_gram104_run0_eq : (box29512_12_gram102_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280)) = box29512_12_gram104_run0 := by decide +kernel

private theorem box29512_12_gram104_run : box29512_12_gram102_right.bind (run row29512Orientation.signs 7 0xa165a68461846472864264814280) = box29512_12_gram104_run0 :=
  box29512_12_gram104_run0_eq

def box29512_12_gram104 : Tree 12 := .close 7 0xa165a68461846472864264814280
private theorem box29512_12_gram104_checked : box29512_12_gram104.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram104_run (by decide +kernel)

def box29512_12_gram102 : Tree 12 := .split 10 0x61a5a65161a5a184618464727681428087408140 0 8 (191908868763995) box29512_12_gram103 box29512_12_gram104
private theorem box29512_12_gram102_checked : box29512_12_gram102.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram101_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram102_run box29512_12_gram102_left_eq box29512_12_gram102_right_eq box29512_12_gram103_checked box29512_12_gram104_checked

private def box29512_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram101_right.bind (run row29512Orientation.signs 10 0x61a576846481a65161a5a1846184647276814280))).map Grid.toRows)
private def box29512_12_gram105_run0 : Option (Grid 12) := box29512_12_gram105_run0Rows.map Grid.ofRows
private theorem box29512_12_gram105_run0_eq : (box29512_12_gram101_right.bind (run row29512Orientation.signs 10 0x61a576846481a65161a5a1846184647276814280)) = box29512_12_gram105_run0 := by decide +kernel

private theorem box29512_12_gram105_run : box29512_12_gram101_right.bind (run row29512Orientation.signs 10 0x61a576846481a65161a5a1846184647276814280) = box29512_12_gram105_run0 :=
  box29512_12_gram105_run0_eq

private def box29512_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram105_run0 0 0 0 8 (191908868763995) false).map Grid.toRows)
private def box29512_12_gram105_left : Option (Grid 12) := box29512_12_gram105_leftRows.map Grid.ofRows
private theorem box29512_12_gram105_left_eq : splitChild? row29512Orientation.signs box29512_12_gram105_run0 0 0 0 8 (191908868763995) false = box29512_12_gram105_left := by decide +kernel

private def box29512_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram105_run0 0 0 0 8 (191908868763995) true).map Grid.toRows)
private def box29512_12_gram105_right : Option (Grid 12) := box29512_12_gram105_rightRows.map Grid.ofRows
private theorem box29512_12_gram105_right_eq : splitChild? row29512Orientation.signs box29512_12_gram105_run0 0 0 0 8 (191908868763995) true = box29512_12_gram105_right := by decide +kernel

private def box29512_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram105_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140))).map Grid.toRows)
private def box29512_12_gram106_run0 : Option (Grid 12) := box29512_12_gram106_run0Rows.map Grid.ofRows
private theorem box29512_12_gram106_run0_eq : (box29512_12_gram105_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140)) = box29512_12_gram106_run0 := by decide +kernel

private theorem box29512_12_gram106_run : box29512_12_gram105_left.bind (run row29512Orientation.signs 8 0xa165a684a18461846472648142808140) = box29512_12_gram106_run0 :=
  box29512_12_gram106_run0_eq

def box29512_12_gram106 : Tree 12 := .close 8 0xa165a684a18461846472648142808140
private theorem box29512_12_gram106_checked : box29512_12_gram106.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram106_run (by decide +kernel)

private def box29512_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram105_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_12_gram107_run0 : Option (Grid 12) := box29512_12_gram107_run0Rows.map Grid.ofRows
private theorem box29512_12_gram107_run0_eq : (box29512_12_gram105_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_12_gram107_run0 := by decide +kernel

private theorem box29512_12_gram107_run : box29512_12_gram105_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_12_gram107_run0 :=
  box29512_12_gram107_run0_eq

def box29512_12_gram107 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_12_gram107_checked : box29512_12_gram107.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram107_run (by decide +kernel)

def box29512_12_gram105 : Tree 12 := .split 10 0x61a576846481a65161a5a1846184647276814280 0 8 (191908868763995) box29512_12_gram106 box29512_12_gram107
private theorem box29512_12_gram105_checked : box29512_12_gram105.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram101_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram105_run box29512_12_gram105_left_eq box29512_12_gram105_right_eq box29512_12_gram106_checked box29512_12_gram107_checked

def box29512_12_gram101 : Tree 12 := .split 7 0x6420a187a7848742428081408130 4 8 (-100526631789908) box29512_12_gram102 box29512_12_gram105
private theorem box29512_12_gram101_checked : box29512_12_gram101.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram100_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram101_run box29512_12_gram101_left_eq box29512_12_gram101_right_eq box29512_12_gram102_checked box29512_12_gram105_checked

private def box29512_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram100_right.bind (run row29512Orientation.signs 15 0x64326381a04161a5a184a13221306320a284874242803280834081408130))).map Grid.toRows)
private def box29512_12_gram108_run0 : Option (Grid 12) := box29512_12_gram108_run0Rows.map Grid.ofRows
private theorem box29512_12_gram108_run0_eq : (box29512_12_gram100_right.bind (run row29512Orientation.signs 15 0x64326381a04161a5a184a13221306320a284874242803280834081408130)) = box29512_12_gram108_run0 := by decide +kernel

private theorem box29512_12_gram108_run : box29512_12_gram100_right.bind (run row29512Orientation.signs 15 0x64326381a04161a5a184a13221306320a284874242803280834081408130) = box29512_12_gram108_run0 :=
  box29512_12_gram108_run0_eq

private def box29512_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram108_run0 0 0 4 8 (-100526631789908) false).map Grid.toRows)
private def box29512_12_gram108_left : Option (Grid 12) := box29512_12_gram108_leftRows.map Grid.ofRows
private theorem box29512_12_gram108_left_eq : splitChild? row29512Orientation.signs box29512_12_gram108_run0 0 0 4 8 (-100526631789908) false = box29512_12_gram108_left := by decide +kernel

private def box29512_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram108_run0 0 0 4 8 (-100526631789908) true).map Grid.toRows)
private def box29512_12_gram108_right : Option (Grid 12) := box29512_12_gram108_rightRows.map Grid.ofRows
private theorem box29512_12_gram108_right_eq : splitChild? row29512Orientation.signs box29512_12_gram108_run0 0 0 4 8 (-100526631789908) true = box29512_12_gram108_right := by decide +kernel

private def box29512_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram108_left.bind (run row29512Orientation.signs 7 0x61a5a685a1846184647276818140))).map Grid.toRows)
private def box29512_12_gram109_run0 : Option (Grid 12) := box29512_12_gram109_run0Rows.map Grid.ofRows
private theorem box29512_12_gram109_run0_eq : (box29512_12_gram108_left.bind (run row29512Orientation.signs 7 0x61a5a685a1846184647276818140)) = box29512_12_gram109_run0 := by decide +kernel

private theorem box29512_12_gram109_run : box29512_12_gram108_left.bind (run row29512Orientation.signs 7 0x61a5a685a1846184647276818140) = box29512_12_gram109_run0 :=
  box29512_12_gram109_run0_eq

private def box29512_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram109_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box29512_12_gram109_left : Option (Grid 12) := box29512_12_gram109_leftRows.map Grid.ofRows
private theorem box29512_12_gram109_left_eq : splitChild? row29512Orientation.signs box29512_12_gram109_run0 0 0 0 8 (203029989540425) false = box29512_12_gram109_left := by decide +kernel

private def box29512_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram109_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box29512_12_gram109_right : Option (Grid 12) := box29512_12_gram109_rightRows.map Grid.ofRows
private theorem box29512_12_gram109_right_eq : splitChild? row29512Orientation.signs box29512_12_gram109_run0 0 0 0 8 (203029989540425) true = box29512_12_gram109_right := by decide +kernel

private def box29512_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram109_left.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184647286427681648142808140))).map Grid.toRows)
private def box29512_12_gram110_run0 : Option (Grid 12) := box29512_12_gram110_run0Rows.map Grid.ofRows
private theorem box29512_12_gram110_run0_eq : (box29512_12_gram109_left.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184647286427681648142808140)) = box29512_12_gram110_run0 := by decide +kernel

private theorem box29512_12_gram110_run : box29512_12_gram109_left.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184647286427681648142808140) = box29512_12_gram110_run0 :=
  box29512_12_gram110_run0_eq

def box29512_12_gram110 : Tree 12 := .close 14 0xa165a68461848642648161a5a684a184647286427681648142808140
private theorem box29512_12_gram110_checked : box29512_12_gram110.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram109_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram110_run (by decide +kernel)

private def box29512_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram109_right.bind (run row29512Orientation.signs 30 0xa165a6846184867464818671648761a5a67286728721a740714021307684a284a1846184a08421837082647287426481428032808740834081408320))).map Grid.toRows)
private def box29512_12_gram111_run0 : Option (Grid 12) := box29512_12_gram111_run0Rows.map Grid.ofRows
private theorem box29512_12_gram111_run0_eq : (box29512_12_gram109_right.bind (run row29512Orientation.signs 30 0xa165a6846184867464818671648761a5a67286728721a740714021307684a284a1846184a08421837082647287426481428032808740834081408320)) = box29512_12_gram111_run0 := by decide +kernel

private theorem box29512_12_gram111_run : box29512_12_gram109_right.bind (run row29512Orientation.signs 30 0xa165a6846184867464818671648761a5a67286728721a740714021307684a284a1846184a08421837082647287426481428032808740834081408320) = box29512_12_gram111_run0 :=
  box29512_12_gram111_run0_eq

def box29512_12_gram111 : Tree 12 := .close 30 0xa165a6846184867464818671648761a5a67286728721a740714021307684a284a1846184a08421837082647287426481428032808740834081408320
private theorem box29512_12_gram111_checked : box29512_12_gram111.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram109_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram111_run (by decide +kernel)

def box29512_12_gram109 : Tree 12 := .split 7 0x61a5a685a1846184647276818140 0 8 (203029989540425) box29512_12_gram110 box29512_12_gram111
private theorem box29512_12_gram109_checked : box29512_12_gram109.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram109_run box29512_12_gram109_left_eq box29512_12_gram109_right_eq box29512_12_gram110_checked box29512_12_gram111_checked

private def box29512_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram108_right.bind (run row29512Orientation.signs 10 0x61a5a68476846481a18461846472768187408140))).map Grid.toRows)
private def box29512_12_gram112_run0 : Option (Grid 12) := box29512_12_gram112_run0Rows.map Grid.ofRows
private theorem box29512_12_gram112_run0_eq : (box29512_12_gram108_right.bind (run row29512Orientation.signs 10 0x61a5a68476846481a18461846472768187408140)) = box29512_12_gram112_run0 := by decide +kernel

private theorem box29512_12_gram112_run : box29512_12_gram108_right.bind (run row29512Orientation.signs 10 0x61a5a68476846481a18461846472768187408140) = box29512_12_gram112_run0 :=
  box29512_12_gram112_run0_eq

private def box29512_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram112_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box29512_12_gram112_left : Option (Grid 12) := box29512_12_gram112_leftRows.map Grid.ofRows
private theorem box29512_12_gram112_left_eq : splitChild? row29512Orientation.signs box29512_12_gram112_run0 0 0 0 8 (203029989540425) false = box29512_12_gram112_left := by decide +kernel

private def box29512_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram112_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box29512_12_gram112_right : Option (Grid 12) := box29512_12_gram112_rightRows.map Grid.ofRows
private theorem box29512_12_gram112_right_eq : splitChild? row29512Orientation.signs box29512_12_gram112_run0 0 0 0 8 (203029989540425) true = box29512_12_gram112_right := by decide +kernel

private def box29512_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram112_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140))).map Grid.toRows)
private def box29512_12_gram113_run0 : Option (Grid 12) := box29512_12_gram113_run0Rows.map Grid.ofRows
private theorem box29512_12_gram113_run0_eq : (box29512_12_gram112_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140)) = box29512_12_gram113_run0 := by decide +kernel

private theorem box29512_12_gram113_run : box29512_12_gram112_left.bind (run row29512Orientation.signs 13 0xa165a68461848642648161a5a684a18464728642648142808140) = box29512_12_gram113_run0 :=
  box29512_12_gram113_run0_eq

def box29512_12_gram113 : Tree 12 := .close 13 0xa165a68461848642648161a5a684a18464728642648142808140
private theorem box29512_12_gram113_checked : box29512_12_gram113.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram112_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram113_run (by decide +kernel)

private def box29512_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram112_right.bind (run row29512Orientation.signs 15 0x86426481a65161a5618486426481a651a184618464728642648142808140))).map Grid.toRows)
private def box29512_12_gram114_run0 : Option (Grid 12) := box29512_12_gram114_run0Rows.map Grid.ofRows
private theorem box29512_12_gram114_run0_eq : (box29512_12_gram112_right.bind (run row29512Orientation.signs 15 0x86426481a65161a5618486426481a651a184618464728642648142808140)) = box29512_12_gram114_run0 := by decide +kernel

private theorem box29512_12_gram114_run : box29512_12_gram112_right.bind (run row29512Orientation.signs 15 0x86426481a65161a5618486426481a651a184618464728642648142808140) = box29512_12_gram114_run0 :=
  box29512_12_gram114_run0_eq

private def box29512_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram114_run0 0 0 4 8 (-97682844470468) false).map Grid.toRows)
private def box29512_12_gram114_left : Option (Grid 12) := box29512_12_gram114_leftRows.map Grid.ofRows
private theorem box29512_12_gram114_left_eq : splitChild? row29512Orientation.signs box29512_12_gram114_run0 0 0 4 8 (-97682844470468) false = box29512_12_gram114_left := by decide +kernel

private def box29512_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram114_run0 0 0 4 8 (-97682844470468) true).map Grid.toRows)
private def box29512_12_gram114_right : Option (Grid 12) := box29512_12_gram114_rightRows.map Grid.ofRows
private theorem box29512_12_gram114_right_eq : splitChild? row29512Orientation.signs box29512_12_gram114_run0 0 0 4 8 (-97682844470468) true = box29512_12_gram114_right := by decide +kernel

private def box29512_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram114_left.bind (run row29512Orientation.signs 10 0xa410a165a6846184a08464728642648142808140))).map Grid.toRows)
private def box29512_12_gram115_run0 : Option (Grid 12) := box29512_12_gram115_run0Rows.map Grid.ofRows
private theorem box29512_12_gram115_run0_eq : (box29512_12_gram114_left.bind (run row29512Orientation.signs 10 0xa410a165a6846184a08464728642648142808140)) = box29512_12_gram115_run0 := by decide +kernel

private theorem box29512_12_gram115_run : box29512_12_gram114_left.bind (run row29512Orientation.signs 10 0xa410a165a6846184a08464728642648142808140) = box29512_12_gram115_run0 :=
  box29512_12_gram115_run0_eq

def box29512_12_gram115 : Tree 12 := .close 10 0xa410a165a6846184a08464728642648142808140
private theorem box29512_12_gram115_checked : box29512_12_gram115.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram114_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram115_run (by decide +kernel)

private def box29512_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram114_right.bind (run row29512Orientation.signs 16 0x41a8817661a5a165a6847684a184718461846472874286426481428087408140))).map Grid.toRows)
private def box29512_12_gram116_run0 : Option (Grid 12) := box29512_12_gram116_run0Rows.map Grid.ofRows
private theorem box29512_12_gram116_run0_eq : (box29512_12_gram114_right.bind (run row29512Orientation.signs 16 0x41a8817661a5a165a6847684a184718461846472874286426481428087408140)) = box29512_12_gram116_run0 := by decide +kernel

private theorem box29512_12_gram116_run : box29512_12_gram114_right.bind (run row29512Orientation.signs 16 0x41a8817661a5a165a6847684a184718461846472874286426481428087408140) = box29512_12_gram116_run0 :=
  box29512_12_gram116_run0_eq

def box29512_12_gram116 : Tree 12 := .close 16 0x41a8817661a5a165a6847684a184718461846472874286426481428087408140
private theorem box29512_12_gram116_checked : box29512_12_gram116.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram116_run (by decide +kernel)

def box29512_12_gram114 : Tree 12 := .split 15 0x86426481a65161a5618486426481a651a184618464728642648142808140 4 8 (-97682844470468) box29512_12_gram115 box29512_12_gram116
private theorem box29512_12_gram114_checked : box29512_12_gram114.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram114_run box29512_12_gram114_left_eq box29512_12_gram114_right_eq box29512_12_gram115_checked box29512_12_gram116_checked

def box29512_12_gram112 : Tree 12 := .split 10 0x61a5a68476846481a18461846472768187408140 0 8 (203029989540425) box29512_12_gram113 box29512_12_gram114
private theorem box29512_12_gram112_checked : box29512_12_gram112.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram112_run box29512_12_gram112_left_eq box29512_12_gram112_right_eq box29512_12_gram113_checked box29512_12_gram114_checked

def box29512_12_gram108 : Tree 12 := .split 15 0x64326381a04161a5a184a13221306320a284874242803280834081408130 4 8 (-100526631789908) box29512_12_gram109 box29512_12_gram112
private theorem box29512_12_gram108_checked : box29512_12_gram108.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram100_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram108_run box29512_12_gram108_left_eq box29512_12_gram108_right_eq box29512_12_gram109_checked box29512_12_gram112_checked

def box29512_12_gram100 : Tree 12 := .split 0 0x0 0 8 (197469429152210) box29512_12_gram101 box29512_12_gram108
private theorem box29512_12_gram100_checked : box29512_12_gram100.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram100_run box29512_12_gram100_left_eq box29512_12_gram100_right_eq box29512_12_gram101_checked box29512_12_gram108_checked

def box29512_12_gram86 : Tree 12 := .split 1 0x8320 4 8 (-106214206428788) box29512_12_gram87 box29512_12_gram100
private theorem box29512_12_gram86_checked : box29512_12_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram86_run box29512_12_gram86_left_eq box29512_12_gram86_right_eq box29512_12_gram87_checked box29512_12_gram100_checked

def box29512_12_gram66 : Tree 12 := .split 0 0x0 0 8 (186348308375781) box29512_12_gram67 box29512_12_gram86
theorem box29512_12_gram66_checked : box29512_12_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram66_run box29512_12_gram66_left_eq box29512_12_gram66_right_eq box29512_12_gram67_checked box29512_12_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
