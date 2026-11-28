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
private theorem box29512_11_gram66_run : box29512_11_gram65_left.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram65_left :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram65_left

private def box29512_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram65_left 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box29512_11_gram66_left : Option (Grid 12) := box29512_11_gram66_leftRows.map Grid.ofRows
private theorem box29512_11_gram66_left_eq : splitChild? row29512Orientation.signs box29512_11_gram65_left 0 0 0 8 (185896485884338) false = box29512_11_gram66_left := by decide +kernel

private def box29512_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram65_left 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box29512_11_gram66_right : Option (Grid 12) := box29512_11_gram66_rightRows.map Grid.ofRows
private theorem box29512_11_gram66_right_eq : splitChild? row29512Orientation.signs box29512_11_gram65_left 0 0 0 8 (185896485884338) true = box29512_11_gram66_right := by decide +kernel

private def box29512_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram66_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_11_gram67_run0 : Option (Grid 12) := box29512_11_gram67_run0Rows.map Grid.ofRows
private theorem box29512_11_gram67_run0_eq : (box29512_11_gram66_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_11_gram67_run0 := by decide +kernel

private theorem box29512_11_gram67_run : box29512_11_gram66_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_11_gram67_run0 :=
  box29512_11_gram67_run0_eq

private def box29512_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram67_run0 0 0 4 8 (-105438220737365) false).map Grid.toRows)
private def box29512_11_gram67_left : Option (Grid 12) := box29512_11_gram67_leftRows.map Grid.ofRows
private theorem box29512_11_gram67_left_eq : splitChild? row29512Orientation.signs box29512_11_gram67_run0 0 0 4 8 (-105438220737365) false = box29512_11_gram67_left := by decide +kernel

private def box29512_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram67_run0 0 0 4 8 (-105438220737365) true).map Grid.toRows)
private def box29512_11_gram67_right : Option (Grid 12) := box29512_11_gram67_rightRows.map Grid.ofRows
private theorem box29512_11_gram67_right_eq : splitChild? row29512Orientation.signs box29512_11_gram67_run0 0 0 4 8 (-105438220737365) true = box29512_11_gram67_right := by decide +kernel

private def box29512_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram67_left.bind (run row29512Orientation.signs 8 0xa2832130a28487914280328083408140))).map Grid.toRows)
private def box29512_11_gram68_run0 : Option (Grid 12) := box29512_11_gram68_run0Rows.map Grid.ofRows
private theorem box29512_11_gram68_run0_eq : (box29512_11_gram67_left.bind (run row29512Orientation.signs 8 0xa2832130a28487914280328083408140)) = box29512_11_gram68_run0 := by decide +kernel

private theorem box29512_11_gram68_run : box29512_11_gram67_left.bind (run row29512Orientation.signs 8 0xa2832130a28487914280328083408140) = box29512_11_gram68_run0 :=
  box29512_11_gram68_run0_eq

private def box29512_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram68_run0 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box29512_11_gram68_left : Option (Grid 12) := box29512_11_gram68_leftRows.map Grid.ofRows
private theorem box29512_11_gram68_left_eq : splitChild? row29512Orientation.signs box29512_11_gram68_run0 0 0 0 8 (174734171815654) false = box29512_11_gram68_left := by decide +kernel

private def box29512_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram68_run0 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box29512_11_gram68_right : Option (Grid 12) := box29512_11_gram68_rightRows.map Grid.ofRows
private theorem box29512_11_gram68_right_eq : splitChild? row29512Orientation.signs box29512_11_gram68_run0 0 0 0 8 (174734171815654) true = box29512_11_gram68_right := by decide +kernel

private def box29512_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram68_left.bind (run row29512Orientation.signs 32 0xa165a684618486326481638163a761a563a46381a651a740a340a14061a56184a084647276816481a651a0416420618761a5a68581a4a184a132768142803280874083408140))).map Grid.toRows)
private def box29512_11_gram69_run0 : Option (Grid 12) := box29512_11_gram69_run0Rows.map Grid.ofRows
private theorem box29512_11_gram69_run0_eq : (box29512_11_gram68_left.bind (run row29512Orientation.signs 32 0xa165a684618486326481638163a761a563a46381a651a740a340a14061a56184a084647276816481a651a0416420618761a5a68581a4a184a132768142803280874083408140)) = box29512_11_gram69_run0 := by decide +kernel

private def box29512_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram69_run0.bind (run row29512Orientation.signs 3 0xa165a6846184))).map Grid.toRows)
private def box29512_11_gram69_run32 : Option (Grid 12) := box29512_11_gram69_run32Rows.map Grid.ofRows
private theorem box29512_11_gram69_run32_eq : (box29512_11_gram69_run0.bind (run row29512Orientation.signs 3 0xa165a6846184)) = box29512_11_gram69_run32 := by decide +kernel

private theorem box29512_11_gram69_run : box29512_11_gram68_left.bind (run row29512Orientation.signs 35 0xa165a684618486326481638163a761a563a46381a651a740a340a14061a56184a084647276816481a651a0416420618761a5a68581a4a184a132768142803280874083408140) = box29512_11_gram69_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0xa165a684618486326481638163a761a563a46381a651a740a340a14061a56184a084647276816481a651a0416420618761a5a68581a4a184a132768142803280874083408140 box29512_11_gram69_run0_eq (box29512_11_gram69_run32_eq)

def box29512_11_gram69 : Tree 12 := .close 35 0xa165a684618486326481638163a761a563a46381a651a740a340a14061a56184a084647276816481a651a0416420618761a5a68581a4a184a132768142803280874083408140
private theorem box29512_11_gram69_checked : box29512_11_gram69.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram69_run (by decide +kernel)

private def box29512_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram68_right.bind (run row29512Orientation.signs 17 0x61a5a6516184647276816481a0416420618761a5a685a1848742a132428032808140))).map Grid.toRows)
private def box29512_11_gram70_run0 : Option (Grid 12) := box29512_11_gram70_run0Rows.map Grid.ofRows
private theorem box29512_11_gram70_run0_eq : (box29512_11_gram68_right.bind (run row29512Orientation.signs 17 0x61a5a6516184647276816481a0416420618761a5a685a1848742a132428032808140)) = box29512_11_gram70_run0 := by decide +kernel

private theorem box29512_11_gram70_run : box29512_11_gram68_right.bind (run row29512Orientation.signs 17 0x61a5a6516184647276816481a0416420618761a5a685a1848742a132428032808140) = box29512_11_gram70_run0 :=
  box29512_11_gram70_run0_eq

private def box29512_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram70_run0 0 0 4 8 (-111148381475384) false).map Grid.toRows)
private def box29512_11_gram70_left : Option (Grid 12) := box29512_11_gram70_leftRows.map Grid.ofRows
private theorem box29512_11_gram70_left_eq : splitChild? row29512Orientation.signs box29512_11_gram70_run0 0 0 4 8 (-111148381475384) false = box29512_11_gram70_left := by decide +kernel

private def box29512_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram70_run0 0 0 4 8 (-111148381475384) true).map Grid.toRows)
private def box29512_11_gram70_right : Option (Grid 12) := box29512_11_gram70_rightRows.map Grid.ofRows
private theorem box29512_11_gram70_right_eq : splitChild? row29512Orientation.signs box29512_11_gram70_run0 0 0 4 8 (-111148381475384) true = box29512_11_gram70_right := by decide +kernel

private def box29512_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram70_left.bind (run row29512Orientation.signs 9 0xa410a165a6846184a0846472648142808140))).map Grid.toRows)
private def box29512_11_gram71_run0 : Option (Grid 12) := box29512_11_gram71_run0Rows.map Grid.ofRows
private theorem box29512_11_gram71_run0_eq : (box29512_11_gram70_left.bind (run row29512Orientation.signs 9 0xa410a165a6846184a0846472648142808140)) = box29512_11_gram71_run0 := by decide +kernel

private theorem box29512_11_gram71_run : box29512_11_gram70_left.bind (run row29512Orientation.signs 9 0xa410a165a6846184a0846472648142808140) = box29512_11_gram71_run0 :=
  box29512_11_gram71_run0_eq

def box29512_11_gram71 : Tree 12 := .close 9 0xa410a165a6846184a0846472648142808140
private theorem box29512_11_gram71_checked : box29512_11_gram71.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram70_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram71_run (by decide +kernel)

private def box29512_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram70_right.bind (run row29512Orientation.signs 15 0x876464818671876161a5a165a684a1847184618464726481428087408140))).map Grid.toRows)
private def box29512_11_gram72_run0 : Option (Grid 12) := box29512_11_gram72_run0Rows.map Grid.ofRows
private theorem box29512_11_gram72_run0_eq : (box29512_11_gram70_right.bind (run row29512Orientation.signs 15 0x876464818671876161a5a165a684a1847184618464726481428087408140)) = box29512_11_gram72_run0 := by decide +kernel

private theorem box29512_11_gram72_run : box29512_11_gram70_right.bind (run row29512Orientation.signs 15 0x876464818671876161a5a165a684a1847184618464726481428087408140) = box29512_11_gram72_run0 :=
  box29512_11_gram72_run0_eq

def box29512_11_gram72 : Tree 12 := .close 15 0x876464818671876161a5a165a684a1847184618464726481428087408140
private theorem box29512_11_gram72_checked : box29512_11_gram72.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram72_run (by decide +kernel)

def box29512_11_gram70 : Tree 12 := .split 17 0x61a5a6516184647276816481a0416420618761a5a685a1848742a132428032808140 4 8 (-111148381475384) box29512_11_gram71 box29512_11_gram72
private theorem box29512_11_gram70_checked : box29512_11_gram70.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram70_run box29512_11_gram70_left_eq box29512_11_gram70_right_eq box29512_11_gram71_checked box29512_11_gram72_checked

def box29512_11_gram68 : Tree 12 := .split 8 0xa2832130a28487914280328083408140 0 8 (174734171815654) box29512_11_gram69 box29512_11_gram70
private theorem box29512_11_gram68_checked : box29512_11_gram68.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram68_run box29512_11_gram68_left_eq box29512_11_gram68_right_eq box29512_11_gram69_checked box29512_11_gram70_checked

private def box29512_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram67_right.bind (run row29512Orientation.signs 3 0xa28487424280))).map Grid.toRows)
private def box29512_11_gram73_run0 : Option (Grid 12) := box29512_11_gram73_run0Rows.map Grid.ofRows
private theorem box29512_11_gram73_run0_eq : (box29512_11_gram67_right.bind (run row29512Orientation.signs 3 0xa28487424280)) = box29512_11_gram73_run0 := by decide +kernel

private theorem box29512_11_gram73_run : box29512_11_gram67_right.bind (run row29512Orientation.signs 3 0xa28487424280) = box29512_11_gram73_run0 :=
  box29512_11_gram73_run0_eq

private def box29512_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram73_run0 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box29512_11_gram73_left : Option (Grid 12) := box29512_11_gram73_leftRows.map Grid.ofRows
private theorem box29512_11_gram73_left_eq : splitChild? row29512Orientation.signs box29512_11_gram73_run0 0 0 0 8 (174734171815654) false = box29512_11_gram73_left := by decide +kernel

private def box29512_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram73_run0 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box29512_11_gram73_right : Option (Grid 12) := box29512_11_gram73_rightRows.map Grid.ofRows
private theorem box29512_11_gram73_right_eq : splitChild? row29512Orientation.signs box29512_11_gram73_run0 0 0 0 8 (174734171815654) true = box29512_11_gram73_right := by decide +kernel

private def box29512_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram73_left.bind (run row29512Orientation.signs 32 0x876187417186817661a57681a651a1406187718661a5a16581a461847681a6516451a04161a5a165a653647254a176816381a140a13063206187a6857184a0847682a082872142803280874083408140))).map Grid.toRows)
private def box29512_11_gram74_run0 : Option (Grid 12) := box29512_11_gram74_run0Rows.map Grid.ofRows
private theorem box29512_11_gram74_run0_eq : (box29512_11_gram73_left.bind (run row29512Orientation.signs 32 0x876187417186817661a57681a651a1406187718661a5a16581a461847681a6516451a04161a5a165a653647254a176816381a140a13063206187a6857184a0847682a082872142803280874083408140)) = box29512_11_gram74_run0 := by decide +kernel

private def box29512_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram74_run0.bind (run row29512Orientation.signs 8 0x876187417186817661a57681a651a140))).map Grid.toRows)
private def box29512_11_gram74_run32 : Option (Grid 12) := box29512_11_gram74_run32Rows.map Grid.ofRows
private theorem box29512_11_gram74_run32_eq : (box29512_11_gram74_run0.bind (run row29512Orientation.signs 8 0x876187417186817661a57681a651a140)) = box29512_11_gram74_run32 := by decide +kernel

private theorem box29512_11_gram74_run : box29512_11_gram73_left.bind (run row29512Orientation.signs 40 0x876187417186817661a57681a651a1406187718661a5a16581a461847681a6516451a04161a5a165a653647254a176816381a140a13063206187a6857184a0847682a082872142803280874083408140) = box29512_11_gram74_run32 :=
  run_from_eq row29512Orientation.signs 32 8 0x876187417186817661a57681a651a1406187718661a5a16581a461847681a6516451a04161a5a165a653647254a176816381a140a13063206187a6857184a0847682a082872142803280874083408140 box29512_11_gram74_run0_eq (box29512_11_gram74_run32_eq)

def box29512_11_gram74 : Tree 12 := .close 40 0x876187417186817661a57681a651a1406187718661a5a16581a461847681a6516451a04161a5a165a653647254a176816381a140a13063206187a6857184a0847682a082872142803280874083408140
private theorem box29512_11_gram74_checked : box29512_11_gram74.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram74_run (by decide +kernel)

private def box29512_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram73_right.bind (run row29512Orientation.signs 23 0xa65161a5a65161a5a6516184647276816481a14061a5a685a184a084a08221406420a187a784a284874242808140))).map Grid.toRows)
private def box29512_11_gram75_run0 : Option (Grid 12) := box29512_11_gram75_run0Rows.map Grid.ofRows
private theorem box29512_11_gram75_run0_eq : (box29512_11_gram73_right.bind (run row29512Orientation.signs 23 0xa65161a5a65161a5a6516184647276816481a14061a5a685a184a084a08221406420a187a784a284874242808140)) = box29512_11_gram75_run0 := by decide +kernel

private theorem box29512_11_gram75_run : box29512_11_gram73_right.bind (run row29512Orientation.signs 23 0xa65161a5a65161a5a6516184647276816481a14061a5a685a184a084a08221406420a187a784a284874242808140) = box29512_11_gram75_run0 :=
  box29512_11_gram75_run0_eq

private def box29512_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram75_run0 0 0 4 8 (-99728059999346) false).map Grid.toRows)
private def box29512_11_gram75_left : Option (Grid 12) := box29512_11_gram75_leftRows.map Grid.ofRows
private theorem box29512_11_gram75_left_eq : splitChild? row29512Orientation.signs box29512_11_gram75_run0 0 0 4 8 (-99728059999346) false = box29512_11_gram75_left := by decide +kernel

private def box29512_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram75_run0 0 0 4 8 (-99728059999346) true).map Grid.toRows)
private def box29512_11_gram75_right : Option (Grid 12) := box29512_11_gram75_rightRows.map Grid.ofRows
private theorem box29512_11_gram75_right_eq : splitChild? row29512Orientation.signs box29512_11_gram75_run0 0 0 4 8 (-99728059999346) true = box29512_11_gram75_right := by decide +kernel

private def box29512_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram75_left.bind (run row29512Orientation.signs 21 0xa165a68486326481638163a761a56381a651a740a34061a5a165a1846184a08464724280328083408140))).map Grid.toRows)
private def box29512_11_gram76_run0 : Option (Grid 12) := box29512_11_gram76_run0Rows.map Grid.ofRows
private theorem box29512_11_gram76_run0_eq : (box29512_11_gram75_left.bind (run row29512Orientation.signs 21 0xa165a68486326481638163a761a56381a651a740a34061a5a165a1846184a08464724280328083408140)) = box29512_11_gram76_run0 := by decide +kernel

private theorem box29512_11_gram76_run : box29512_11_gram75_left.bind (run row29512Orientation.signs 21 0xa165a68486326481638163a761a56381a651a740a34061a5a165a1846184a08464724280328083408140) = box29512_11_gram76_run0 :=
  box29512_11_gram76_run0_eq

def box29512_11_gram76 : Tree 12 := .close 21 0xa165a68486326481638163a761a56381a651a740a34061a5a165a1846184a08464724280328083408140
private theorem box29512_11_gram76_checked : box29512_11_gram76.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram76_run (by decide +kernel)

private def box29512_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram75_right.bind (run row29512Orientation.signs 32 0x867176b996b797b661a57684718486329781968164816381a651872196b763a797b6718661a5a1657684718461849781968164816381a6518721a740a340214096b797b661a5a1657684a18471846184a08491836472978196816481872142803280874083408140))).map Grid.toRows)
private def box29512_11_gram77_run0 : Option (Grid 12) := box29512_11_gram77_run0Rows.map Grid.ofRows
private theorem box29512_11_gram77_run0_eq : (box29512_11_gram75_right.bind (run row29512Orientation.signs 32 0x867176b996b797b661a57684718486329781968164816381a651872196b763a797b6718661a5a1657684718461849781968164816381a6518721a740a340214096b797b661a5a1657684a18471846184a08491836472978196816481872142803280874083408140)) = box29512_11_gram77_run0 := by decide +kernel

private def box29512_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram77_run0.bind (run row29512Orientation.signs 20 0x867176b996b797b661a57684718486329781968164816381a651872196b763a797b6718661a5a165))).map Grid.toRows)
private def box29512_11_gram77_run32 : Option (Grid 12) := box29512_11_gram77_run32Rows.map Grid.ofRows
private theorem box29512_11_gram77_run32_eq : (box29512_11_gram77_run0.bind (run row29512Orientation.signs 20 0x867176b996b797b661a57684718486329781968164816381a651872196b763a797b6718661a5a165)) = box29512_11_gram77_run32 := by decide +kernel

private theorem box29512_11_gram77_run : box29512_11_gram75_right.bind (run row29512Orientation.signs 52 0x867176b996b797b661a57684718486329781968164816381a651872196b763a797b6718661a5a1657684718461849781968164816381a6518721a740a340214096b797b661a5a1657684a18471846184a08491836472978196816481872142803280874083408140) = box29512_11_gram77_run32 :=
  run_from_eq row29512Orientation.signs 32 20 0x867176b996b797b661a57684718486329781968164816381a651872196b763a797b6718661a5a1657684718461849781968164816381a6518721a740a340214096b797b661a5a1657684a18471846184a08491836472978196816481872142803280874083408140 box29512_11_gram77_run0_eq (box29512_11_gram77_run32_eq)

def box29512_11_gram77 : Tree 12 := .close 52 0x867176b996b797b661a57684718486329781968164816381a651872196b763a797b6718661a5a1657684718461849781968164816381a6518721a740a340214096b797b661a5a1657684a18471846184a08491836472978196816481872142803280874083408140
private theorem box29512_11_gram77_checked : box29512_11_gram77.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram77_run (by decide +kernel)

def box29512_11_gram75 : Tree 12 := .split 23 0xa65161a5a65161a5a6516184647276816481a14061a5a685a184a084a08221406420a187a784a284874242808140 4 8 (-99728059999346) box29512_11_gram76 box29512_11_gram77
private theorem box29512_11_gram75_checked : box29512_11_gram75.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram75_run box29512_11_gram75_left_eq box29512_11_gram75_right_eq box29512_11_gram76_checked box29512_11_gram77_checked

def box29512_11_gram73 : Tree 12 := .split 3 0xa28487424280 0 8 (174734171815654) box29512_11_gram74 box29512_11_gram75
private theorem box29512_11_gram73_checked : box29512_11_gram73.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram73_run box29512_11_gram73_left_eq box29512_11_gram73_right_eq box29512_11_gram74_checked box29512_11_gram75_checked

def box29512_11_gram67 : Tree 12 := .split 1 0x8130 4 8 (-105438220737365) box29512_11_gram68 box29512_11_gram73
private theorem box29512_11_gram67_checked : box29512_11_gram67.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram67_run box29512_11_gram67_left_eq box29512_11_gram67_right_eq box29512_11_gram68_checked box29512_11_gram73_checked

private def box29512_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram66_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_11_gram78_run0 : Option (Grid 12) := box29512_11_gram78_run0Rows.map Grid.ofRows
private theorem box29512_11_gram78_run0_eq : (box29512_11_gram66_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_11_gram78_run0 := by decide +kernel

private theorem box29512_11_gram78_run : box29512_11_gram66_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_11_gram78_run0 :=
  box29512_11_gram78_run0_eq

private def box29512_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram78_run0 0 0 4 8 (-105438220737365) false).map Grid.toRows)
private def box29512_11_gram78_left : Option (Grid 12) := box29512_11_gram78_leftRows.map Grid.ofRows
private theorem box29512_11_gram78_left_eq : splitChild? row29512Orientation.signs box29512_11_gram78_run0 0 0 4 8 (-105438220737365) false = box29512_11_gram78_left := by decide +kernel

private def box29512_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram78_run0 0 0 4 8 (-105438220737365) true).map Grid.toRows)
private def box29512_11_gram78_right : Option (Grid 12) := box29512_11_gram78_rightRows.map Grid.ofRows
private theorem box29512_11_gram78_right_eq : splitChild? row29512Orientation.signs box29512_11_gram78_run0 0 0 4 8 (-105438220737365) true = box29512_11_gram78_right := by decide +kernel

private def box29512_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram78_left.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_11_gram79_run0 : Option (Grid 12) := box29512_11_gram79_run0Rows.map Grid.ofRows
private theorem box29512_11_gram79_run0_eq : (box29512_11_gram78_left.bind (run row29512Orientation.signs 1 0xa284)) = box29512_11_gram79_run0 := by decide +kernel

private theorem box29512_11_gram79_run : box29512_11_gram78_left.bind (run row29512Orientation.signs 1 0xa284) = box29512_11_gram79_run0 :=
  box29512_11_gram79_run0_eq

private def box29512_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram79_run0 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram79_left : Option (Grid 12) := box29512_11_gram79_leftRows.map Grid.ofRows
private theorem box29512_11_gram79_left_eq : splitChild? row29512Orientation.signs box29512_11_gram79_run0 0 0 0 8 (197058799953022) false = box29512_11_gram79_left := by decide +kernel

private def box29512_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram79_run0 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram79_right : Option (Grid 12) := box29512_11_gram79_rightRows.map Grid.ofRows
private theorem box29512_11_gram79_right_eq : splitChild? row29512Orientation.signs box29512_11_gram79_run0 0 0 0 8 (197058799953022) true = box29512_11_gram79_right := by decide +kernel

private def box29512_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram79_left.bind (run row29512Orientation.signs 10 0x61a5a184a1322130a28487424280328081408130))).map Grid.toRows)
private def box29512_11_gram80_run0 : Option (Grid 12) := box29512_11_gram80_run0Rows.map Grid.ofRows
private theorem box29512_11_gram80_run0_eq : (box29512_11_gram79_left.bind (run row29512Orientation.signs 10 0x61a5a184a1322130a28487424280328081408130)) = box29512_11_gram80_run0 := by decide +kernel

private theorem box29512_11_gram80_run : box29512_11_gram79_left.bind (run row29512Orientation.signs 10 0x61a5a184a1322130a28487424280328081408130) = box29512_11_gram80_run0 :=
  box29512_11_gram80_run0_eq

private def box29512_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram80_run0 0 0 4 8 (-111148381475384) false).map Grid.toRows)
private def box29512_11_gram80_left : Option (Grid 12) := box29512_11_gram80_leftRows.map Grid.ofRows
private theorem box29512_11_gram80_left_eq : splitChild? row29512Orientation.signs box29512_11_gram80_run0 0 0 4 8 (-111148381475384) false = box29512_11_gram80_left := by decide +kernel

private def box29512_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram80_run0 0 0 4 8 (-111148381475384) true).map Grid.toRows)
private def box29512_11_gram80_right : Option (Grid 12) := box29512_11_gram80_rightRows.map Grid.ofRows
private theorem box29512_11_gram80_right_eq : splitChild? row29512Orientation.signs box29512_11_gram80_run0 0 0 4 8 (-111148381475384) true = box29512_11_gram80_right := by decide +kernel

private def box29512_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram80_left.bind (run row29512Orientation.signs 6 0x61a5a6856184647276818740))).map Grid.toRows)
private def box29512_11_gram81_run0 : Option (Grid 12) := box29512_11_gram81_run0Rows.map Grid.ofRows
private theorem box29512_11_gram81_run0_eq : (box29512_11_gram80_left.bind (run row29512Orientation.signs 6 0x61a5a6856184647276818740)) = box29512_11_gram81_run0 := by decide +kernel

private theorem box29512_11_gram81_run : box29512_11_gram80_left.bind (run row29512Orientation.signs 6 0x61a5a6856184647276818740) = box29512_11_gram81_run0 :=
  box29512_11_gram81_run0_eq

private def box29512_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram81_run0 0 0 0 8 (191477642918680) false).map Grid.toRows)
private def box29512_11_gram81_left : Option (Grid 12) := box29512_11_gram81_leftRows.map Grid.ofRows
private theorem box29512_11_gram81_left_eq : splitChild? row29512Orientation.signs box29512_11_gram81_run0 0 0 0 8 (191477642918680) false = box29512_11_gram81_left := by decide +kernel

private def box29512_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram81_run0 0 0 0 8 (191477642918680) true).map Grid.toRows)
private def box29512_11_gram81_right : Option (Grid 12) := box29512_11_gram81_rightRows.map Grid.ofRows
private theorem box29512_11_gram81_right_eq : splitChild? row29512Orientation.signs box29512_11_gram81_run0 0 0 0 8 (191477642918680) true = box29512_11_gram81_right := by decide +kernel

private def box29512_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram81_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_11_gram82_run0 : Option (Grid 12) := box29512_11_gram82_run0Rows.map Grid.ofRows
private theorem box29512_11_gram82_run0_eq : (box29512_11_gram81_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_11_gram82_run0 := by decide +kernel

private theorem box29512_11_gram82_run : box29512_11_gram81_left.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_11_gram82_run0 :=
  box29512_11_gram82_run0_eq

def box29512_11_gram82 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_11_gram82_checked : box29512_11_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram82_run (by decide +kernel)

private def box29512_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram81_right.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_11_gram83_run0 : Option (Grid 12) := box29512_11_gram83_run0Rows.map Grid.ofRows
private theorem box29512_11_gram83_run0_eq : (box29512_11_gram81_right.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_11_gram83_run0 := by decide +kernel

private theorem box29512_11_gram83_run : box29512_11_gram81_right.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_11_gram83_run0 :=
  box29512_11_gram83_run0_eq

def box29512_11_gram83 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_11_gram83_checked : box29512_11_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram83_run (by decide +kernel)

def box29512_11_gram81 : Tree 12 := .split 6 0x61a5a6856184647276818740 0 8 (191477642918680) box29512_11_gram82 box29512_11_gram83
private theorem box29512_11_gram81_checked : box29512_11_gram81.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram81_run box29512_11_gram81_left_eq box29512_11_gram81_right_eq box29512_11_gram82_checked box29512_11_gram83_checked

private def box29512_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram80_right.bind (run row29512Orientation.signs 6 0x61a5a6516184647276814280))).map Grid.toRows)
private def box29512_11_gram84_run0 : Option (Grid 12) := box29512_11_gram84_run0Rows.map Grid.ofRows
private theorem box29512_11_gram84_run0_eq : (box29512_11_gram80_right.bind (run row29512Orientation.signs 6 0x61a5a6516184647276814280)) = box29512_11_gram84_run0 := by decide +kernel

private theorem box29512_11_gram84_run : box29512_11_gram80_right.bind (run row29512Orientation.signs 6 0x61a5a6516184647276814280) = box29512_11_gram84_run0 :=
  box29512_11_gram84_run0_eq

private def box29512_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram84_run0 0 0 0 8 (191477642918680) false).map Grid.toRows)
private def box29512_11_gram84_left : Option (Grid 12) := box29512_11_gram84_leftRows.map Grid.ofRows
private theorem box29512_11_gram84_left_eq : splitChild? row29512Orientation.signs box29512_11_gram84_run0 0 0 0 8 (191477642918680) false = box29512_11_gram84_left := by decide +kernel

private def box29512_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram84_run0 0 0 0 8 (191477642918680) true).map Grid.toRows)
private def box29512_11_gram84_right : Option (Grid 12) := box29512_11_gram84_rightRows.map Grid.ofRows
private theorem box29512_11_gram84_right_eq : splitChild? row29512Orientation.signs box29512_11_gram84_run0 0 0 0 8 (191477642918680) true = box29512_11_gram84_right := by decide +kernel

private def box29512_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram84_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280))).map Grid.toRows)
private def box29512_11_gram85_run0 : Option (Grid 12) := box29512_11_gram85_run0Rows.map Grid.ofRows
private theorem box29512_11_gram85_run0_eq : (box29512_11_gram84_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280)) = box29512_11_gram85_run0 := by decide +kernel

private theorem box29512_11_gram85_run : box29512_11_gram84_left.bind (run row29512Orientation.signs 6 0xa165a6846184647264814280) = box29512_11_gram85_run0 :=
  box29512_11_gram85_run0_eq

def box29512_11_gram85 : Tree 12 := .close 6 0xa165a6846184647264814280
private theorem box29512_11_gram85_checked : box29512_11_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram85_run (by decide +kernel)

private def box29512_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram84_right.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280))).map Grid.toRows)
private def box29512_11_gram86_run0 : Option (Grid 12) := box29512_11_gram86_run0Rows.map Grid.ofRows
private theorem box29512_11_gram86_run0_eq : (box29512_11_gram84_right.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280)) = box29512_11_gram86_run0 := by decide +kernel

private theorem box29512_11_gram86_run : box29512_11_gram84_right.bind (run row29512Orientation.signs 7 0xa165a684a1846184647264814280) = box29512_11_gram86_run0 :=
  box29512_11_gram86_run0_eq

def box29512_11_gram86 : Tree 12 := .close 7 0xa165a684a1846184647264814280
private theorem box29512_11_gram86_checked : box29512_11_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram86_run (by decide +kernel)

def box29512_11_gram84 : Tree 12 := .split 6 0x61a5a6516184647276814280 0 8 (191477642918680) box29512_11_gram85 box29512_11_gram86
private theorem box29512_11_gram84_checked : box29512_11_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram84_run box29512_11_gram84_left_eq box29512_11_gram84_right_eq box29512_11_gram85_checked box29512_11_gram86_checked

def box29512_11_gram80 : Tree 12 := .split 10 0x61a5a184a1322130a28487424280328081408130 4 8 (-111148381475384) box29512_11_gram81 box29512_11_gram84
private theorem box29512_11_gram80_checked : box29512_11_gram80.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram80_run box29512_11_gram80_left_eq box29512_11_gram80_right_eq box29512_11_gram81_checked box29512_11_gram84_checked

private def box29512_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram79_right.bind (run row29512Orientation.signs 19 0x87a4a740a08464326381a04161a5a685a184a132423121306320a28332808340814081308320))).map Grid.toRows)
private def box29512_11_gram87_run0 : Option (Grid 12) := box29512_11_gram87_run0Rows.map Grid.ofRows
private theorem box29512_11_gram87_run0_eq : (box29512_11_gram79_right.bind (run row29512Orientation.signs 19 0x87a4a740a08464326381a04161a5a685a184a132423121306320a28332808340814081308320)) = box29512_11_gram87_run0 := by decide +kernel

private theorem box29512_11_gram87_run : box29512_11_gram79_right.bind (run row29512Orientation.signs 19 0x87a4a740a08464326381a04161a5a685a184a132423121306320a28332808340814081308320) = box29512_11_gram87_run0 :=
  box29512_11_gram87_run0_eq

private def box29512_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram87_run0 0 0 4 8 (-111148381475384) false).map Grid.toRows)
private def box29512_11_gram87_left : Option (Grid 12) := box29512_11_gram87_leftRows.map Grid.ofRows
private theorem box29512_11_gram87_left_eq : splitChild? row29512Orientation.signs box29512_11_gram87_run0 0 0 4 8 (-111148381475384) false = box29512_11_gram87_left := by decide +kernel

private def box29512_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram87_run0 0 0 4 8 (-111148381475384) true).map Grid.toRows)
private def box29512_11_gram87_right : Option (Grid 12) := box29512_11_gram87_rightRows.map Grid.ofRows
private theorem box29512_11_gram87_right_eq : splitChild? row29512Orientation.signs box29512_11_gram87_run0 0 0 4 8 (-111148381475384) true = box29512_11_gram87_right := by decide +kernel

private def box29512_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram87_left.bind (run row29512Orientation.signs 32 0x817661a5a165a68486727681648187217140648761a5a68470828672768164818721714021303210648770828672617276816481872171402130321061a5a184218370828721874083408140))).map Grid.toRows)
private def box29512_11_gram88_run0 : Option (Grid 12) := box29512_11_gram88_run0Rows.map Grid.ofRows
private theorem box29512_11_gram88_run0_eq : (box29512_11_gram87_left.bind (run row29512Orientation.signs 32 0x817661a5a165a68486727681648187217140648761a5a68470828672768164818721714021303210648770828672617276816481872171402130321061a5a184218370828721874083408140)) = box29512_11_gram88_run0 := by decide +kernel

private def box29512_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram88_run0.bind (run row29512Orientation.signs 6 0x817661a5a165a68486727681))).map Grid.toRows)
private def box29512_11_gram88_run32 : Option (Grid 12) := box29512_11_gram88_run32Rows.map Grid.ofRows
private theorem box29512_11_gram88_run32_eq : (box29512_11_gram88_run0.bind (run row29512Orientation.signs 6 0x817661a5a165a68486727681)) = box29512_11_gram88_run32 := by decide +kernel

private theorem box29512_11_gram88_run : box29512_11_gram87_left.bind (run row29512Orientation.signs 38 0x817661a5a165a68486727681648187217140648761a5a68470828672768164818721714021303210648770828672617276816481872171402130321061a5a184218370828721874083408140) = box29512_11_gram88_run32 :=
  run_from_eq row29512Orientation.signs 32 6 0x817661a5a165a68486727681648187217140648761a5a68470828672768164818721714021303210648770828672617276816481872171402130321061a5a184218370828721874083408140 box29512_11_gram88_run0_eq (box29512_11_gram88_run32_eq)

def box29512_11_gram88 : Tree 12 := .close 38 0x817661a5a165a68486727681648187217140648761a5a68470828672768164818721714021303210648770828672617276816481872171402130321061a5a184218370828721874083408140
private theorem box29512_11_gram88_checked : box29512_11_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram88_run (by decide +kernel)

private def box29512_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram87_right.bind (run row29512Orientation.signs 13 0x61727140708276818721714061a5a18421837082872187408140))).map Grid.toRows)
private def box29512_11_gram89_run0 : Option (Grid 12) := box29512_11_gram89_run0Rows.map Grid.ofRows
private theorem box29512_11_gram89_run0_eq : (box29512_11_gram87_right.bind (run row29512Orientation.signs 13 0x61727140708276818721714061a5a18421837082872187408140)) = box29512_11_gram89_run0 := by decide +kernel

private theorem box29512_11_gram89_run : box29512_11_gram87_right.bind (run row29512Orientation.signs 13 0x61727140708276818721714061a5a18421837082872187408140) = box29512_11_gram89_run0 :=
  box29512_11_gram89_run0_eq

private def box29512_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram89_run0 0 0 0 8 (202639956987364) false).map Grid.toRows)
private def box29512_11_gram89_left : Option (Grid 12) := box29512_11_gram89_leftRows.map Grid.ofRows
private theorem box29512_11_gram89_left_eq : splitChild? row29512Orientation.signs box29512_11_gram89_run0 0 0 0 8 (202639956987364) false = box29512_11_gram89_left := by decide +kernel

private def box29512_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram89_run0 0 0 0 8 (202639956987364) true).map Grid.toRows)
private def box29512_11_gram89_right : Option (Grid 12) := box29512_11_gram89_rightRows.map Grid.ofRows
private theorem box29512_11_gram89_right_eq : splitChild? row29512Orientation.signs box29512_11_gram89_run0 0 0 0 8 (202639956987364) true = box29512_11_gram89_right := by decide +kernel

private def box29512_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram89_left.bind (run row29512Orientation.signs 13 0xa410a165a684a1846184a0848672647276816481428087408140))).map Grid.toRows)
private def box29512_11_gram90_run0 : Option (Grid 12) := box29512_11_gram90_run0Rows.map Grid.ofRows
private theorem box29512_11_gram90_run0_eq : (box29512_11_gram89_left.bind (run row29512Orientation.signs 13 0xa410a165a684a1846184a0848672647276816481428087408140)) = box29512_11_gram90_run0 := by decide +kernel

private theorem box29512_11_gram90_run : box29512_11_gram89_left.bind (run row29512Orientation.signs 13 0xa410a165a684a1846184a0848672647276816481428087408140) = box29512_11_gram90_run0 :=
  box29512_11_gram90_run0_eq

def box29512_11_gram90 : Tree 12 := .close 13 0xa410a165a684a1846184a0848672647276816481428087408140
private theorem box29512_11_gram90_checked : box29512_11_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram90_run (by decide +kernel)

private def box29512_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram89_right.bind (run row29512Orientation.signs 22 0xa165a68461726481867187217140213061a5a684218370828672647276816481872142803280874083408140))).map Grid.toRows)
private def box29512_11_gram91_run0 : Option (Grid 12) := box29512_11_gram91_run0Rows.map Grid.ofRows
private theorem box29512_11_gram91_run0_eq : (box29512_11_gram89_right.bind (run row29512Orientation.signs 22 0xa165a68461726481867187217140213061a5a684218370828672647276816481872142803280874083408140)) = box29512_11_gram91_run0 := by decide +kernel

private theorem box29512_11_gram91_run : box29512_11_gram89_right.bind (run row29512Orientation.signs 22 0xa165a68461726481867187217140213061a5a684218370828672647276816481872142803280874083408140) = box29512_11_gram91_run0 :=
  box29512_11_gram91_run0_eq

def box29512_11_gram91 : Tree 12 := .close 22 0xa165a68461726481867187217140213061a5a684218370828672647276816481872142803280874083408140
private theorem box29512_11_gram91_checked : box29512_11_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram91_run (by decide +kernel)

def box29512_11_gram89 : Tree 12 := .split 13 0x61727140708276818721714061a5a18421837082872187408140 0 8 (202639956987364) box29512_11_gram90 box29512_11_gram91
private theorem box29512_11_gram89_checked : box29512_11_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram87_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram89_run box29512_11_gram89_left_eq box29512_11_gram89_right_eq box29512_11_gram90_checked box29512_11_gram91_checked

def box29512_11_gram87 : Tree 12 := .split 19 0x87a4a740a08464326381a04161a5a685a184a132423121306320a28332808340814081308320 4 8 (-111148381475384) box29512_11_gram88 box29512_11_gram89
private theorem box29512_11_gram87_checked : box29512_11_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram79_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram87_run box29512_11_gram87_left_eq box29512_11_gram87_right_eq box29512_11_gram88_checked box29512_11_gram89_checked

def box29512_11_gram79 : Tree 12 := .split 1 0xa284 0 8 (197058799953022) box29512_11_gram80 box29512_11_gram87
private theorem box29512_11_gram79_checked : box29512_11_gram79.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram79_run box29512_11_gram79_left_eq box29512_11_gram79_right_eq box29512_11_gram80_checked box29512_11_gram87_checked

private theorem box29512_11_gram92_run : box29512_11_gram78_right.bind (run row29512Orientation.signs 0 0x0) = box29512_11_gram78_right :=
  run_from_zero row29512Orientation.signs 0 box29512_11_gram78_right

private def box29512_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram78_right 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box29512_11_gram92_left : Option (Grid 12) := box29512_11_gram92_leftRows.map Grid.ofRows
private theorem box29512_11_gram92_left_eq : splitChild? row29512Orientation.signs box29512_11_gram78_right 0 0 0 8 (197058799953022) false = box29512_11_gram92_left := by decide +kernel

private def box29512_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram78_right 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box29512_11_gram92_right : Option (Grid 12) := box29512_11_gram92_rightRows.map Grid.ofRows
private theorem box29512_11_gram92_right_eq : splitChild? row29512Orientation.signs box29512_11_gram78_right 0 0 0 8 (197058799953022) true = box29512_11_gram92_right := by decide +kernel

private def box29512_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram92_left.bind (run row29512Orientation.signs 10 0xa13221306420a284873142803280834081408130))).map Grid.toRows)
private def box29512_11_gram93_run0 : Option (Grid 12) := box29512_11_gram93_run0Rows.map Grid.ofRows
private theorem box29512_11_gram93_run0_eq : (box29512_11_gram92_left.bind (run row29512Orientation.signs 10 0xa13221306420a284873142803280834081408130)) = box29512_11_gram93_run0 := by decide +kernel

private theorem box29512_11_gram93_run : box29512_11_gram92_left.bind (run row29512Orientation.signs 10 0xa13221306420a284873142803280834081408130) = box29512_11_gram93_run0 :=
  box29512_11_gram93_run0_eq

private def box29512_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram93_run0 0 0 4 8 (-99728059999346) false).map Grid.toRows)
private def box29512_11_gram93_left : Option (Grid 12) := box29512_11_gram93_leftRows.map Grid.ofRows
private theorem box29512_11_gram93_left_eq : splitChild? row29512Orientation.signs box29512_11_gram93_run0 0 0 4 8 (-99728059999346) false = box29512_11_gram93_left := by decide +kernel

private def box29512_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram93_run0 0 0 4 8 (-99728059999346) true).map Grid.toRows)
private def box29512_11_gram93_right : Option (Grid 12) := box29512_11_gram93_rightRows.map Grid.ofRows
private theorem box29512_11_gram93_right_eq : splitChild? row29512Orientation.signs box29512_11_gram93_run0 0 0 4 8 (-99728059999346) true = box29512_11_gram93_right := by decide +kernel

private def box29512_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram93_left.bind (run row29512Orientation.signs 11 0x7684648161a5a65161a5a18461846472768142808140))).map Grid.toRows)
private def box29512_11_gram94_run0 : Option (Grid 12) := box29512_11_gram94_run0Rows.map Grid.ofRows
private theorem box29512_11_gram94_run0_eq : (box29512_11_gram93_left.bind (run row29512Orientation.signs 11 0x7684648161a5a65161a5a18461846472768142808140)) = box29512_11_gram94_run0 := by decide +kernel

private theorem box29512_11_gram94_run : box29512_11_gram93_left.bind (run row29512Orientation.signs 11 0x7684648161a5a65161a5a18461846472768142808140) = box29512_11_gram94_run0 :=
  box29512_11_gram94_run0_eq

private def box29512_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram94_run0 0 0 0 8 (191477642918680) false).map Grid.toRows)
private def box29512_11_gram94_left : Option (Grid 12) := box29512_11_gram94_leftRows.map Grid.ofRows
private theorem box29512_11_gram94_left_eq : splitChild? row29512Orientation.signs box29512_11_gram94_run0 0 0 0 8 (191477642918680) false = box29512_11_gram94_left := by decide +kernel

private def box29512_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram94_run0 0 0 0 8 (191477642918680) true).map Grid.toRows)
private def box29512_11_gram94_right : Option (Grid 12) := box29512_11_gram94_rightRows.map Grid.ofRows
private theorem box29512_11_gram94_right_eq : splitChild? row29512Orientation.signs box29512_11_gram94_run0 0 0 0 8 (191477642918680) true = box29512_11_gram94_right := by decide +kernel

private def box29512_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram94_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_11_gram95_run0 : Option (Grid 12) := box29512_11_gram95_run0Rows.map Grid.ofRows
private theorem box29512_11_gram95_run0_eq : (box29512_11_gram94_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_11_gram95_run0 := by decide +kernel

private theorem box29512_11_gram95_run : box29512_11_gram94_left.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_11_gram95_run0 :=
  box29512_11_gram95_run0_eq

def box29512_11_gram95 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_11_gram95_checked : box29512_11_gram95.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram94_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram95_run (by decide +kernel)

private def box29512_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram94_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280))).map Grid.toRows)
private def box29512_11_gram96_run0 : Option (Grid 12) := box29512_11_gram96_run0Rows.map Grid.ofRows
private theorem box29512_11_gram96_run0_eq : (box29512_11_gram94_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280)) = box29512_11_gram96_run0 := by decide +kernel

private theorem box29512_11_gram96_run : box29512_11_gram94_right.bind (run row29512Orientation.signs 5 0xa165a684618464724280) = box29512_11_gram96_run0 :=
  box29512_11_gram96_run0_eq

def box29512_11_gram96 : Tree 12 := .close 5 0xa165a684618464724280
private theorem box29512_11_gram96_checked : box29512_11_gram96.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram94_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram96_run (by decide +kernel)

def box29512_11_gram94 : Tree 12 := .split 11 0x7684648161a5a65161a5a18461846472768142808140 0 8 (191477642918680) box29512_11_gram95 box29512_11_gram96
private theorem box29512_11_gram94_checked : box29512_11_gram94.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram93_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram94_run box29512_11_gram94_left_eq box29512_11_gram94_right_eq box29512_11_gram95_checked box29512_11_gram96_checked

private def box29512_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram93_right.bind (run row29512Orientation.signs 10 0x7684648161a5a65161a5a1846184647276814280))).map Grid.toRows)
private def box29512_11_gram97_run0 : Option (Grid 12) := box29512_11_gram97_run0Rows.map Grid.ofRows
private theorem box29512_11_gram97_run0_eq : (box29512_11_gram93_right.bind (run row29512Orientation.signs 10 0x7684648161a5a65161a5a1846184647276814280)) = box29512_11_gram97_run0 := by decide +kernel

private theorem box29512_11_gram97_run : box29512_11_gram93_right.bind (run row29512Orientation.signs 10 0x7684648161a5a65161a5a1846184647276814280) = box29512_11_gram97_run0 :=
  box29512_11_gram97_run0_eq

private def box29512_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram97_run0 0 0 0 8 (191477642918680) false).map Grid.toRows)
private def box29512_11_gram97_left : Option (Grid 12) := box29512_11_gram97_leftRows.map Grid.ofRows
private theorem box29512_11_gram97_left_eq : splitChild? row29512Orientation.signs box29512_11_gram97_run0 0 0 0 8 (191477642918680) false = box29512_11_gram97_left := by decide +kernel

private def box29512_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram97_run0 0 0 0 8 (191477642918680) true).map Grid.toRows)
private def box29512_11_gram97_right : Option (Grid 12) := box29512_11_gram97_rightRows.map Grid.ofRows
private theorem box29512_11_gram97_right_eq : splitChild? row29512Orientation.signs box29512_11_gram97_run0 0 0 0 8 (191477642918680) true = box29512_11_gram97_right := by decide +kernel

private def box29512_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram97_left.bind (run row29512Orientation.signs 6 0xa165a6846184647242808140))).map Grid.toRows)
private def box29512_11_gram98_run0 : Option (Grid 12) := box29512_11_gram98_run0Rows.map Grid.ofRows
private theorem box29512_11_gram98_run0_eq : (box29512_11_gram97_left.bind (run row29512Orientation.signs 6 0xa165a6846184647242808140)) = box29512_11_gram98_run0 := by decide +kernel

private theorem box29512_11_gram98_run : box29512_11_gram97_left.bind (run row29512Orientation.signs 6 0xa165a6846184647242808140) = box29512_11_gram98_run0 :=
  box29512_11_gram98_run0_eq

def box29512_11_gram98 : Tree 12 := .close 6 0xa165a6846184647242808140
private theorem box29512_11_gram98_checked : box29512_11_gram98.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram97_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram98_run (by decide +kernel)

private def box29512_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram97_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_11_gram99_run0 : Option (Grid 12) := box29512_11_gram99_run0Rows.map Grid.ofRows
private theorem box29512_11_gram99_run0_eq : (box29512_11_gram97_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_11_gram99_run0 := by decide +kernel

private theorem box29512_11_gram99_run : box29512_11_gram97_right.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_11_gram99_run0 :=
  box29512_11_gram99_run0_eq

def box29512_11_gram99 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_11_gram99_checked : box29512_11_gram99.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram97_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram99_run (by decide +kernel)

def box29512_11_gram97 : Tree 12 := .split 10 0x7684648161a5a65161a5a1846184647276814280 0 8 (191477642918680) box29512_11_gram98 box29512_11_gram99
private theorem box29512_11_gram97_checked : box29512_11_gram97.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram97_run box29512_11_gram97_left_eq box29512_11_gram97_right_eq box29512_11_gram98_checked box29512_11_gram99_checked

def box29512_11_gram93 : Tree 12 := .split 10 0xa13221306420a284873142803280834081408130 4 8 (-99728059999346) box29512_11_gram94 box29512_11_gram97
private theorem box29512_11_gram93_checked : box29512_11_gram93.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram93_run box29512_11_gram93_left_eq box29512_11_gram93_right_eq box29512_11_gram94_checked box29512_11_gram97_checked

private def box29512_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram92_right.bind (run row29512Orientation.signs 11 0x61a5a184a1322130a284874242803280834081408130))).map Grid.toRows)
private def box29512_11_gram100_run0 : Option (Grid 12) := box29512_11_gram100_run0Rows.map Grid.ofRows
private theorem box29512_11_gram100_run0_eq : (box29512_11_gram92_right.bind (run row29512Orientation.signs 11 0x61a5a184a1322130a284874242803280834081408130)) = box29512_11_gram100_run0 := by decide +kernel

private theorem box29512_11_gram100_run : box29512_11_gram92_right.bind (run row29512Orientation.signs 11 0x61a5a184a1322130a284874242803280834081408130) = box29512_11_gram100_run0 :=
  box29512_11_gram100_run0_eq

private def box29512_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram100_run0 0 0 4 8 (-99728059999346) false).map Grid.toRows)
private def box29512_11_gram100_left : Option (Grid 12) := box29512_11_gram100_leftRows.map Grid.ofRows
private theorem box29512_11_gram100_left_eq : splitChild? row29512Orientation.signs box29512_11_gram100_run0 0 0 4 8 (-99728059999346) false = box29512_11_gram100_left := by decide +kernel

private def box29512_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram100_run0 0 0 4 8 (-99728059999346) true).map Grid.toRows)
private def box29512_11_gram100_right : Option (Grid 12) := box29512_11_gram100_rightRows.map Grid.ofRows
private theorem box29512_11_gram100_right_eq : splitChild? row29512Orientation.signs box29512_11_gram100_run0 0 0 4 8 (-99728059999346) true = box29512_11_gram100_right := by decide +kernel

private def box29512_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram100_left.bind (run row29512Orientation.signs 17 0x648761a57684a65161846481874061a5a685a1846184708264727681428087408140))).map Grid.toRows)
private def box29512_11_gram101_run0 : Option (Grid 12) := box29512_11_gram101_run0Rows.map Grid.ofRows
private theorem box29512_11_gram101_run0_eq : (box29512_11_gram100_left.bind (run row29512Orientation.signs 17 0x648761a57684a65161846481874061a5a685a1846184708264727681428087408140)) = box29512_11_gram101_run0 := by decide +kernel

private theorem box29512_11_gram101_run : box29512_11_gram100_left.bind (run row29512Orientation.signs 17 0x648761a57684a65161846481874061a5a685a1846184708264727681428087408140) = box29512_11_gram101_run0 :=
  box29512_11_gram101_run0_eq

private def box29512_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram101_run0 0 0 0 8 (202639956987364) false).map Grid.toRows)
private def box29512_11_gram101_left : Option (Grid 12) := box29512_11_gram101_leftRows.map Grid.ofRows
private theorem box29512_11_gram101_left_eq : splitChild? row29512Orientation.signs box29512_11_gram101_run0 0 0 0 8 (202639956987364) false = box29512_11_gram101_left := by decide +kernel

private def box29512_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram101_run0 0 0 0 8 (202639956987364) true).map Grid.toRows)
private def box29512_11_gram101_right : Option (Grid 12) := box29512_11_gram101_rightRows.map Grid.ofRows
private theorem box29512_11_gram101_right_eq : splitChild? row29512Orientation.signs box29512_11_gram101_run0 0 0 0 8 (202639956987364) true = box29512_11_gram101_right := by decide +kernel

private def box29512_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram101_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_11_gram102_run0 : Option (Grid 12) := box29512_11_gram102_run0Rows.map Grid.ofRows
private theorem box29512_11_gram102_run0_eq : (box29512_11_gram101_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_11_gram102_run0 := by decide +kernel

private theorem box29512_11_gram102_run : box29512_11_gram101_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_11_gram102_run0 :=
  box29512_11_gram102_run0_eq

def box29512_11_gram102 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_11_gram102_checked : box29512_11_gram102.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram101_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram102_run (by decide +kernel)

private def box29512_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram101_right.bind (run row29512Orientation.signs 29 0x82108176217661a5a165a684768486426481a65187217140213061a5a684a1846184218370826472874286426481428032808740834081408320))).map Grid.toRows)
private def box29512_11_gram103_run0 : Option (Grid 12) := box29512_11_gram103_run0Rows.map Grid.ofRows
private theorem box29512_11_gram103_run0_eq : (box29512_11_gram101_right.bind (run row29512Orientation.signs 29 0x82108176217661a5a165a684768486426481a65187217140213061a5a684a1846184218370826472874286426481428032808740834081408320)) = box29512_11_gram103_run0 := by decide +kernel

private theorem box29512_11_gram103_run : box29512_11_gram101_right.bind (run row29512Orientation.signs 29 0x82108176217661a5a165a684768486426481a65187217140213061a5a684a1846184218370826472874286426481428032808740834081408320) = box29512_11_gram103_run0 :=
  box29512_11_gram103_run0_eq

def box29512_11_gram103 : Tree 12 := .close 29 0x82108176217661a5a165a684768486426481a65187217140213061a5a684a1846184218370826472874286426481428032808740834081408320
private theorem box29512_11_gram103_checked : box29512_11_gram103.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram103_run (by decide +kernel)

def box29512_11_gram101 : Tree 12 := .split 17 0x648761a57684a65161846481874061a5a685a1846184708264727681428087408140 0 8 (202639956987364) box29512_11_gram102 box29512_11_gram103
private theorem box29512_11_gram101_checked : box29512_11_gram101.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram100_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram101_run box29512_11_gram101_left_eq box29512_11_gram101_right_eq box29512_11_gram102_checked box29512_11_gram103_checked

private def box29512_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram100_right.bind (run row29512Orientation.signs 13 0x648761a5768461846481a651a184618464727681428087408140))).map Grid.toRows)
private def box29512_11_gram104_run0 : Option (Grid 12) := box29512_11_gram104_run0Rows.map Grid.ofRows
private theorem box29512_11_gram104_run0_eq : (box29512_11_gram100_right.bind (run row29512Orientation.signs 13 0x648761a5768461846481a651a184618464727681428087408140)) = box29512_11_gram104_run0 := by decide +kernel

private theorem box29512_11_gram104_run : box29512_11_gram100_right.bind (run row29512Orientation.signs 13 0x648761a5768461846481a651a184618464727681428087408140) = box29512_11_gram104_run0 :=
  box29512_11_gram104_run0_eq

private def box29512_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram104_run0 0 0 0 8 (202639956987364) false).map Grid.toRows)
private def box29512_11_gram104_left : Option (Grid 12) := box29512_11_gram104_leftRows.map Grid.ofRows
private theorem box29512_11_gram104_left_eq : splitChild? row29512Orientation.signs box29512_11_gram104_run0 0 0 0 8 (202639956987364) false = box29512_11_gram104_left := by decide +kernel

private def box29512_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_11_gram104_run0 0 0 0 8 (202639956987364) true).map Grid.toRows)
private def box29512_11_gram104_right : Option (Grid 12) := box29512_11_gram104_rightRows.map Grid.ofRows
private theorem box29512_11_gram104_right_eq : splitChild? row29512Orientation.signs box29512_11_gram104_run0 0 0 0 8 (202639956987364) true = box29512_11_gram104_right := by decide +kernel

private def box29512_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram104_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_11_gram105_run0 : Option (Grid 12) := box29512_11_gram105_run0Rows.map Grid.ofRows
private theorem box29512_11_gram105_run0_eq : (box29512_11_gram104_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_11_gram105_run0 := by decide +kernel

private theorem box29512_11_gram105_run : box29512_11_gram104_left.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_11_gram105_run0 :=
  box29512_11_gram105_run0_eq

def box29512_11_gram105 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_11_gram105_checked : box29512_11_gram105.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram104_left = true :=
  Tree.checkToFrom_close_eq box29512_11_gram105_run (by decide +kernel)

private def box29512_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_11_gram104_right.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_11_gram106_run0 : Option (Grid 12) := box29512_11_gram106_run0Rows.map Grid.ofRows
private theorem box29512_11_gram106_run0_eq : (box29512_11_gram104_right.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184618464728642648142808140)) = box29512_11_gram106_run0 := by decide +kernel

private theorem box29512_11_gram106_run : box29512_11_gram104_right.bind (run row29512Orientation.signs 14 0xa165a68461848642648161a5a684a184618464728642648142808140) = box29512_11_gram106_run0 :=
  box29512_11_gram106_run0_eq

def box29512_11_gram106 : Tree 12 := .close 14 0xa165a68461848642648161a5a684a184618464728642648142808140
private theorem box29512_11_gram106_checked : box29512_11_gram106.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box29512_11_gram106_run (by decide +kernel)

def box29512_11_gram104 : Tree 12 := .split 13 0x648761a5768461846481a651a184618464727681428087408140 0 8 (202639956987364) box29512_11_gram105 box29512_11_gram106
private theorem box29512_11_gram104_checked : box29512_11_gram104.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram100_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram104_run box29512_11_gram104_left_eq box29512_11_gram104_right_eq box29512_11_gram105_checked box29512_11_gram106_checked

def box29512_11_gram100 : Tree 12 := .split 11 0x61a5a184a1322130a284874242803280834081408130 4 8 (-99728059999346) box29512_11_gram101 box29512_11_gram104
private theorem box29512_11_gram100_checked : box29512_11_gram100.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram100_run box29512_11_gram100_left_eq box29512_11_gram100_right_eq box29512_11_gram101_checked box29512_11_gram104_checked

def box29512_11_gram92 : Tree 12 := .split 0 0x0 0 8 (197058799953022) box29512_11_gram93 box29512_11_gram100
private theorem box29512_11_gram92_checked : box29512_11_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram78_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram92_run box29512_11_gram92_left_eq box29512_11_gram92_right_eq box29512_11_gram93_checked box29512_11_gram100_checked

def box29512_11_gram78 : Tree 12 := .split 1 0x8320 4 8 (-105438220737365) box29512_11_gram79 box29512_11_gram92
private theorem box29512_11_gram78_checked : box29512_11_gram78.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box29512_11_gram78_run box29512_11_gram78_left_eq box29512_11_gram78_right_eq box29512_11_gram79_checked box29512_11_gram92_checked

def box29512_11_gram66 : Tree 12 := .split 0 0x0 0 8 (185896485884338) box29512_11_gram67 box29512_11_gram78
theorem box29512_11_gram66_checked : box29512_11_gram66.checkToFrom row29512Orientation.signs (fun _ => false) box29512_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box29512_11_gram66_run box29512_11_gram66_left_eq box29512_11_gram66_right_eq box29512_11_gram67_checked box29512_11_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
