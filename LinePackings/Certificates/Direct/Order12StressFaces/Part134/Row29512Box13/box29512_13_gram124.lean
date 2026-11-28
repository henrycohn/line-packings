module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram123_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_13_gram124_run0 : Option (Grid 12) := box29512_13_gram124_run0Rows.map Grid.ofRows
private theorem box29512_13_gram124_run0_eq : (box29512_13_gram123_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_13_gram124_run0 := by decide +kernel

private theorem box29512_13_gram124_run : box29512_13_gram123_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_13_gram124_run0 :=
  box29512_13_gram124_run0_eq

private def box29512_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram124_run0 0 0 4 8 (-84331571393968) false).map Grid.toRows)
private def box29512_13_gram124_left : Option (Grid 12) := box29512_13_gram124_leftRows.map Grid.ofRows
private theorem box29512_13_gram124_left_eq : splitChild? row29512Orientation.signs box29512_13_gram124_run0 0 0 4 8 (-84331571393968) false = box29512_13_gram124_left := by decide +kernel

private def box29512_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram124_run0 0 0 4 8 (-84331571393968) true).map Grid.toRows)
private def box29512_13_gram124_right : Option (Grid 12) := box29512_13_gram124_rightRows.map Grid.ofRows
private theorem box29512_13_gram124_right_eq : splitChild? row29512Orientation.signs box29512_13_gram124_run0 0 0 4 8 (-84331571393968) true = box29512_13_gram124_right := by decide +kernel

private def box29512_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram124_left.bind (run row29512Orientation.signs 13 0x618761a5a685a1846487a187a087a78476818740874242808140))).map Grid.toRows)
private def box29512_13_gram125_run0 : Option (Grid 12) := box29512_13_gram125_run0Rows.map Grid.ofRows
private theorem box29512_13_gram125_run0_eq : (box29512_13_gram124_left.bind (run row29512Orientation.signs 13 0x618761a5a685a1846487a187a087a78476818740874242808140)) = box29512_13_gram125_run0 := by decide +kernel

private theorem box29512_13_gram125_run : box29512_13_gram124_left.bind (run row29512Orientation.signs 13 0x618761a5a685a1846487a187a087a78476818740874242808140) = box29512_13_gram125_run0 :=
  box29512_13_gram125_run0_eq

private def box29512_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram125_run0 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box29512_13_gram125_left : Option (Grid 12) := box29512_13_gram125_leftRows.map Grid.ofRows
private theorem box29512_13_gram125_left_eq : splitChild? row29512Orientation.signs box29512_13_gram125_run0 0 0 0 8 (175720693893040) false = box29512_13_gram125_left := by decide +kernel

private def box29512_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram125_run0 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box29512_13_gram125_right : Option (Grid 12) := box29512_13_gram125_rightRows.map Grid.ofRows
private theorem box29512_13_gram125_right_eq : splitChild? row29512Orientation.signs box29512_13_gram125_run0 0 0 0 8 (175720693893040) true = box29512_13_gram125_right := by decide +kernel

private def box29512_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram125_left.bind (run row29512Orientation.signs 24 0x8671876161a581a4a651a14061a5a165a651a041a1406187a165768471846184a0846472768164818721428087408140))).map Grid.toRows)
private def box29512_13_gram126_run0 : Option (Grid 12) := box29512_13_gram126_run0Rows.map Grid.ofRows
private theorem box29512_13_gram126_run0_eq : (box29512_13_gram125_left.bind (run row29512Orientation.signs 24 0x8671876161a581a4a651a14061a5a165a651a041a1406187a165768471846184a0846472768164818721428087408140)) = box29512_13_gram126_run0 := by decide +kernel

private theorem box29512_13_gram126_run : box29512_13_gram125_left.bind (run row29512Orientation.signs 24 0x8671876161a581a4a651a14061a5a165a651a041a1406187a165768471846184a0846472768164818721428087408140) = box29512_13_gram126_run0 :=
  box29512_13_gram126_run0_eq

def box29512_13_gram126 : Tree 12 := .close 24 0x8671876161a581a4a651a14061a5a165a651a041a1406187a165768471846184a0846472768164818721428087408140
private theorem box29512_13_gram126_checked : box29512_13_gram126.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram126_run (by decide +kernel)

private def box29512_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram125_right.bind (run row29512Orientation.signs 8 0x61a5a651618761a5a651a1407184a084))).map Grid.toRows)
private def box29512_13_gram127_run0 : Option (Grid 12) := box29512_13_gram127_run0Rows.map Grid.ofRows
private theorem box29512_13_gram127_run0_eq : (box29512_13_gram125_right.bind (run row29512Orientation.signs 8 0x61a5a651618761a5a651a1407184a084)) = box29512_13_gram127_run0 := by decide +kernel

private theorem box29512_13_gram127_run : box29512_13_gram125_right.bind (run row29512Orientation.signs 8 0x61a5a651618761a5a651a1407184a084) = box29512_13_gram127_run0 :=
  box29512_13_gram127_run0_eq

private def box29512_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram127_run0 0 0 4 8 (-89996499323132) false).map Grid.toRows)
private def box29512_13_gram127_left : Option (Grid 12) := box29512_13_gram127_leftRows.map Grid.ofRows
private theorem box29512_13_gram127_left_eq : splitChild? row29512Orientation.signs box29512_13_gram127_run0 0 0 4 8 (-89996499323132) false = box29512_13_gram127_left := by decide +kernel

private def box29512_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram127_run0 0 0 4 8 (-89996499323132) true).map Grid.toRows)
private def box29512_13_gram127_right : Option (Grid 12) := box29512_13_gram127_rightRows.map Grid.ofRows
private theorem box29512_13_gram127_right_eq : splitChild? row29512Orientation.signs box29512_13_gram127_run0 0 0 4 8 (-89996499323132) true = box29512_13_gram127_right := by decide +kernel

private theorem box29512_13_gram128_run : box29512_13_gram127_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram127_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram127_left

private def box29512_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram127_left 0 0 0 8 (181260575883462) false).map Grid.toRows)
private def box29512_13_gram128_left : Option (Grid 12) := box29512_13_gram128_leftRows.map Grid.ofRows
private theorem box29512_13_gram128_left_eq : splitChild? row29512Orientation.signs box29512_13_gram127_left 0 0 0 8 (181260575883462) false = box29512_13_gram128_left := by decide +kernel

private def box29512_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram127_left 0 0 0 8 (181260575883462) true).map Grid.toRows)
private def box29512_13_gram128_right : Option (Grid 12) := box29512_13_gram128_rightRows.map Grid.ofRows
private theorem box29512_13_gram128_right_eq : splitChild? row29512Orientation.signs box29512_13_gram127_left 0 0 0 8 (181260575883462) true = box29512_13_gram128_right := by decide +kernel

private def box29512_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram128_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram129_run0 : Option (Grid 12) := box29512_13_gram129_run0Rows.map Grid.ofRows
private theorem box29512_13_gram129_run0_eq : (box29512_13_gram128_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_13_gram129_run0 := by decide +kernel

private theorem box29512_13_gram129_run : box29512_13_gram128_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_13_gram129_run0 :=
  box29512_13_gram129_run0_eq

def box29512_13_gram129 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_13_gram129_checked : box29512_13_gram129.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram128_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram129_run (by decide +kernel)

private def box29512_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram128_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_13_gram130_run0 : Option (Grid 12) := box29512_13_gram130_run0Rows.map Grid.ofRows
private theorem box29512_13_gram130_run0_eq : (box29512_13_gram128_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140)) = box29512_13_gram130_run0 := by decide +kernel

private theorem box29512_13_gram130_run : box29512_13_gram128_right.bind (run row29512Orientation.signs 9 0xa165a684a184618464728642648142808140) = box29512_13_gram130_run0 :=
  box29512_13_gram130_run0_eq

def box29512_13_gram130 : Tree 12 := .close 9 0xa165a684a184618464728642648142808140
private theorem box29512_13_gram130_checked : box29512_13_gram130.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram128_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram130_run (by decide +kernel)

def box29512_13_gram128 : Tree 12 := .split 0 0x0 0 8 (181260575883462) box29512_13_gram129 box29512_13_gram130
private theorem box29512_13_gram128_checked : box29512_13_gram128.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram127_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram128_run box29512_13_gram128_left_eq box29512_13_gram128_right_eq box29512_13_gram129_checked box29512_13_gram130_checked

private def box29512_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram127_right.bind (run row29512Orientation.signs 32 0x867176b996b797b661a576847184879196816481a65196b797b661a5768496816481a65196b76487618797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918364729781768164814280874083408140))).map Grid.toRows)
private def box29512_13_gram131_run0 : Option (Grid 12) := box29512_13_gram131_run0Rows.map Grid.ofRows
private theorem box29512_13_gram131_run0_eq : (box29512_13_gram127_right.bind (run row29512Orientation.signs 32 0x867176b996b797b661a576847184879196816481a65196b797b661a5768496816481a65196b76487618797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918364729781768164814280874083408140)) = box29512_13_gram131_run0 := by decide +kernel

private def box29512_13_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram131_run0.bind (run row29512Orientation.signs 16 0x867176b996b797b661a576847184879196816481a65196b797b661a576849681))).map Grid.toRows)
private def box29512_13_gram131_run32 : Option (Grid 12) := box29512_13_gram131_run32Rows.map Grid.ofRows
private theorem box29512_13_gram131_run32_eq : (box29512_13_gram131_run0.bind (run row29512Orientation.signs 16 0x867176b996b797b661a576847184879196816481a65196b797b661a576849681)) = box29512_13_gram131_run32 := by decide +kernel

private theorem box29512_13_gram131_run : box29512_13_gram127_right.bind (run row29512Orientation.signs 48 0x867176b996b797b661a576847184879196816481a65196b797b661a5768496816481a65196b76487618797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918364729781768164814280874083408140) = box29512_13_gram131_run32 :=
  run_from_eq row29512Orientation.signs 32 16 0x867176b996b797b661a576847184879196816481a65196b797b661a5768496816481a65196b76487618797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918364729781768164814280874083408140 box29512_13_gram131_run0_eq (box29512_13_gram131_run32_eq)

def box29512_13_gram131 : Tree 12 := .close 48 0x867176b996b797b661a576847184879196816481a65196b797b661a5768496816481a65196b76487618797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918364729781768164814280874083408140
private theorem box29512_13_gram131_checked : box29512_13_gram131.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram127_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram131_run (by decide +kernel)

def box29512_13_gram127 : Tree 12 := .split 8 0x61a5a651618761a5a651a1407184a084 4 8 (-89996499323132) box29512_13_gram128 box29512_13_gram131
private theorem box29512_13_gram127_checked : box29512_13_gram127.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram125_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram127_run box29512_13_gram127_left_eq box29512_13_gram127_right_eq box29512_13_gram128_checked box29512_13_gram131_checked

def box29512_13_gram125 : Tree 12 := .split 13 0x618761a5a685a1846487a187a087a78476818740874242808140 0 8 (175720693893040) box29512_13_gram126 box29512_13_gram127
private theorem box29512_13_gram125_checked : box29512_13_gram125.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram125_run box29512_13_gram125_left_eq box29512_13_gram125_right_eq box29512_13_gram126_checked box29512_13_gram127_checked

private def box29512_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram124_right.bind (run row29512Orientation.signs 21 0x618761a5a16576846481a65161a5a140a1306187a6857184a084a082647276818740a284874242808140))).map Grid.toRows)
private def box29512_13_gram132_run0 : Option (Grid 12) := box29512_13_gram132_run0Rows.map Grid.ofRows
private theorem box29512_13_gram132_run0_eq : (box29512_13_gram124_right.bind (run row29512Orientation.signs 21 0x618761a5a16576846481a65161a5a140a1306187a6857184a084a082647276818740a284874242808140)) = box29512_13_gram132_run0 := by decide +kernel

private theorem box29512_13_gram132_run : box29512_13_gram124_right.bind (run row29512Orientation.signs 21 0x618761a5a16576846481a65161a5a140a1306187a6857184a084a082647276818740a284874242808140) = box29512_13_gram132_run0 :=
  box29512_13_gram132_run0_eq

private def box29512_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram132_run0 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box29512_13_gram132_left : Option (Grid 12) := box29512_13_gram132_leftRows.map Grid.ofRows
private theorem box29512_13_gram132_left_eq : splitChild? row29512Orientation.signs box29512_13_gram132_run0 0 0 0 8 (175720693893040) false = box29512_13_gram132_left := by decide +kernel

private def box29512_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram132_run0 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box29512_13_gram132_right : Option (Grid 12) := box29512_13_gram132_rightRows.map Grid.ofRows
private theorem box29512_13_gram132_right_eq : splitChild? row29512Orientation.signs box29512_13_gram132_run0 0 0 0 8 (175720693893040) true = box29512_13_gram132_right := by decide +kernel

private def box29512_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram132_left.bind (run row29512Orientation.signs 13 0x80628671872161a5a1847184218460847681a651872187408140))).map Grid.toRows)
private def box29512_13_gram133_run0 : Option (Grid 12) := box29512_13_gram133_run0Rows.map Grid.ofRows
private theorem box29512_13_gram133_run0_eq : (box29512_13_gram132_left.bind (run row29512Orientation.signs 13 0x80628671872161a5a1847184218460847681a651872187408140)) = box29512_13_gram133_run0 := by decide +kernel

private theorem box29512_13_gram133_run : box29512_13_gram132_left.bind (run row29512Orientation.signs 13 0x80628671872161a5a1847184218460847681a651872187408140) = box29512_13_gram133_run0 :=
  box29512_13_gram133_run0_eq

def box29512_13_gram133 : Tree 12 := .close 13 0x80628671872161a5a1847184218460847681a651872187408140
private theorem box29512_13_gram133_checked : box29512_13_gram133.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram132_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram133_run (by decide +kernel)

private def box29512_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram132_right.bind (run row29512Orientation.signs 32 0xb165b586b186b8718561b1656487618785a6b586b18661a5b8917681b8718561a65161a5b165a165a14096b76187b586b186b0727681b8718561a651a041a1406187b27661a5a16597817681a651a041a1406187a1657184a0418140))).map Grid.toRows)
private def box29512_13_gram134_run0 : Option (Grid 12) := box29512_13_gram134_run0Rows.map Grid.ofRows
private theorem box29512_13_gram134_run0_eq : (box29512_13_gram132_right.bind (run row29512Orientation.signs 32 0xb165b586b186b8718561b1656487618785a6b586b18661a5b8917681b8718561a65161a5b165a165a14096b76187b586b186b0727681b8718561a651a041a1406187b27661a5a16597817681a651a041a1406187a1657184a0418140)) = box29512_13_gram134_run0 := by decide +kernel

private def box29512_13_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram134_run0.bind (run row29512Orientation.signs 14 0xb165b586b186b8718561b1656487618785a6b586b18661a5b8917681))).map Grid.toRows)
private def box29512_13_gram134_run32 : Option (Grid 12) := box29512_13_gram134_run32Rows.map Grid.ofRows
private theorem box29512_13_gram134_run32_eq : (box29512_13_gram134_run0.bind (run row29512Orientation.signs 14 0xb165b586b186b8718561b1656487618785a6b586b18661a5b8917681)) = box29512_13_gram134_run32 := by decide +kernel

private theorem box29512_13_gram134_run : box29512_13_gram132_right.bind (run row29512Orientation.signs 46 0xb165b586b186b8718561b1656487618785a6b586b18661a5b8917681b8718561a65161a5b165a165a14096b76187b586b186b0727681b8718561a651a041a1406187b27661a5a16597817681a651a041a1406187a1657184a0418140) = box29512_13_gram134_run32 :=
  run_from_eq row29512Orientation.signs 32 14 0xb165b586b186b8718561b1656487618785a6b586b18661a5b8917681b8718561a65161a5b165a165a14096b76187b586b186b0727681b8718561a651a041a1406187b27661a5a16597817681a651a041a1406187a1657184a0418140 box29512_13_gram134_run0_eq (box29512_13_gram134_run32_eq)

private def box29512_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram134_run32 0 0 4 8 (-78666643464804) false).map Grid.toRows)
private def box29512_13_gram134_left : Option (Grid 12) := box29512_13_gram134_leftRows.map Grid.ofRows
private theorem box29512_13_gram134_left_eq : splitChild? row29512Orientation.signs box29512_13_gram134_run32 0 0 4 8 (-78666643464804) false = box29512_13_gram134_left := by decide +kernel

private def box29512_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram134_run32 0 0 4 8 (-78666643464804) true).map Grid.toRows)
private def box29512_13_gram134_right : Option (Grid 12) := box29512_13_gram134_rightRows.map Grid.ofRows
private theorem box29512_13_gram134_right_eq : splitChild? row29512Orientation.signs box29512_13_gram134_run32 0 0 4 8 (-78666643464804) true = box29512_13_gram134_right := by decide +kernel

private def box29512_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram134_left.bind (run row29512Orientation.signs 17 0x76b996b797b6768497819681648196b797b661a57684a18491839681648183408140))).map Grid.toRows)
private def box29512_13_gram135_run0 : Option (Grid 12) := box29512_13_gram135_run0Rows.map Grid.ofRows
private theorem box29512_13_gram135_run0_eq : (box29512_13_gram134_left.bind (run row29512Orientation.signs 17 0x76b996b797b6768497819681648196b797b661a57684a18491839681648183408140)) = box29512_13_gram135_run0 := by decide +kernel

private theorem box29512_13_gram135_run : box29512_13_gram134_left.bind (run row29512Orientation.signs 17 0x76b996b797b6768497819681648196b797b661a57684a18491839681648183408140) = box29512_13_gram135_run0 :=
  box29512_13_gram135_run0_eq

def box29512_13_gram135 : Tree 12 := .close 17 0x76b996b797b6768497819681648196b797b661a57684a18491839681648183408140
private theorem box29512_13_gram135_checked : box29512_13_gram135.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram135_run (by decide +kernel)

private def box29512_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram134_right.bind (run row29512Orientation.signs 32 0xb19797b6b17661a5b1657684b58454a1b89196816481b8718561a651b470b09896b7b4976487618797b6b18661a5b165a1657684a18471846184948391839083b891978196816481b871a651874083408140))).map Grid.toRows)
private def box29512_13_gram136_run0 : Option (Grid 12) := box29512_13_gram136_run0Rows.map Grid.ofRows
private theorem box29512_13_gram136_run0_eq : (box29512_13_gram134_right.bind (run row29512Orientation.signs 32 0xb19797b6b17661a5b1657684b58454a1b89196816481b8718561a651b470b09896b7b4976487618797b6b18661a5b165a1657684a18471846184948391839083b891978196816481b871a651874083408140)) = box29512_13_gram136_run0 := by decide +kernel

private def box29512_13_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram136_run0.bind (run row29512Orientation.signs 9 0xb19797b6b17661a5b1657684b58454a1b891))).map Grid.toRows)
private def box29512_13_gram136_run32 : Option (Grid 12) := box29512_13_gram136_run32Rows.map Grid.ofRows
private theorem box29512_13_gram136_run32_eq : (box29512_13_gram136_run0.bind (run row29512Orientation.signs 9 0xb19797b6b17661a5b1657684b58454a1b891)) = box29512_13_gram136_run32 := by decide +kernel

private theorem box29512_13_gram136_run : box29512_13_gram134_right.bind (run row29512Orientation.signs 41 0xb19797b6b17661a5b1657684b58454a1b89196816481b8718561a651b470b09896b7b4976487618797b6b18661a5b165a1657684a18471846184948391839083b891978196816481b871a651874083408140) = box29512_13_gram136_run32 :=
  run_from_eq row29512Orientation.signs 32 9 0xb19797b6b17661a5b1657684b58454a1b89196816481b8718561a651b470b09896b7b4976487618797b6b18661a5b165a1657684a18471846184948391839083b891978196816481b871a651874083408140 box29512_13_gram136_run0_eq (box29512_13_gram136_run32_eq)

def box29512_13_gram136 : Tree 12 := .close 41 0xb19797b6b17661a5b1657684b58454a1b89196816481b8718561a651b470b09896b7b4976487618797b6b18661a5b165a1657684a18471846184948391839083b891978196816481b871a651874083408140
private theorem box29512_13_gram136_checked : box29512_13_gram136.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram136_run (by decide +kernel)

def box29512_13_gram134 : Tree 12 := .split 46 0xb165b586b186b8718561b1656487618785a6b586b18661a5b8917681b8718561a65161a5b165a165a14096b76187b586b186b0727681b8718561a651a041a1406187b27661a5a16597817681a651a041a1406187a1657184a0418140 4 8 (-78666643464804) box29512_13_gram135 box29512_13_gram136
private theorem box29512_13_gram134_checked : box29512_13_gram134.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram132_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram134_run box29512_13_gram134_left_eq box29512_13_gram134_right_eq box29512_13_gram135_checked box29512_13_gram136_checked

def box29512_13_gram132 : Tree 12 := .split 21 0x618761a5a16576846481a65161a5a140a1306187a6857184a084a082647276818740a284874242808140 0 8 (175720693893040) box29512_13_gram133 box29512_13_gram134
private theorem box29512_13_gram132_checked : box29512_13_gram132.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram124_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram132_run box29512_13_gram132_left_eq box29512_13_gram132_right_eq box29512_13_gram133_checked box29512_13_gram134_checked

def box29512_13_gram124 : Tree 12 := .split 1 0x8130 4 8 (-84331571393968) box29512_13_gram125 box29512_13_gram132
theorem box29512_13_gram124_checked : box29512_13_gram124.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram124_run box29512_13_gram124_left_eq box29512_13_gram124_right_eq box29512_13_gram125_checked box29512_13_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
