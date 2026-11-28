module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram141_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_15_gram142_run0 : Option (Grid 12) := box29512_15_gram142_run0Rows.map Grid.ofRows
private theorem box29512_15_gram142_run0_eq : (box29512_15_gram141_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_15_gram142_run0 := by decide +kernel

private theorem box29512_15_gram142_run : box29512_15_gram141_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_15_gram142_run0 :=
  box29512_15_gram142_run0_eq

private def box29512_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram142_run0 0 0 4 8 (-86070898733552) false).map Grid.toRows)
private def box29512_15_gram142_left : Option (Grid 12) := box29512_15_gram142_leftRows.map Grid.ofRows
private theorem box29512_15_gram142_left_eq : splitChild? row29512Orientation.signs box29512_15_gram142_run0 0 0 4 8 (-86070898733552) false = box29512_15_gram142_left := by decide +kernel

private def box29512_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram142_run0 0 0 4 8 (-86070898733552) true).map Grid.toRows)
private def box29512_15_gram142_right : Option (Grid 12) := box29512_15_gram142_rightRows.map Grid.ofRows
private theorem box29512_15_gram142_right_eq : splitChild? row29512Orientation.signs box29512_15_gram142_run0 0 0 4 8 (-86070898733552) true = box29512_15_gram142_right := by decide +kernel

private def box29512_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram142_left.bind (run row29512Orientation.signs 3 0xa28487424280))).map Grid.toRows)
private def box29512_15_gram143_run0 : Option (Grid 12) := box29512_15_gram143_run0Rows.map Grid.ofRows
private theorem box29512_15_gram143_run0_eq : (box29512_15_gram142_left.bind (run row29512Orientation.signs 3 0xa28487424280)) = box29512_15_gram143_run0 := by decide +kernel

private theorem box29512_15_gram143_run : box29512_15_gram142_left.bind (run row29512Orientation.signs 3 0xa28487424280) = box29512_15_gram143_run0 :=
  box29512_15_gram143_run0_eq

private def box29512_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram143_run0 0 0 0 8 (176709175010836) false).map Grid.toRows)
private def box29512_15_gram143_left : Option (Grid 12) := box29512_15_gram143_leftRows.map Grid.ofRows
private theorem box29512_15_gram143_left_eq : splitChild? row29512Orientation.signs box29512_15_gram143_run0 0 0 0 8 (176709175010836) false = box29512_15_gram143_left := by decide +kernel

private def box29512_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram143_run0 0 0 0 8 (176709175010836) true).map Grid.toRows)
private def box29512_15_gram143_right : Option (Grid 12) := box29512_15_gram143_rightRows.map Grid.ofRows
private theorem box29512_15_gram143_right_eq : splitChild? row29512Orientation.signs box29512_15_gram143_run0 0 0 0 8 (176709175010836) true = box29512_15_gram143_right := by decide +kernel

private def box29512_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram143_left.bind (run row29512Orientation.signs 12 0x618761a57681a1306420a6857184a084a082872187408140))).map Grid.toRows)
private def box29512_15_gram144_run0 : Option (Grid 12) := box29512_15_gram144_run0Rows.map Grid.ofRows
private theorem box29512_15_gram144_run0_eq : (box29512_15_gram143_left.bind (run row29512Orientation.signs 12 0x618761a57681a1306420a6857184a084a082872187408140)) = box29512_15_gram144_run0 := by decide +kernel

private theorem box29512_15_gram144_run : box29512_15_gram143_left.bind (run row29512Orientation.signs 12 0x618761a57681a1306420a6857184a084a082872187408140) = box29512_15_gram144_run0 :=
  box29512_15_gram144_run0_eq

private def box29512_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram144_run0 0 0 4 8 (-91690351411547) false).map Grid.toRows)
private def box29512_15_gram144_left : Option (Grid 12) := box29512_15_gram144_leftRows.map Grid.ofRows
private theorem box29512_15_gram144_left_eq : splitChild? row29512Orientation.signs box29512_15_gram144_run0 0 0 4 8 (-91690351411547) false = box29512_15_gram144_left := by decide +kernel

private def box29512_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram144_run0 0 0 4 8 (-91690351411547) true).map Grid.toRows)
private def box29512_15_gram144_right : Option (Grid 12) := box29512_15_gram144_rightRows.map Grid.ofRows
private theorem box29512_15_gram144_right_eq : splitChild? row29512Orientation.signs box29512_15_gram144_run0 0 0 4 8 (-91690351411547) true = box29512_15_gram144_right := by decide +kernel

private def box29512_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram144_left.bind (run row29512Orientation.signs 32 0x87646481867187618721217661a5768486426481a651618761a5a165768486426481a651618761a5a1657684a1847184618464726481a65187214280a1408140))).map Grid.toRows)
private def box29512_15_gram145_run0 : Option (Grid 12) := box29512_15_gram145_run0Rows.map Grid.ofRows
private theorem box29512_15_gram145_run0_eq : (box29512_15_gram144_left.bind (run row29512Orientation.signs 32 0x87646481867187618721217661a5768486426481a651618761a5a165768486426481a651618761a5a1657684a1847184618464726481a65187214280a1408140)) = box29512_15_gram145_run0 := by decide +kernel

private theorem box29512_15_gram145_run : box29512_15_gram144_left.bind (run row29512Orientation.signs 32 0x87646481867187618721217661a5768486426481a651618761a5a165768486426481a651618761a5a1657684a1847184618464726481a65187214280a1408140) = box29512_15_gram145_run0 :=
  box29512_15_gram145_run0_eq

def box29512_15_gram145 : Tree 12 := .close 32 0x87646481867187618721217661a5768486426481a651618761a5a165768486426481a651618761a5a1657684a1847184618464726481a65187214280a1408140
private theorem box29512_15_gram145_checked : box29512_15_gram145.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram145_run (by decide +kernel)

private def box29512_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram144_right.bind (run row29512Orientation.signs 19 0x8671876161a5a651618761a5a1657684a1847184618464726481a651872142808740a1408140))).map Grid.toRows)
private def box29512_15_gram146_run0 : Option (Grid 12) := box29512_15_gram146_run0Rows.map Grid.ofRows
private theorem box29512_15_gram146_run0_eq : (box29512_15_gram144_right.bind (run row29512Orientation.signs 19 0x8671876161a5a651618761a5a1657684a1847184618464726481a651872142808740a1408140)) = box29512_15_gram146_run0 := by decide +kernel

private theorem box29512_15_gram146_run : box29512_15_gram144_right.bind (run row29512Orientation.signs 19 0x8671876161a5a651618761a5a1657684a1847184618464726481a651872142808740a1408140) = box29512_15_gram146_run0 :=
  box29512_15_gram146_run0_eq

def box29512_15_gram146 : Tree 12 := .close 19 0x8671876161a5a651618761a5a1657684a1847184618464726481a651872142808740a1408140
private theorem box29512_15_gram146_checked : box29512_15_gram146.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram146_run (by decide +kernel)

def box29512_15_gram144 : Tree 12 := .split 12 0x618761a57681a1306420a6857184a084a082872187408140 4 8 (-91690351411547) box29512_15_gram145 box29512_15_gram146
private theorem box29512_15_gram144_checked : box29512_15_gram144.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram144_run box29512_15_gram144_left_eq box29512_15_gram144_right_eq box29512_15_gram145_checked box29512_15_gram146_checked

private def box29512_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram143_right.bind (run row29512Orientation.signs 13 0x61a5a685a184a174a082768187406420a784a284874242808140))).map Grid.toRows)
private def box29512_15_gram147_run0 : Option (Grid 12) := box29512_15_gram147_run0Rows.map Grid.ofRows
private theorem box29512_15_gram147_run0_eq : (box29512_15_gram143_right.bind (run row29512Orientation.signs 13 0x61a5a685a184a174a082768187406420a784a284874242808140)) = box29512_15_gram147_run0 := by decide +kernel

private theorem box29512_15_gram147_run : box29512_15_gram143_right.bind (run row29512Orientation.signs 13 0x61a5a685a184a174a082768187406420a784a284874242808140) = box29512_15_gram147_run0 :=
  box29512_15_gram147_run0_eq

private def box29512_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram147_run0 0 0 4 8 (-91690351411547) false).map Grid.toRows)
private def box29512_15_gram147_left : Option (Grid 12) := box29512_15_gram147_leftRows.map Grid.ofRows
private theorem box29512_15_gram147_left_eq : splitChild? row29512Orientation.signs box29512_15_gram147_run0 0 0 4 8 (-91690351411547) false = box29512_15_gram147_left := by decide +kernel

private def box29512_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram147_run0 0 0 4 8 (-91690351411547) true).map Grid.toRows)
private def box29512_15_gram147_right : Option (Grid 12) := box29512_15_gram147_rightRows.map Grid.ofRows
private theorem box29512_15_gram147_right_eq : splitChild? row29512Orientation.signs box29512_15_gram147_run0 0 0 4 8 (-91690351411547) true = box29512_15_gram147_right := by decide +kernel

private def box29512_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram147_left.bind (run row29512Orientation.signs 13 0x61a57684a65161a5a65161a5a684a18461846472648142808140))).map Grid.toRows)
private def box29512_15_gram148_run0 : Option (Grid 12) := box29512_15_gram148_run0Rows.map Grid.ofRows
private theorem box29512_15_gram148_run0_eq : (box29512_15_gram147_left.bind (run row29512Orientation.signs 13 0x61a57684a65161a5a65161a5a684a18461846472648142808140)) = box29512_15_gram148_run0 := by decide +kernel

private theorem box29512_15_gram148_run : box29512_15_gram147_left.bind (run row29512Orientation.signs 13 0x61a57684a65161a5a65161a5a684a18461846472648142808140) = box29512_15_gram148_run0 :=
  box29512_15_gram148_run0_eq

private def box29512_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram148_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box29512_15_gram148_left : Option (Grid 12) := box29512_15_gram148_leftRows.map Grid.ofRows
private theorem box29512_15_gram148_left_eq : splitChild? row29512Orientation.signs box29512_15_gram148_run0 0 0 0 8 (182207455450603) false = box29512_15_gram148_left := by decide +kernel

private def box29512_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram148_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box29512_15_gram148_right : Option (Grid 12) := box29512_15_gram148_rightRows.map Grid.ofRows
private theorem box29512_15_gram148_right_eq : splitChild? row29512Orientation.signs box29512_15_gram148_run0 0 0 0 8 (182207455450603) true = box29512_15_gram148_right := by decide +kernel

private def box29512_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram148_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram149_run0 : Option (Grid 12) := box29512_15_gram149_run0Rows.map Grid.ofRows
private theorem box29512_15_gram149_run0_eq : (box29512_15_gram148_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140)) = box29512_15_gram149_run0 := by decide +kernel

private theorem box29512_15_gram149_run : box29512_15_gram148_left.bind (run row29512Orientation.signs 8 0xa165a684618464728642648142808140) = box29512_15_gram149_run0 :=
  box29512_15_gram149_run0_eq

def box29512_15_gram149 : Tree 12 := .close 8 0xa165a684618464728642648142808140
private theorem box29512_15_gram149_checked : box29512_15_gram149.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram148_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram149_run (by decide +kernel)

private def box29512_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram148_right.bind (run row29512Orientation.signs 10 0x41a8a165a684a184618464728642648142808140))).map Grid.toRows)
private def box29512_15_gram150_run0 : Option (Grid 12) := box29512_15_gram150_run0Rows.map Grid.ofRows
private theorem box29512_15_gram150_run0_eq : (box29512_15_gram148_right.bind (run row29512Orientation.signs 10 0x41a8a165a684a184618464728642648142808140)) = box29512_15_gram150_run0 := by decide +kernel

private theorem box29512_15_gram150_run : box29512_15_gram148_right.bind (run row29512Orientation.signs 10 0x41a8a165a684a184618464728642648142808140) = box29512_15_gram150_run0 :=
  box29512_15_gram150_run0_eq

def box29512_15_gram150 : Tree 12 := .close 10 0x41a8a165a684a184618464728642648142808140
private theorem box29512_15_gram150_checked : box29512_15_gram150.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram148_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram150_run (by decide +kernel)

def box29512_15_gram148 : Tree 12 := .split 13 0x61a57684a65161a5a65161a5a684a18461846472648142808140 0 8 (182207455450603) box29512_15_gram149 box29512_15_gram150
private theorem box29512_15_gram148_checked : box29512_15_gram148.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram148_run box29512_15_gram148_left_eq box29512_15_gram148_right_eq box29512_15_gram149_checked box29512_15_gram150_checked

private def box29512_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram147_right.bind (run row29512Orientation.signs 23 0xa65161a5a651b58661a5718485a3b871a651a34061a5a684a1846184a08491836472768164814280874083408140))).map Grid.toRows)
private def box29512_15_gram151_run0 : Option (Grid 12) := box29512_15_gram151_run0Rows.map Grid.ofRows
private theorem box29512_15_gram151_run0_eq : (box29512_15_gram147_right.bind (run row29512Orientation.signs 23 0xa65161a5a651b58661a5718485a3b871a651a34061a5a684a1846184a08491836472768164814280874083408140)) = box29512_15_gram151_run0 := by decide +kernel

private theorem box29512_15_gram151_run : box29512_15_gram147_right.bind (run row29512Orientation.signs 23 0xa65161a5a651b58661a5718485a3b871a651a34061a5a684a1846184a08491836472768164814280874083408140) = box29512_15_gram151_run0 :=
  box29512_15_gram151_run0_eq

private def box29512_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram151_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box29512_15_gram151_left : Option (Grid 12) := box29512_15_gram151_leftRows.map Grid.ofRows
private theorem box29512_15_gram151_left_eq : splitChild? row29512Orientation.signs box29512_15_gram151_run0 0 0 0 8 (182207455450603) false = box29512_15_gram151_left := by decide +kernel

private def box29512_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram151_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box29512_15_gram151_right : Option (Grid 12) := box29512_15_gram151_rightRows.map Grid.ofRows
private theorem box29512_15_gram151_right_eq : splitChild? row29512Orientation.signs box29512_15_gram151_run0 0 0 0 8 (182207455450603) true = box29512_15_gram151_right := by decide +kernel

private def box29512_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram151_left.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a18464728642648142808140))).map Grid.toRows)
private def box29512_15_gram152_run0 : Option (Grid 12) := box29512_15_gram152_run0Rows.map Grid.ofRows
private theorem box29512_15_gram152_run0_eq : (box29512_15_gram151_left.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a18464728642648142808140)) = box29512_15_gram152_run0 := by decide +kernel

private theorem box29512_15_gram152_run : box29512_15_gram151_left.bind (run row29512Orientation.signs 12 0xa165a68461848642648161a5a18464728642648142808140) = box29512_15_gram152_run0 :=
  box29512_15_gram152_run0_eq

def box29512_15_gram152 : Tree 12 := .close 12 0xa165a68461848642648161a5a18464728642648142808140
private theorem box29512_15_gram152_checked : box29512_15_gram152.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram151_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram152_run (by decide +kernel)

private def box29512_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram151_right.bind (run row29512Orientation.signs 32 0x64b996b7b49797b6b48676848642b8919781968194816481872121409430213096b797b6b18661a5b1657684a184718461849183908364728742864297819681648142803280874083408140))).map Grid.toRows)
private def box29512_15_gram153_run0 : Option (Grid 12) := box29512_15_gram153_run0Rows.map Grid.ofRows
private theorem box29512_15_gram153_run0_eq : (box29512_15_gram151_right.bind (run row29512Orientation.signs 32 0x64b996b7b49797b6b48676848642b8919781968194816481872121409430213096b797b6b18661a5b1657684a184718461849183908364728742864297819681648142803280874083408140)) = box29512_15_gram153_run0 := by decide +kernel

private def box29512_15_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram153_run0.bind (run row29512Orientation.signs 6 0x64b996b7b49797b6b4867684))).map Grid.toRows)
private def box29512_15_gram153_run32 : Option (Grid 12) := box29512_15_gram153_run32Rows.map Grid.ofRows
private theorem box29512_15_gram153_run32_eq : (box29512_15_gram153_run0.bind (run row29512Orientation.signs 6 0x64b996b7b49797b6b4867684)) = box29512_15_gram153_run32 := by decide +kernel

private theorem box29512_15_gram153_run : box29512_15_gram151_right.bind (run row29512Orientation.signs 38 0x64b996b7b49797b6b48676848642b8919781968194816481872121409430213096b797b6b18661a5b1657684a184718461849183908364728742864297819681648142803280874083408140) = box29512_15_gram153_run32 :=
  run_from_eq row29512Orientation.signs 32 6 0x64b996b7b49797b6b48676848642b8919781968194816481872121409430213096b797b6b18661a5b1657684a184718461849183908364728742864297819681648142803280874083408140 box29512_15_gram153_run0_eq (box29512_15_gram153_run32_eq)

def box29512_15_gram153 : Tree 12 := .close 38 0x64b996b7b49797b6b48676848642b8919781968194816481872121409430213096b797b6b18661a5b1657684a184718461849183908364728742864297819681648142803280874083408140
private theorem box29512_15_gram153_checked : box29512_15_gram153.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram151_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram153_run (by decide +kernel)

def box29512_15_gram151 : Tree 12 := .split 23 0xa65161a5a651b58661a5718485a3b871a651a34061a5a684a1846184a08491836472768164814280874083408140 0 8 (182207455450603) box29512_15_gram152 box29512_15_gram153
private theorem box29512_15_gram151_checked : box29512_15_gram151.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram147_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram151_run box29512_15_gram151_left_eq box29512_15_gram151_right_eq box29512_15_gram152_checked box29512_15_gram153_checked

def box29512_15_gram147 : Tree 12 := .split 13 0x61a5a685a184a174a082768187406420a784a284874242808140 4 8 (-91690351411547) box29512_15_gram148 box29512_15_gram151
private theorem box29512_15_gram147_checked : box29512_15_gram147.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram143_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram147_run box29512_15_gram147_left_eq box29512_15_gram147_right_eq box29512_15_gram148_checked box29512_15_gram151_checked

def box29512_15_gram143 : Tree 12 := .split 3 0xa28487424280 0 8 (176709175010836) box29512_15_gram144 box29512_15_gram147
private theorem box29512_15_gram143_checked : box29512_15_gram143.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram142_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram143_run box29512_15_gram143_left_eq box29512_15_gram143_right_eq box29512_15_gram144_checked box29512_15_gram147_checked

private def box29512_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram142_right.bind (run row29512Orientation.signs 19 0x61a5a6516487618761a5a18476816481a1876187a087a685a784718487402140874242808140))).map Grid.toRows)
private def box29512_15_gram154_run0 : Option (Grid 12) := box29512_15_gram154_run0Rows.map Grid.ofRows
private theorem box29512_15_gram154_run0_eq : (box29512_15_gram142_right.bind (run row29512Orientation.signs 19 0x61a5a6516487618761a5a18476816481a1876187a087a685a784718487402140874242808140)) = box29512_15_gram154_run0 := by decide +kernel

private theorem box29512_15_gram154_run : box29512_15_gram142_right.bind (run row29512Orientation.signs 19 0x61a5a6516487618761a5a18476816481a1876187a087a685a784718487402140874242808140) = box29512_15_gram154_run0 :=
  box29512_15_gram154_run0_eq

private def box29512_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram154_run0 0 0 0 8 (176709175010836) false).map Grid.toRows)
private def box29512_15_gram154_left : Option (Grid 12) := box29512_15_gram154_leftRows.map Grid.ofRows
private theorem box29512_15_gram154_left_eq : splitChild? row29512Orientation.signs box29512_15_gram154_run0 0 0 0 8 (176709175010836) false = box29512_15_gram154_left := by decide +kernel

private def box29512_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram154_run0 0 0 0 8 (176709175010836) true).map Grid.toRows)
private def box29512_15_gram154_right : Option (Grid 12) := box29512_15_gram154_rightRows.map Grid.ofRows
private theorem box29512_15_gram154_right_eq : splitChild? row29512Orientation.signs box29512_15_gram154_run0 0 0 0 8 (176709175010836) true = box29512_15_gram154_right := by decide +kernel

private def box29512_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram154_left.bind (run row29512Orientation.signs 32 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a16581a4768464818561a651a0416187b58661a5a165718476818561a6518721a1406487618761a5a6847684a18471842184a0849183648187214280874083408140))).map Grid.toRows)
private def box29512_15_gram155_run0 : Option (Grid 12) := box29512_15_gram155_run0Rows.map Grid.ofRows
private theorem box29512_15_gram155_run0_eq : (box29512_15_gram154_left.bind (run row29512Orientation.signs 32 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a16581a4768464818561a651a0416187b58661a5a165718476818561a6518721a1406487618761a5a6847684a18471842184a0849183648187214280874083408140)) = box29512_15_gram155_run0 := by decide +kernel

private def box29512_15_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram155_run0.bind (run row29512Orientation.signs 32 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a165))).map Grid.toRows)
private def box29512_15_gram155_run32 : Option (Grid 12) := box29512_15_gram155_run32Rows.map Grid.ofRows
private theorem box29512_15_gram155_run32_eq : (box29512_15_gram155_run0.bind (run row29512Orientation.signs 32 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a165)) = box29512_15_gram155_run32 := by decide +kernel

private def box29512_15_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram155_run32.bind (run row29512Orientation.signs 23 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a165))).map Grid.toRows)
private def box29512_15_gram155_run64 : Option (Grid 12) := box29512_15_gram155_run64Rows.map Grid.ofRows
private theorem box29512_15_gram155_run64_eq : (box29512_15_gram155_run32.bind (run row29512Orientation.signs 23 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a165)) = box29512_15_gram155_run64 := by decide +kernel

private theorem box29512_15_gram155_run : box29512_15_gram154_left.bind (run row29512Orientation.signs 87 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a16581a4768464818561a651a0416187b58661a5a165718476818561a6518721a1406487618761a5a6847684a18471842184a0849183648187214280874083408140) = box29512_15_gram155_run64 :=
  run_from_eq row29512Orientation.signs 32 55 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a16581a4768464818561a651a0416187b58661a5a165718476818561a6518721a1406487618761a5a6847684a18471842184a0849183648187214280874083408140 box29512_15_gram155_run0_eq (run_from_eq row29512Orientation.signs 32 23 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a165 box29512_15_gram155_run32_eq (box29512_15_gram155_run64_eq))

def box29512_15_gram155 : Tree 12 := .close 87 0x71b991b7b17661a5b1657684718487b1b8919781b5816481b8718561a651a140b1976487618785a661a5b165a16581a4918397b1b89197817681b581b8718561a651a041a140b198618785a661a5b165a16581a49183b8917681b871a651a041a1406187b586b18661a5b165a16581a4768464818561a651a0416187b58661a5a165718476818561a6518721a1406487618761a5a6847684a18471842184a0849183648187214280874083408140
private theorem box29512_15_gram155_checked : box29512_15_gram155.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram154_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram155_run (by decide +kernel)

private theorem box29512_15_gram156_run : box29512_15_gram154_right.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram154_right :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram154_right

private def box29512_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram154_right 0 0 4 8 (-80451446055557) false).map Grid.toRows)
private def box29512_15_gram156_left : Option (Grid 12) := box29512_15_gram156_leftRows.map Grid.ofRows
private theorem box29512_15_gram156_left_eq : splitChild? row29512Orientation.signs box29512_15_gram154_right 0 0 4 8 (-80451446055557) false = box29512_15_gram156_left := by decide +kernel

private def box29512_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram154_right 0 0 4 8 (-80451446055557) true).map Grid.toRows)
private def box29512_15_gram156_right : Option (Grid 12) := box29512_15_gram156_rightRows.map Grid.ofRows
private theorem box29512_15_gram156_right_eq : splitChild? row29512Orientation.signs box29512_15_gram154_right 0 0 4 8 (-80451446055557) true = box29512_15_gram156_right := by decide +kernel

private def box29512_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram156_left.bind (run row29512Orientation.signs 28 0x61a5b1656184a6516487b586b18661a585a47684618454a354a16481b871a651a340648761a5a6847684a1846184a0849183648183408140))).map Grid.toRows)
private def box29512_15_gram157_run0 : Option (Grid 12) := box29512_15_gram157_run0Rows.map Grid.ofRows
private theorem box29512_15_gram157_run0_eq : (box29512_15_gram156_left.bind (run row29512Orientation.signs 28 0x61a5b1656184a6516487b586b18661a585a47684618454a354a16481b871a651a340648761a5a6847684a1846184a0849183648183408140)) = box29512_15_gram157_run0 := by decide +kernel

private theorem box29512_15_gram157_run : box29512_15_gram156_left.bind (run row29512Orientation.signs 28 0x61a5b1656184a6516487b586b18661a585a47684618454a354a16481b871a651a340648761a5a6847684a1846184a0849183648183408140) = box29512_15_gram157_run0 :=
  box29512_15_gram157_run0_eq

private def box29512_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram157_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box29512_15_gram157_left : Option (Grid 12) := box29512_15_gram157_leftRows.map Grid.ofRows
private theorem box29512_15_gram157_left_eq : splitChild? row29512Orientation.signs box29512_15_gram157_run0 0 0 0 8 (182207455450603) false = box29512_15_gram157_left := by decide +kernel

private def box29512_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram157_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box29512_15_gram157_right : Option (Grid 12) := box29512_15_gram157_rightRows.map Grid.ofRows
private theorem box29512_15_gram157_right_eq : splitChild? row29512Orientation.signs box29512_15_gram157_run0 0 0 0 8 (182207455450603) true = box29512_15_gram157_right := by decide +kernel

private def box29512_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram157_left.bind (run row29512Orientation.signs 25 0x817661a5768471846481a65187212130718661a5a165a6847684a18471846184647287428642648187214280328083408140))).map Grid.toRows)
private def box29512_15_gram158_run0 : Option (Grid 12) := box29512_15_gram158_run0Rows.map Grid.ofRows
private theorem box29512_15_gram158_run0_eq : (box29512_15_gram157_left.bind (run row29512Orientation.signs 25 0x817661a5768471846481a65187212130718661a5a165a6847684a18471846184647287428642648187214280328083408140)) = box29512_15_gram158_run0 := by decide +kernel

private theorem box29512_15_gram158_run : box29512_15_gram157_left.bind (run row29512Orientation.signs 25 0x817661a5768471846481a65187212130718661a5a165a6847684a18471846184647287428642648187214280328083408140) = box29512_15_gram158_run0 :=
  box29512_15_gram158_run0_eq

def box29512_15_gram158 : Tree 12 := .close 25 0x817661a5768471846481a65187212130718661a5a165a6847684a18471846184647287428642648187214280328083408140
private theorem box29512_15_gram158_checked : box29512_15_gram158.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram157_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram158_run (by decide +kernel)

private def box29512_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram157_right.bind (run row29512Orientation.signs 30 0x91b7b186718661a571848642b89197816481a65187212130b18661a5a1657684a1847184618421849183647287428642b89164814280328083408140))).map Grid.toRows)
private def box29512_15_gram159_run0 : Option (Grid 12) := box29512_15_gram159_run0Rows.map Grid.ofRows
private theorem box29512_15_gram159_run0_eq : (box29512_15_gram157_right.bind (run row29512Orientation.signs 30 0x91b7b186718661a571848642b89197816481a65187212130b18661a5a1657684a1847184618421849183647287428642b89164814280328083408140)) = box29512_15_gram159_run0 := by decide +kernel

private theorem box29512_15_gram159_run : box29512_15_gram157_right.bind (run row29512Orientation.signs 30 0x91b7b186718661a571848642b89197816481a65187212130b18661a5a1657684a1847184618421849183647287428642b89164814280328083408140) = box29512_15_gram159_run0 :=
  box29512_15_gram159_run0_eq

def box29512_15_gram159 : Tree 12 := .close 30 0x91b7b186718661a571848642b89197816481a65187212130b18661a5a1657684a1847184618421849183647287428642b89164814280328083408140
private theorem box29512_15_gram159_checked : box29512_15_gram159.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram157_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram159_run (by decide +kernel)

def box29512_15_gram157 : Tree 12 := .split 28 0x61a5b1656184a6516487b586b18661a585a47684618454a354a16481b871a651a340648761a5a6847684a1846184a0849183648183408140 0 8 (182207455450603) box29512_15_gram158 box29512_15_gram159
private theorem box29512_15_gram157_checked : box29512_15_gram157.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram156_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram157_run box29512_15_gram157_left_eq box29512_15_gram157_right_eq box29512_15_gram158_checked box29512_15_gram159_checked

private def box29512_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram156_right.bind (run row29512Orientation.signs 32 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b1657684618450a39681648196b76487b586b18661a585a4768454a354a1978194816481a651a3406487618761a5a6847684a1847184a08491836481874083408140))).map Grid.toRows)
private def box29512_15_gram160_run0 : Option (Grid 12) := box29512_15_gram160_run0Rows.map Grid.ofRows
private theorem box29512_15_gram160_run0_eq : (box29512_15_gram156_right.bind (run row29512Orientation.signs 32 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b1657684618450a39681648196b76487b586b18661a585a4768454a354a1978194816481a651a3406487618761a5a6847684a1847184a08491836481874083408140)) = box29512_15_gram160_run0 := by decide +kernel

private def box29512_15_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram160_run0.bind (run row29512Orientation.signs 32 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b165))).map Grid.toRows)
private def box29512_15_gram160_run32 : Option (Grid 12) := box29512_15_gram160_run32Rows.map Grid.ofRows
private theorem box29512_15_gram160_run32_eq : (box29512_15_gram160_run0.bind (run row29512Orientation.signs 32 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b165)) = box29512_15_gram160_run32 := by decide +kernel

private def box29512_15_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram160_run32.bind (run row29512Orientation.signs 5 0x91b7b18661a571848672))).map Grid.toRows)
private def box29512_15_gram160_run64 : Option (Grid 12) := box29512_15_gram160_run64Rows.map Grid.ofRows
private theorem box29512_15_gram160_run64_eq : (box29512_15_gram160_run32.bind (run row29512Orientation.signs 5 0x91b7b18661a571848672)) = box29512_15_gram160_run64 := by decide +kernel

private theorem box29512_15_gram160_run : box29512_15_gram156_right.bind (run row29512Orientation.signs 69 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b1657684618450a39681648196b76487b586b18661a585a4768454a354a1978194816481a651a3406487618761a5a6847684a1847184a08491836481874083408140) = box29512_15_gram160_run64 :=
  run_from_eq row29512Orientation.signs 32 37 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b1657684618450a39681648196b76487b586b18661a585a4768454a354a1978194816481a651a3406487618761a5a6847684a1847184a08491836481874083408140 box29512_15_gram160_run0_eq (run_from_eq row29512Orientation.signs 32 5 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b165 box29512_15_gram160_run32_eq (box29512_15_gram160_run64_eq))

def box29512_15_gram160 : Tree 12 := .close 69 0x91b7b18661a57184867287b1b891b165b581b871b19797b685a6b1657684b184b89196816481a65196b7b49797b6b58661a585a4b1846184b891b871a65154a096b7b497648797b6b1657684618450a39681648196b76487b586b18661a585a4768454a354a1978194816481a651a3406487618761a5a6847684a1847184a08491836481874083408140
private theorem box29512_15_gram160_checked : box29512_15_gram160.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram156_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram160_run (by decide +kernel)

def box29512_15_gram156 : Tree 12 := .split 0 0x0 4 8 (-80451446055557) box29512_15_gram157 box29512_15_gram160
private theorem box29512_15_gram156_checked : box29512_15_gram156.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram154_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram156_run box29512_15_gram156_left_eq box29512_15_gram156_right_eq box29512_15_gram157_checked box29512_15_gram160_checked

def box29512_15_gram154 : Tree 12 := .split 19 0x61a5a6516487618761a5a18476816481a1876187a087a685a784718487402140874242808140 0 8 (176709175010836) box29512_15_gram155 box29512_15_gram156
private theorem box29512_15_gram154_checked : box29512_15_gram154.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram142_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram154_run box29512_15_gram154_left_eq box29512_15_gram154_right_eq box29512_15_gram155_checked box29512_15_gram156_checked

def box29512_15_gram142 : Tree 12 := .split 1 0x8130 4 8 (-86070898733552) box29512_15_gram143 box29512_15_gram154
theorem box29512_15_gram142_checked : box29512_15_gram142.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram141_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram142_run box29512_15_gram142_left_eq box29512_15_gram142_right_eq box29512_15_gram143_checked box29512_15_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
