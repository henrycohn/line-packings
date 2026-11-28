module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.Bounds

/-! # Gram checks for row 22706 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram68_left.bind (run row22706Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22706_15_gram69_run0 : Option (Grid 12) := box22706_15_gram69_run0Rows.map Grid.ofRows
private theorem box22706_15_gram69_run0_eq : (box22706_15_gram68_left.bind (run row22706Orientation.signs 1 0x5310)) = box22706_15_gram69_run0 := by decide +kernel

private theorem box22706_15_gram69_run : box22706_15_gram68_left.bind (run row22706Orientation.signs 1 0x5310) = box22706_15_gram69_run0 :=
  box22706_15_gram69_run0_eq

private def box22706_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram69_run0 0 0 4 5 (96111810687897) false).map Grid.toRows)
private def box22706_15_gram69_left : Option (Grid 12) := box22706_15_gram69_leftRows.map Grid.ofRows
private theorem box22706_15_gram69_left_eq : splitChild? row22706Orientation.signs box22706_15_gram69_run0 0 0 4 5 (96111810687897) false = box22706_15_gram69_left := by decide +kernel

private def box22706_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram69_run0 0 0 4 5 (96111810687897) true).map Grid.toRows)
private def box22706_15_gram69_right : Option (Grid 12) := box22706_15_gram69_rightRows.map Grid.ofRows
private theorem box22706_15_gram69_right_eq : splitChild? row22706Orientation.signs box22706_15_gram69_run0 0 0 4 5 (96111810687897) true = box22706_15_gram69_right := by decide +kernel

private def box22706_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram69_left.bind (run row22706Orientation.signs 30 0xb296b9a2b296b9a2a940b29692a390a3b9a2a940b29692a390a3a253b9a292a032a0a940b2a692a390a3a253a051a341a940a640a154a05443514051))).map Grid.toRows)
private def box22706_15_gram70_run0 : Option (Grid 12) := box22706_15_gram70_run0Rows.map Grid.ofRows
private theorem box22706_15_gram70_run0_eq : (box22706_15_gram69_left.bind (run row22706Orientation.signs 30 0xb296b9a2b296b9a2a940b29692a390a3b9a2a940b29692a390a3a253b9a292a032a0a940b2a692a390a3a253a051a341a940a640a154a05443514051)) = box22706_15_gram70_run0 := by decide +kernel

private theorem box22706_15_gram70_run : box22706_15_gram69_left.bind (run row22706Orientation.signs 30 0xb296b9a2b296b9a2a940b29692a390a3b9a2a940b29692a390a3a253b9a292a032a0a940b2a692a390a3a253a051a341a940a640a154a05443514051) = box22706_15_gram70_run0 :=
  box22706_15_gram70_run0_eq

private def box22706_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram70_run0 0 0 0 5 (199097247445224) false).map Grid.toRows)
private def box22706_15_gram70_left : Option (Grid 12) := box22706_15_gram70_leftRows.map Grid.ofRows
private theorem box22706_15_gram70_left_eq : splitChild? row22706Orientation.signs box22706_15_gram70_run0 0 0 0 5 (199097247445224) false = box22706_15_gram70_left := by decide +kernel

private def box22706_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram70_run0 0 0 0 5 (199097247445224) true).map Grid.toRows)
private def box22706_15_gram70_right : Option (Grid 12) := box22706_15_gram70_rightRows.map Grid.ofRows
private theorem box22706_15_gram70_right_eq : splitChild? row22706Orientation.signs box22706_15_gram70_run0 0 0 0 5 (199097247445224) true = box22706_15_gram70_right := by decide +kernel

private def box22706_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram70_left.bind (run row22706Orientation.signs 32 0x21b8b29692a381b2b9a2b1a28271a94082bab29671a4a75492a390a3a253b9a2a832753281328271a9403210b29671a4a75492a390a3a3517351a0514051325021505310))).map Grid.toRows)
private def box22706_15_gram71_run0 : Option (Grid 12) := box22706_15_gram71_run0Rows.map Grid.ofRows
private theorem box22706_15_gram71_run0_eq : (box22706_15_gram70_left.bind (run row22706Orientation.signs 32 0x21b8b29692a381b2b9a2b1a28271a94082bab29671a4a75492a390a3a253b9a2a832753281328271a9403210b29671a4a75492a390a3a3517351a0514051325021505310)) = box22706_15_gram71_run0 := by decide +kernel

private def box22706_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram71_run0.bind (run row22706Orientation.signs 2 0x21b8b296))).map Grid.toRows)
private def box22706_15_gram71_run32 : Option (Grid 12) := box22706_15_gram71_run32Rows.map Grid.ofRows
private theorem box22706_15_gram71_run32_eq : (box22706_15_gram71_run0.bind (run row22706Orientation.signs 2 0x21b8b296)) = box22706_15_gram71_run32 := by decide +kernel

private theorem box22706_15_gram71_run : box22706_15_gram70_left.bind (run row22706Orientation.signs 34 0x21b8b29692a381b2b9a2b1a28271a94082bab29671a4a75492a390a3a253b9a2a832753281328271a9403210b29671a4a75492a390a3a3517351a0514051325021505310) = box22706_15_gram71_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0x21b8b29692a381b2b9a2b1a28271a94082bab29671a4a75492a390a3a253b9a2a832753281328271a9403210b29671a4a75492a390a3a3517351a0514051325021505310 box22706_15_gram71_run0_eq (box22706_15_gram71_run32_eq)

def box22706_15_gram71 : Tree 12 := .close 34 0x21b8b29692a381b2b9a2b1a28271a94082bab29671a4a75492a390a3a253b9a2a832753281328271a9403210b29671a4a75492a390a3a3517351a0514051325021505310
private theorem box22706_15_gram71_checked : box22706_15_gram71.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box22706_15_gram71_run (by decide +kernel)

private def box22706_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram70_right.bind (run row22706Orientation.signs 32 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b7818271732164904250a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a26352615260527532a35173514351a05140513250215065405310))).map Grid.toRows)
private def box22706_15_gram72_run0 : Option (Grid 12) := box22706_15_gram72_run0Rows.map Grid.ofRows
private theorem box22706_15_gram72_run0_eq : (box22706_15_gram70_right.bind (run row22706Orientation.signs 32 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b7818271732164904250a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a26352615260527532a35173514351a05140513250215065405310)) = box22706_15_gram72_run0 := by decide +kernel

private def box22706_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram72_run0.bind (run row22706Orientation.signs 32 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b781))).map Grid.toRows)
private def box22706_15_gram72_run32 : Option (Grid 12) := box22706_15_gram72_run32Rows.map Grid.ofRows
private theorem box22706_15_gram72_run32_eq : (box22706_15_gram72_run0.bind (run row22706Orientation.signs 32 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b781)) = box22706_15_gram72_run32 := by decide +kernel

private def box22706_15_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram72_run32.bind (run row22706Orientation.signs 16 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2))).map Grid.toRows)
private def box22706_15_gram72_run64 : Option (Grid 12) := box22706_15_gram72_run64Rows.map Grid.ofRows
private theorem box22706_15_gram72_run64_eq : (box22706_15_gram72_run32.bind (run row22706Orientation.signs 16 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2)) = box22706_15_gram72_run64 := by decide +kernel

private theorem box22706_15_gram72_run : box22706_15_gram70_right.bind (run row22706Orientation.signs 80 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b7818271732164904250a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a26352615260527532a35173514351a05140513250215065405310) = box22706_15_gram72_run64 :=
  run_from_eq row22706Orientation.signs 32 48 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b7818271732164904250a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a26352615260527532a35173514351a05140513250215065405310 box22706_15_gram72_run0_eq (run_from_eq row22706Orientation.signs 32 16 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b781 box22706_15_gram72_run32_eq (box22706_15_gram72_run64_eq))

def box22706_15_gram72 : Tree 12 := .close 80 0xb472b462b781b27142514231b721649021b8b29671a4a75492a390a3b9a2b1a2b18264726052753276b1b781b27182717351b7217321a9406540b296829671a4a75492a390a361939853a253b9a2b1a26352605285327532813286b182b1b7818271732164904250a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a26352615260527532a35173514351a05140513250215065405310
private theorem box22706_15_gram72_checked : box22706_15_gram72.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box22706_15_gram72_run (by decide +kernel)

def box22706_15_gram70 : Tree 12 := .split 30 0xb296b9a2b296b9a2a940b29692a390a3b9a2a940b29692a390a3a253b9a292a032a0a940b2a692a390a3a253a051a341a940a640a154a05443514051 0 5 (199097247445224) box22706_15_gram71 box22706_15_gram72
private theorem box22706_15_gram70_checked : box22706_15_gram70.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram70_run box22706_15_gram70_left_eq box22706_15_gram70_right_eq box22706_15_gram71_checked box22706_15_gram72_checked

private def box22706_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram69_right.bind (run row22706Orientation.signs 32 0xb296b9a260526540b29692a3b9a2a940b29692a390a3b9a2a940b296b9a2b29671a4a75492a390a3a253b9a292a032a06490a940b2a692a390a3a253a051a341a940a640a154a05443514051))).map Grid.toRows)
private def box22706_15_gram73_run0 : Option (Grid 12) := box22706_15_gram73_run0Rows.map Grid.ofRows
private theorem box22706_15_gram73_run0_eq : (box22706_15_gram69_right.bind (run row22706Orientation.signs 32 0xb296b9a260526540b29692a3b9a2a940b29692a390a3b9a2a940b296b9a2b29671a4a75492a390a3a253b9a292a032a06490a940b2a692a390a3a253a051a341a940a640a154a05443514051)) = box22706_15_gram73_run0 := by decide +kernel

private def box22706_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram73_run0.bind (run row22706Orientation.signs 6 0xb296b9a260526540b29692a3))).map Grid.toRows)
private def box22706_15_gram73_run32 : Option (Grid 12) := box22706_15_gram73_run32Rows.map Grid.ofRows
private theorem box22706_15_gram73_run32_eq : (box22706_15_gram73_run0.bind (run row22706Orientation.signs 6 0xb296b9a260526540b29692a3)) = box22706_15_gram73_run32 := by decide +kernel

private theorem box22706_15_gram73_run : box22706_15_gram69_right.bind (run row22706Orientation.signs 38 0xb296b9a260526540b29692a3b9a2a940b29692a390a3b9a2a940b296b9a2b29671a4a75492a390a3a253b9a292a032a06490a940b2a692a390a3a253a051a341a940a640a154a05443514051) = box22706_15_gram73_run32 :=
  run_from_eq row22706Orientation.signs 32 6 0xb296b9a260526540b29692a3b9a2a940b29692a390a3b9a2a940b296b9a2b29671a4a75492a390a3a253b9a292a032a06490a940b2a692a390a3a253a051a341a940a640a154a05443514051 box22706_15_gram73_run0_eq (box22706_15_gram73_run32_eq)

private def box22706_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram73_run32 0 0 0 5 (199097247445224) false).map Grid.toRows)
private def box22706_15_gram73_left : Option (Grid 12) := box22706_15_gram73_leftRows.map Grid.ofRows
private theorem box22706_15_gram73_left_eq : splitChild? row22706Orientation.signs box22706_15_gram73_run32 0 0 0 5 (199097247445224) false = box22706_15_gram73_left := by decide +kernel

private def box22706_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_15_gram73_run32 0 0 0 5 (199097247445224) true).map Grid.toRows)
private def box22706_15_gram73_right : Option (Grid 12) := box22706_15_gram73_rightRows.map Grid.ofRows
private theorem box22706_15_gram73_right_eq : splitChild? row22706Orientation.signs box22706_15_gram73_run32 0 0 0 5 (199097247445224) true = box22706_15_gram73_right := by decide +kernel

private def box22706_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram73_left.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b7818271a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261526052753281328271a35173514351a051405164903250215065405310))).map Grid.toRows)
private def box22706_15_gram74_run0 : Option (Grid 12) := box22706_15_gram74_run0Rows.map Grid.ofRows
private theorem box22706_15_gram74_run0_eq : (box22706_15_gram73_left.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b7818271a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261526052753281328271a35173514351a051405164903250215065405310)) = box22706_15_gram74_run0 := by decide +kernel

private def box22706_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram74_run0.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b781))).map Grid.toRows)
private def box22706_15_gram74_run32 : Option (Grid 12) := box22706_15_gram74_run32Rows.map Grid.ofRows
private theorem box22706_15_gram74_run32_eq : (box22706_15_gram74_run0.bind (run row22706Orientation.signs 32 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b781)) = box22706_15_gram74_run32 := by decide +kernel

private def box22706_15_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram74_run32.bind (run row22706Orientation.signs 7 0x21b8b187b296829671a4a75492a3))).map Grid.toRows)
private def box22706_15_gram74_run64 : Option (Grid 12) := box22706_15_gram74_run64Rows.map Grid.ofRows
private theorem box22706_15_gram74_run64_eq : (box22706_15_gram74_run32.bind (run row22706Orientation.signs 7 0x21b8b187b296829671a4a75492a3)) = box22706_15_gram74_run64 := by decide +kernel

private theorem box22706_15_gram74_run : box22706_15_gram73_left.bind (run row22706Orientation.signs 71 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b7818271a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261526052753281328271a35173514351a051405164903250215065405310) = box22706_15_gram74_run64 :=
  run_from_eq row22706Orientation.signs 32 39 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b7818271a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261526052753281328271a35173514351a051405164903250215065405310 box22706_15_gram74_run0_eq (run_from_eq row22706Orientation.signs 32 7 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b781 box22706_15_gram74_run32_eq (box22706_15_gram74_run64_eq))

def box22706_15_gram74 : Tree 12 := .close 71 0x21b8b187b296829671a4a75492a3b2839853b9a2b3a2b1a285327532813286b1b27182717351b721a9409540b2968296738571a4a75492a390a361939853a253b9a2b1a263528532753286b1b7818271a940954065403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261526052753281328271a35173514351a051405164903250215065405310
private theorem box22706_15_gram74_checked : box22706_15_gram74.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box22706_15_gram74_run (by decide +kernel)

private def box22706_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram73_right.bind (run row22706Orientation.signs 32 0x521021b8b187b29681b2b9a2b1a28132b2718271b721a940b296829671a4a75492a390a39853b9a2b1a28532753286b1b781b27182717321a940b29692a390a3a253b9a2b1a2b781a94095403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261527532a35173514351a05140513250215065405310))).map Grid.toRows)
private def box22706_15_gram75_run0 : Option (Grid 12) := box22706_15_gram75_run0Rows.map Grid.ofRows
private theorem box22706_15_gram75_run0_eq : (box22706_15_gram73_right.bind (run row22706Orientation.signs 32 0x521021b8b187b29681b2b9a2b1a28132b2718271b721a940b296829671a4a75492a390a39853b9a2b1a28532753286b1b781b27182717321a940b29692a390a3a253b9a2b1a2b781a94095403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261527532a35173514351a05140513250215065405310)) = box22706_15_gram75_run0 := by decide +kernel

private def box22706_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_15_gram75_run0.bind (run row22706Orientation.signs 30 0x521021b8b187b29681b2b9a2b1a28132b2718271b721a940b296829671a4a75492a390a39853b9a2b1a28532753286b1b781b27182717321a940b296))).map Grid.toRows)
private def box22706_15_gram75_run32 : Option (Grid 12) := box22706_15_gram75_run32Rows.map Grid.ofRows
private theorem box22706_15_gram75_run32_eq : (box22706_15_gram75_run0.bind (run row22706Orientation.signs 30 0x521021b8b187b29681b2b9a2b1a28132b2718271b721a940b296829671a4a75492a390a39853b9a2b1a28532753286b1b781b27182717321a940b296)) = box22706_15_gram75_run32 := by decide +kernel

private theorem box22706_15_gram75_run : box22706_15_gram73_right.bind (run row22706Orientation.signs 62 0x521021b8b187b29681b2b9a2b1a28132b2718271b721a940b296829671a4a75492a390a39853b9a2b1a28532753286b1b781b27182717321a940b29692a390a3a253b9a2b1a2b781a94095403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261527532a35173514351a05140513250215065405310) = box22706_15_gram75_run32 :=
  run_from_eq row22706Orientation.signs 32 30 0x521021b8b187b29681b2b9a2b1a28132b2718271b721a940b296829671a4a75492a390a39853b9a2b1a28532753286b1b781b27182717321a940b29692a390a3a253b9a2b1a2b781a94095403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261527532a35173514351a05140513250215065405310 box22706_15_gram75_run0_eq (box22706_15_gram75_run32_eq)

def box22706_15_gram75 : Tree 12 := .close 62 0x521021b8b187b29681b2b9a2b1a28132b2718271b721a940b296829671a4a75492a390a39853b9a2b1a28532753286b1b781b27182717321a940b29692a390a3a253b9a2b1a2b781a94095403210b29671a4a754a05492a390a36193a2539143b9a2b1a2635261527532a35173514351a05140513250215065405310
private theorem box22706_15_gram75_checked : box22706_15_gram75.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box22706_15_gram75_run (by decide +kernel)

def box22706_15_gram73 : Tree 12 := .split 38 0xb296b9a260526540b29692a3b9a2a940b29692a390a3b9a2a940b296b9a2b29671a4a75492a390a3a253b9a292a032a06490a940b2a692a390a3a253a051a341a940a640a154a05443514051 0 5 (199097247445224) box22706_15_gram74 box22706_15_gram75
private theorem box22706_15_gram73_checked : box22706_15_gram73.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram73_run box22706_15_gram73_left_eq box22706_15_gram73_right_eq box22706_15_gram74_checked box22706_15_gram75_checked

def box22706_15_gram69 : Tree 12 := .split 1 0x5310 4 5 (96111810687897) box22706_15_gram70 box22706_15_gram73
theorem box22706_15_gram69_checked : box22706_15_gram69.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram69_run box22706_15_gram69_left_eq box22706_15_gram69_right_eq box22706_15_gram70_checked box22706_15_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
