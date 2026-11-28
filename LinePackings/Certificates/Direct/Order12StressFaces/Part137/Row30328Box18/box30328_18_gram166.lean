module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram130_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram166_run0 : Option (Grid 12) := box30328_18_gram166_run0Rows.map Grid.ofRows
private theorem box30328_18_gram166_run0_eq : (box30328_18_gram130_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram166_run0 := by decide +kernel

private theorem box30328_18_gram166_run : box30328_18_gram130_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram166_run0 :=
  box30328_18_gram166_run0_eq

private def box30328_18_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram166_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram166_left : Option (Grid 12) := box30328_18_gram166_leftRows.map Grid.ofRows
private theorem box30328_18_gram166_left_eq : splitChild? row30328Orientation.signs box30328_18_gram166_run0 0 0 0 7 (92309950884086) false = box30328_18_gram166_left := by decide +kernel

private def box30328_18_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram166_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram166_right : Option (Grid 12) := box30328_18_gram166_rightRows.map Grid.ofRows
private theorem box30328_18_gram166_right_eq : splitChild? row30328Orientation.signs box30328_18_gram166_run0 0 0 0 7 (92309950884086) true = box30328_18_gram166_right := by decide +kernel

private theorem box30328_18_gram167_run : box30328_18_gram166_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram166_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram166_left

private def box30328_18_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram166_left 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram167_left : Option (Grid 12) := box30328_18_gram167_leftRows.map Grid.ofRows
private theorem box30328_18_gram167_left_eq : splitChild? row30328Orientation.signs box30328_18_gram166_left 0 0 5 7 (-185923450892641) false = box30328_18_gram167_left := by decide +kernel

private def box30328_18_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram166_left 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram167_right : Option (Grid 12) := box30328_18_gram167_rightRows.map Grid.ofRows
private theorem box30328_18_gram167_right_eq : splitChild? row30328Orientation.signs box30328_18_gram166_left 0 0 5 7 (-185923450892641) true = box30328_18_gram167_right := by decide +kernel

private def box30328_18_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram167_left.bind (run row30328Orientation.signs 13 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram168_run0 : Option (Grid 12) := box30328_18_gram168_run0Rows.map Grid.ofRows
private theorem box30328_18_gram168_run0_eq : (box30328_18_gram167_left.bind (run row30328Orientation.signs 13 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_18_gram168_run0 := by decide +kernel

private theorem box30328_18_gram168_run : box30328_18_gram167_left.bind (run row30328Orientation.signs 13 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_18_gram168_run0 :=
  box30328_18_gram168_run0_eq

private def box30328_18_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram168_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram168_left : Option (Grid 12) := box30328_18_gram168_leftRows.map Grid.ofRows
private theorem box30328_18_gram168_left_eq : splitChild? row30328Orientation.signs box30328_18_gram168_run0 0 0 0 5 (149803737569230) false = box30328_18_gram168_left := by decide +kernel

private def box30328_18_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram168_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram168_right : Option (Grid 12) := box30328_18_gram168_rightRows.map Grid.ofRows
private theorem box30328_18_gram168_right_eq : splitChild? row30328Orientation.signs box30328_18_gram168_run0 0 0 0 5 (149803737569230) true = box30328_18_gram168_right := by decide +kernel

private def box30328_18_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram168_left.bind (run row30328Orientation.signs 12 0x31b7a8b5a0b5b0a571b0b3a0ba70a370a0b5b052a0512150))).map Grid.toRows)
private def box30328_18_gram169_run0 : Option (Grid 12) := box30328_18_gram169_run0Rows.map Grid.ofRows
private theorem box30328_18_gram169_run0_eq : (box30328_18_gram168_left.bind (run row30328Orientation.signs 12 0x31b7a8b5a0b5b0a571b0b3a0ba70a370a0b5b052a0512150)) = box30328_18_gram169_run0 := by decide +kernel

private theorem box30328_18_gram169_run : box30328_18_gram168_left.bind (run row30328Orientation.signs 12 0x31b7a8b5a0b5b0a571b0b3a0ba70a370a0b5b052a0512150) = box30328_18_gram169_run0 :=
  box30328_18_gram169_run0_eq

private def box30328_18_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram169_run0 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram169_left : Option (Grid 12) := box30328_18_gram169_leftRows.map Grid.ofRows
private theorem box30328_18_gram169_left_eq : splitChild? row30328Orientation.signs box30328_18_gram169_run0 0 0 0 7 (80811193547057) false = box30328_18_gram169_left := by decide +kernel

private def box30328_18_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram169_run0 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram169_right : Option (Grid 12) := box30328_18_gram169_rightRows.map Grid.ofRows
private theorem box30328_18_gram169_right_eq : splitChild? row30328Orientation.signs box30328_18_gram169_run0 0 0 0 7 (80811193547057) true = box30328_18_gram169_right := by decide +kernel

private def box30328_18_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram169_left.bind (run row30328Orientation.signs 32 0x918498729172873297a08130825390a2805282b692a68653a253a672a372637286b1a6b076b065b071b0b2a05310321053b7a0b5b0a565b261726072b27172a0ba70b3703170))).map Grid.toRows)
private def box30328_18_gram170_run0 : Option (Grid 12) := box30328_18_gram170_run0Rows.map Grid.ofRows
private theorem box30328_18_gram170_run0_eq : (box30328_18_gram169_left.bind (run row30328Orientation.signs 32 0x918498729172873297a08130825390a2805282b692a68653a253a672a372637286b1a6b076b065b071b0b2a05310321053b7a0b5b0a565b261726072b27172a0ba70b3703170)) = box30328_18_gram170_run0 := by decide +kernel

private def box30328_18_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram170_run0.bind (run row30328Orientation.signs 3 0x918498729172))).map Grid.toRows)
private def box30328_18_gram170_run32 : Option (Grid 12) := box30328_18_gram170_run32Rows.map Grid.ofRows
private theorem box30328_18_gram170_run32_eq : (box30328_18_gram170_run0.bind (run row30328Orientation.signs 3 0x918498729172)) = box30328_18_gram170_run32 := by decide +kernel

private theorem box30328_18_gram170_run : box30328_18_gram169_left.bind (run row30328Orientation.signs 35 0x918498729172873297a08130825390a2805282b692a68653a253a672a372637286b1a6b076b065b071b0b2a05310321053b7a0b5b0a565b261726072b27172a0ba70b3703170) = box30328_18_gram170_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x918498729172873297a08130825390a2805282b692a68653a253a672a372637286b1a6b076b065b071b0b2a05310321053b7a0b5b0a565b261726072b27172a0ba70b3703170 box30328_18_gram170_run0_eq (box30328_18_gram170_run32_eq)

def box30328_18_gram170 : Tree 12 := .close 35 0x918498729172873297a08130825390a2805282b692a68653a253a672a372637286b1a6b076b065b071b0b2a05310321053b7a0b5b0a565b261726072b27172a0ba70b3703170
private theorem box30328_18_gram170_checked : box30328_18_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram170_run (by decide +kernel)

private def box30328_18_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram169_right.bind (run row30328Orientation.signs 21 0x63b886a0a853a3726072a6b072a0a2538253a672a372607272a08230807387535310321053b7b3703170))).map Grid.toRows)
private def box30328_18_gram171_run0 : Option (Grid 12) := box30328_18_gram171_run0Rows.map Grid.ofRows
private theorem box30328_18_gram171_run0_eq : (box30328_18_gram169_right.bind (run row30328Orientation.signs 21 0x63b886a0a853a3726072a6b072a0a2538253a672a372607272a08230807387535310321053b7b3703170)) = box30328_18_gram171_run0 := by decide +kernel

private theorem box30328_18_gram171_run : box30328_18_gram169_right.bind (run row30328Orientation.signs 21 0x63b886a0a853a3726072a6b072a0a2538253a672a372607272a08230807387535310321053b7b3703170) = box30328_18_gram171_run0 :=
  box30328_18_gram171_run0_eq

private def box30328_18_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram171_run0 0 0 5 7 (-196610487573508) false).map Grid.toRows)
private def box30328_18_gram171_left : Option (Grid 12) := box30328_18_gram171_leftRows.map Grid.ofRows
private theorem box30328_18_gram171_left_eq : splitChild? row30328Orientation.signs box30328_18_gram171_run0 0 0 5 7 (-196610487573508) false = box30328_18_gram171_left := by decide +kernel

private def box30328_18_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram171_run0 0 0 5 7 (-196610487573508) true).map Grid.toRows)
private def box30328_18_gram171_right : Option (Grid 12) := box30328_18_gram171_rightRows.map Grid.ofRows
private theorem box30328_18_gram171_right_eq : splitChild? row30328Orientation.signs box30328_18_gram171_run0 0 0 5 7 (-196610487573508) true = box30328_18_gram171_right := by decide +kernel

private def box30328_18_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram171_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram172_run0 : Option (Grid 12) := box30328_18_gram172_run0Rows.map Grid.ofRows
private theorem box30328_18_gram172_run0_eq : (box30328_18_gram171_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram172_run0 := by decide +kernel

private theorem box30328_18_gram172_run : box30328_18_gram171_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram172_run0 :=
  box30328_18_gram172_run0_eq

def box30328_18_gram172 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram172_checked : box30328_18_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram171_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram172_run (by decide +kernel)

private def box30328_18_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram171_right.bind (run row30328Orientation.signs 32 0x7320728632868276327676b572b56385b2656583865382535382637287328532653272a05310321063b831b782b665838653a2536572a372637265b071b065a072a0317072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram173_run0 : Option (Grid 12) := box30328_18_gram173_run0Rows.map Grid.ofRows
private theorem box30328_18_gram173_run0_eq : (box30328_18_gram171_right.bind (run row30328Orientation.signs 32 0x7320728632868276327676b572b56385b2656583865382535382637287328532653272a05310321063b831b782b665838653a2536572a372637265b071b065a072a0317072b5a0b571a5b0a5ba75)) = box30328_18_gram173_run0 := by decide +kernel

private def box30328_18_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram173_run0.bind (run row30328Orientation.signs 7 0x7320728632868276327676b572b5))).map Grid.toRows)
private def box30328_18_gram173_run32 : Option (Grid 12) := box30328_18_gram173_run32Rows.map Grid.ofRows
private theorem box30328_18_gram173_run32_eq : (box30328_18_gram173_run0.bind (run row30328Orientation.signs 7 0x7320728632868276327676b572b5)) = box30328_18_gram173_run32 := by decide +kernel

private theorem box30328_18_gram173_run : box30328_18_gram171_right.bind (run row30328Orientation.signs 39 0x7320728632868276327676b572b56385b2656583865382535382637287328532653272a05310321063b831b782b665838653a2536572a372637265b071b065a072a0317072b5a0b571a5b0a5ba75) = box30328_18_gram173_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x7320728632868276327676b572b56385b2656583865382535382637287328532653272a05310321063b831b782b665838653a2536572a372637265b071b065a072a0317072b5a0b571a5b0a5ba75 box30328_18_gram173_run0_eq (box30328_18_gram173_run32_eq)

def box30328_18_gram173 : Tree 12 := .close 39 0x7320728632868276327676b572b56385b2656583865382535382637287328532653272a05310321063b831b782b665838653a2536572a372637265b071b065a072a0317072b5a0b571a5b0a5ba75
private theorem box30328_18_gram173_checked : box30328_18_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram171_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram173_run (by decide +kernel)

def box30328_18_gram171 : Tree 12 := .split 21 0x63b886a0a853a3726072a6b072a0a2538253a672a372607272a08230807387535310321053b7b3703170 5 7 (-196610487573508) box30328_18_gram172 box30328_18_gram173
private theorem box30328_18_gram171_checked : box30328_18_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram171_run box30328_18_gram171_left_eq box30328_18_gram171_right_eq box30328_18_gram172_checked box30328_18_gram173_checked

def box30328_18_gram169 : Tree 12 := .split 12 0x31b7a8b5a0b5b0a571b0b3a0ba70a370a0b5b052a0512150 0 7 (80811193547057) box30328_18_gram170 box30328_18_gram171
private theorem box30328_18_gram169_checked : box30328_18_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram168_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram169_run box30328_18_gram169_left_eq box30328_18_gram169_right_eq box30328_18_gram170_checked box30328_18_gram171_checked

private def box30328_18_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram168_right.bind (run row30328Orientation.signs 13 0xb0a565b2b052a051a1b0b3a0b2a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_18_gram174_run0 : Option (Grid 12) := box30328_18_gram174_run0Rows.map Grid.ofRows
private theorem box30328_18_gram174_run0_eq : (box30328_18_gram168_right.bind (run row30328Orientation.signs 13 0xb0a565b2b052a051a1b0b3a0b2a0a370a0b5b0a5b052a0512150)) = box30328_18_gram174_run0 := by decide +kernel

private theorem box30328_18_gram174_run : box30328_18_gram168_right.bind (run row30328Orientation.signs 13 0xb0a565b2b052a051a1b0b3a0b2a0a370a0b5b0a5b052a0512150) = box30328_18_gram174_run0 :=
  box30328_18_gram174_run0_eq

private def box30328_18_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram174_run0 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram174_left : Option (Grid 12) := box30328_18_gram174_leftRows.map Grid.ofRows
private theorem box30328_18_gram174_left_eq : splitChild? row30328Orientation.signs box30328_18_gram174_run0 0 0 0 7 (80811193547057) false = box30328_18_gram174_left := by decide +kernel

private def box30328_18_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram174_run0 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram174_right : Option (Grid 12) := box30328_18_gram174_rightRows.map Grid.ofRows
private theorem box30328_18_gram174_right_eq : splitChild? row30328Orientation.signs box30328_18_gram174_run0 0 0 0 7 (80811193547057) true = box30328_18_gram174_right := by decide +kernel

private def box30328_18_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram174_left.bind (run row30328Orientation.signs 32 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba53b792a6b0a5a853a6726072b052a051a6b0a1b0b2a072a0ba70b370a3703170ba5053b731b7a8b5a0b5b0a56072b052b271a051a1b071b072a0ba70b3705370))).map Grid.toRows)
private def box30328_18_gram175_run0 : Option (Grid 12) := box30328_18_gram175_run0Rows.map Grid.ofRows
private theorem box30328_18_gram175_run0_eq : (box30328_18_gram174_left.bind (run row30328Orientation.signs 32 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba53b792a6b0a5a853a6726072b052a051a6b0a1b0b2a072a0ba70b370a3703170ba5053b731b7a8b5a0b5b0a56072b052b271a051a1b071b072a0ba70b3705370)) = box30328_18_gram175_run0 := by decide +kernel

private def box30328_18_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram175_run0.bind (run row30328Orientation.signs 32 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba))).map Grid.toRows)
private def box30328_18_gram175_run32 : Option (Grid 12) := box30328_18_gram175_run32Rows.map Grid.ofRows
private theorem box30328_18_gram175_run32_eq : (box30328_18_gram175_run0.bind (run row30328Orientation.signs 32 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba)) = box30328_18_gram175_run32 := by decide +kernel

private def box30328_18_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram175_run32.bind (run row30328Orientation.signs 25 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a2538253))).map Grid.toRows)
private def box30328_18_gram175_run64 : Option (Grid 12) := box30328_18_gram175_run64Rows.map Grid.ofRows
private theorem box30328_18_gram175_run64_eq : (box30328_18_gram175_run32.bind (run row30328Orientation.signs 25 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a2538253)) = box30328_18_gram175_run64 := by decide +kernel

private theorem box30328_18_gram175_run : box30328_18_gram174_left.bind (run row30328Orientation.signs 89 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba53b792a6b0a5a853a6726072b052a051a6b0a1b0b2a072a0ba70b370a3703170ba5053b731b7a8b5a0b5b0a56072b052b271a051a1b071b072a0ba70b3705370) = box30328_18_gram175_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba53b792a6b0a5a853a6726072b052a051a6b0a1b0b2a072a0ba70b370a3703170ba5053b731b7a8b5a0b5b0a56072b052b271a051a1b071b072a0ba70b3705370 box30328_18_gram175_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba box30328_18_gram175_run32_eq (box30328_18_gram175_run64_eq))

def box30328_18_gram175 : Tree 12 := .close 89 0x618771868194865353829872917261728532653287b071b097a072a08730813061a963b882b692a6a0b5b0a58653a253825390a2a672a3729172b05280526532a051a6b0a1b071b063b853b782b6a0b5b0a58273807387538653a25397a2a37265b0b2a072a0ba70b37063705310321086ba53b792a6b0a5a853a6726072b052a051a6b0a1b0b2a072a0ba70b370a3703170ba5053b731b7a8b5a0b5b0a56072b052b271a051a1b071b072a0ba70b3705370
private theorem box30328_18_gram175_checked : box30328_18_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram174_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram175_run (by decide +kernel)

private def box30328_18_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram174_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram176_run0 : Option (Grid 12) := box30328_18_gram176_run0Rows.map Grid.ofRows
private theorem box30328_18_gram176_run0_eq : (box30328_18_gram174_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram176_run0 := by decide +kernel

private theorem box30328_18_gram176_run : box30328_18_gram174_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram176_run0 :=
  box30328_18_gram176_run0_eq

def box30328_18_gram176 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram176_checked : box30328_18_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram174_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram176_run (by decide +kernel)

def box30328_18_gram174 : Tree 12 := .split 13 0xb0a565b2b052a051a1b0b3a0b2a0a370a0b5b0a5b052a0512150 0 7 (80811193547057) box30328_18_gram175 box30328_18_gram176
private theorem box30328_18_gram174_checked : box30328_18_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram174_run box30328_18_gram174_left_eq box30328_18_gram174_right_eq box30328_18_gram175_checked box30328_18_gram176_checked

def box30328_18_gram168 : Tree 12 := .split 13 0x6372327072b571a5a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (149803737569230) box30328_18_gram169 box30328_18_gram174
private theorem box30328_18_gram168_checked : box30328_18_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram167_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram168_run box30328_18_gram168_left_eq box30328_18_gram168_right_eq box30328_18_gram169_checked box30328_18_gram174_checked

private def box30328_18_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram167_right.bind (run row30328Orientation.signs 32 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram177_run0 : Option (Grid 12) := box30328_18_gram177_run0Rows.map Grid.ofRows
private theorem box30328_18_gram177_run0_eq : (box30328_18_gram167_right.bind (run row30328Orientation.signs 32 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_18_gram177_run0 := by decide +kernel

private def box30328_18_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram177_run0.bind (run row30328Orientation.signs 32 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_18_gram177_run32 : Option (Grid 12) := box30328_18_gram177_run32Rows.map Grid.ofRows
private theorem box30328_18_gram177_run32_eq : (box30328_18_gram177_run0.bind (run row30328Orientation.signs 32 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b0)) = box30328_18_gram177_run32 := by decide +kernel

private def box30328_18_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram177_run32.bind (run row30328Orientation.signs 20 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071))).map Grid.toRows)
private def box30328_18_gram177_run64 : Option (Grid 12) := box30328_18_gram177_run64Rows.map Grid.ofRows
private theorem box30328_18_gram177_run64_eq : (box30328_18_gram177_run32.bind (run row30328Orientation.signs 20 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071)) = box30328_18_gram177_run64 := by decide +kernel

private theorem box30328_18_gram177_run : box30328_18_gram167_right.bind (run row30328Orientation.signs 84 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_18_gram177_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75 box30328_18_gram177_run0_eq (run_from_eq row30328Orientation.signs 32 20 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b0 box30328_18_gram177_run32_eq (box30328_18_gram177_run64_eq))

private def box30328_18_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram177_run64 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram177_left : Option (Grid 12) := box30328_18_gram177_leftRows.map Grid.ofRows
private theorem box30328_18_gram177_left_eq : splitChild? row30328Orientation.signs box30328_18_gram177_run64 0 0 0 5 (149803737569230) false = box30328_18_gram177_left := by decide +kernel

private def box30328_18_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram177_run64 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram177_right : Option (Grid 12) := box30328_18_gram177_rightRows.map Grid.ofRows
private theorem box30328_18_gram177_right_eq : splitChild? row30328Orientation.signs box30328_18_gram177_run64 0 0 0 5 (149803737569230) true = box30328_18_gram177_right := by decide +kernel

private def box30328_18_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram177_left.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a082b692a68653a25390a2a672a3726372a072a6b065b071b05310321063b831b792a68673b271b071a6b071b072a0ba70b370a27087656372b052a05165b02150))).map Grid.toRows)
private def box30328_18_gram178_run0 : Option (Grid 12) := box30328_18_gram178_run0Rows.map Grid.ofRows
private theorem box30328_18_gram178_run0_eq : (box30328_18_gram177_left.bind (run row30328Orientation.signs 32 0x9184987291728172873297a072a032a082b692a68653a25390a2a672a3726372a072a6b065b071b05310321063b831b792a68673b271b071a6b071b072a0ba70b370a27087656372b052a05165b02150)) = box30328_18_gram178_run0 := by decide +kernel

private def box30328_18_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram178_run0.bind (run row30328Orientation.signs 8 0x9184987291728172873297a072a032a0))).map Grid.toRows)
private def box30328_18_gram178_run32 : Option (Grid 12) := box30328_18_gram178_run32Rows.map Grid.ofRows
private theorem box30328_18_gram178_run32_eq : (box30328_18_gram178_run0.bind (run row30328Orientation.signs 8 0x9184987291728172873297a072a032a0)) = box30328_18_gram178_run32 := by decide +kernel

private theorem box30328_18_gram178_run : box30328_18_gram177_left.bind (run row30328Orientation.signs 40 0x9184987291728172873297a072a032a082b692a68653a25390a2a672a3726372a072a6b065b071b05310321063b831b792a68673b271b071a6b071b072a0ba70b370a27087656372b052a05165b02150) = box30328_18_gram178_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x9184987291728172873297a072a032a082b692a68653a25390a2a672a3726372a072a6b065b071b05310321063b831b792a68673b271b071a6b071b072a0ba70b370a27087656372b052a05165b02150 box30328_18_gram178_run0_eq (box30328_18_gram178_run32_eq)

def box30328_18_gram178 : Tree 12 := .close 40 0x9184987291728172873297a072a032a082b692a68653a25390a2a672a3726372a072a6b065b071b05310321063b831b792a68673b271b071a6b071b072a0ba70b370a27087656372b052a05165b02150
private theorem box30328_18_gram178_checked : box30328_18_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram178_run (by decide +kernel)

private def box30328_18_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram177_right.bind (run row30328Orientation.signs 32 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b792a6a253a672a372a172a0726072b052b271b071a051a6b071b086a072a032a0b37082738073a8538753a253a372a172b052b271a051a1b072a032a021505310))).map Grid.toRows)
private def box30328_18_gram179_run0 : Option (Grid 12) := box30328_18_gram179_run0Rows.map Grid.ofRows
private theorem box30328_18_gram179_run0_eq : (box30328_18_gram177_right.bind (run row30328Orientation.signs 32 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b792a6a253a672a372a172a0726072b052b271b071a051a6b071b086a072a032a0b37082738073a8538753a253a372a172b052b271a051a1b072a032a021505310)) = box30328_18_gram179_run0 := by decide +kernel

private def box30328_18_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram179_run0.bind (run row30328Orientation.signs 32 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b7))).map Grid.toRows)
private def box30328_18_gram179_run32 : Option (Grid 12) := box30328_18_gram179_run32Rows.map Grid.ofRows
private theorem box30328_18_gram179_run32_eq : (box30328_18_gram179_run0.bind (run row30328Orientation.signs 32 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b7)) = box30328_18_gram179_run32 := by decide +kernel

private def box30328_18_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram179_run32.bind (run row30328Orientation.signs 22 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a072607287628732))).map Grid.toRows)
private def box30328_18_gram179_run64 : Option (Grid 12) := box30328_18_gram179_run64Rows.map Grid.ofRows
private theorem box30328_18_gram179_run64_eq : (box30328_18_gram179_run32.bind (run row30328Orientation.signs 22 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a072607287628732)) = box30328_18_gram179_run64 := by decide +kernel

private theorem box30328_18_gram179_run : box30328_18_gram177_right.bind (run row30328Orientation.signs 86 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b792a6a253a672a372a172a0726072b052b271b071a051a6b071b086a072a032a0b37082738073a8538753a253a372a172b052b271a051a1b072a032a021505310) = box30328_18_gram179_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b792a6a253a672a372a172a0726072b052b271b071a051a6b071b086a072a032a0b37082738073a8538753a253a372a172b052b271a051a1b072a032a021505310 box30328_18_gram179_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b7 box30328_18_gram179_run32_eq (box30328_18_gram179_run64_eq))

def box30328_18_gram179 : Tree 12 := .close 86 0x632132a0316061a96385918465838653a25353829872a672a3726372a172917281726172a07260728762873285326532a051a6b071b072a032a063b882b692a68653a253825397a2a6726572a3726372a172a0726072b052b271b071a051a6b065b071b072a032a063b853b792a6a253a672a372a172a0726072b052b271b071a051a6b071b086a072a032a0b37082738073a8538753a253a372a172b052b271a051a1b072a032a021505310
private theorem box30328_18_gram179_checked : box30328_18_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram177_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram179_run (by decide +kernel)

def box30328_18_gram177 : Tree 12 := .split 84 0xa8b753b7b3708753a672a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a05132a05310a372a1b071b065a0b2a072a032a03170a3723172a072b052b071a051a6b0a1b071b0b3a0b2a072a032a0a372a0726072b052b271b071a051a1b071b072a032a0a37072b571a5a172a072b052b271b071a051a1b071b0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (149803737569230) box30328_18_gram178 box30328_18_gram179
private theorem box30328_18_gram177_checked : box30328_18_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram177_run box30328_18_gram177_left_eq box30328_18_gram177_right_eq box30328_18_gram178_checked box30328_18_gram179_checked

def box30328_18_gram167 : Tree 12 := .split 0 0x0 5 7 (-185923450892641) box30328_18_gram168 box30328_18_gram177
private theorem box30328_18_gram167_checked : box30328_18_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram167_run box30328_18_gram167_left_eq box30328_18_gram167_right_eq box30328_18_gram168_checked box30328_18_gram177_checked

private def box30328_18_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram166_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_18_gram180_run0 : Option (Grid 12) := box30328_18_gram180_run0Rows.map Grid.ofRows
private theorem box30328_18_gram180_run0_eq : (box30328_18_gram166_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_18_gram180_run0 := by decide +kernel

private theorem box30328_18_gram180_run : box30328_18_gram166_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_18_gram180_run0 :=
  box30328_18_gram180_run0_eq

private def box30328_18_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram180_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram180_left : Option (Grid 12) := box30328_18_gram180_leftRows.map Grid.ofRows
private theorem box30328_18_gram180_left_eq : splitChild? row30328Orientation.signs box30328_18_gram180_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram180_left := by decide +kernel

private def box30328_18_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram180_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram180_right : Option (Grid 12) := box30328_18_gram180_rightRows.map Grid.ofRows
private theorem box30328_18_gram180_right_eq : splitChild? row30328Orientation.signs box30328_18_gram180_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram180_right := by decide +kernel

private def box30328_18_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram180_left.bind (run row30328Orientation.signs 6 0xa8b5ba75a172327072507150))).map Grid.toRows)
private def box30328_18_gram181_run0 : Option (Grid 12) := box30328_18_gram181_run0Rows.map Grid.ofRows
private theorem box30328_18_gram181_run0_eq : (box30328_18_gram180_left.bind (run row30328Orientation.signs 6 0xa8b5ba75a172327072507150)) = box30328_18_gram181_run0 := by decide +kernel

private theorem box30328_18_gram181_run : box30328_18_gram180_left.bind (run row30328Orientation.signs 6 0xa8b5ba75a172327072507150) = box30328_18_gram181_run0 :=
  box30328_18_gram181_run0_eq

private def box30328_18_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram181_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram181_left : Option (Grid 12) := box30328_18_gram181_leftRows.map Grid.ofRows
private theorem box30328_18_gram181_left_eq : splitChild? row30328Orientation.signs box30328_18_gram181_run0 0 0 0 5 (149803737569230) false = box30328_18_gram181_left := by decide +kernel

private def box30328_18_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram181_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram181_right : Option (Grid 12) := box30328_18_gram181_rightRows.map Grid.ofRows
private theorem box30328_18_gram181_right_eq : splitChild? row30328Orientation.signs box30328_18_gram181_run0 0 0 0 5 (149803737569230) true = box30328_18_gram181_right := by decide +kernel

private def box30328_18_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram181_left.bind (run row30328Orientation.signs 13 0xa37282a032a08230a0b58073a8538753a372b052b271a0515370))).map Grid.toRows)
private def box30328_18_gram182_run0 : Option (Grid 12) := box30328_18_gram182_run0Rows.map Grid.ofRows
private theorem box30328_18_gram182_run0_eq : (box30328_18_gram181_left.bind (run row30328Orientation.signs 13 0xa37282a032a08230a0b58073a8538753a372b052b271a0515370)) = box30328_18_gram182_run0 := by decide +kernel

private theorem box30328_18_gram182_run : box30328_18_gram181_left.bind (run row30328Orientation.signs 13 0xa37282a032a08230a0b58073a8538753a372b052b271a0515370) = box30328_18_gram182_run0 :=
  box30328_18_gram182_run0_eq

private def box30328_18_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram182_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram182_left : Option (Grid 12) := box30328_18_gram182_leftRows.map Grid.ofRows
private theorem box30328_18_gram182_left_eq : splitChild? row30328Orientation.signs box30328_18_gram182_run0 0 0 0 7 (103808708221115) false = box30328_18_gram182_left := by decide +kernel

private def box30328_18_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram182_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram182_right : Option (Grid 12) := box30328_18_gram182_rightRows.map Grid.ofRows
private theorem box30328_18_gram182_right_eq : splitChild? row30328Orientation.signs box30328_18_gram182_run0 0 0 0 7 (103808708221115) true = box30328_18_gram182_right := by decide +kernel

private def box30328_18_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram182_left.bind (run row30328Orientation.signs 20 0x80738052875082b686728052873282b686a032a08073a85387538253a672a372607232a053707250))).map Grid.toRows)
private def box30328_18_gram183_run0 : Option (Grid 12) := box30328_18_gram183_run0Rows.map Grid.ofRows
private theorem box30328_18_gram183_run0_eq : (box30328_18_gram182_left.bind (run row30328Orientation.signs 20 0x80738052875082b686728052873282b686a032a08073a85387538253a672a372607232a053707250)) = box30328_18_gram183_run0 := by decide +kernel

private theorem box30328_18_gram183_run : box30328_18_gram182_left.bind (run row30328Orientation.signs 20 0x80738052875082b686728052873282b686a032a08073a85387538253a672a372607232a053707250) = box30328_18_gram183_run0 :=
  box30328_18_gram183_run0_eq

def box30328_18_gram183 : Tree 12 := .close 20 0x80738052875082b686728052873282b686a032a08073a85387538253a672a372607232a053707250
private theorem box30328_18_gram183_checked : box30328_18_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram183_run (by decide +kernel)

private def box30328_18_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram182_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram184_run0 : Option (Grid 12) := box30328_18_gram184_run0Rows.map Grid.ofRows
private theorem box30328_18_gram184_run0_eq : (box30328_18_gram182_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram184_run0 := by decide +kernel

private theorem box30328_18_gram184_run : box30328_18_gram182_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram184_run0 :=
  box30328_18_gram184_run0_eq

def box30328_18_gram184 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram184_checked : box30328_18_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram184_run (by decide +kernel)

def box30328_18_gram182 : Tree 12 := .split 13 0xa37282a032a08230a0b58073a8538753a372b052b271a0515370 0 7 (103808708221115) box30328_18_gram183 box30328_18_gram184
private theorem box30328_18_gram182_checked : box30328_18_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram182_run box30328_18_gram182_left_eq box30328_18_gram182_right_eq box30328_18_gram183_checked box30328_18_gram184_checked

private def box30328_18_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram181_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram185_run0 : Option (Grid 12) := box30328_18_gram185_run0Rows.map Grid.ofRows
private theorem box30328_18_gram185_run0_eq : (box30328_18_gram181_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram185_run0 := by decide +kernel

private theorem box30328_18_gram185_run : box30328_18_gram181_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram185_run0 :=
  box30328_18_gram185_run0_eq

def box30328_18_gram185 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram185_checked : box30328_18_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram181_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram185_run (by decide +kernel)

def box30328_18_gram181 : Tree 12 := .split 6 0xa8b5ba75a172327072507150 0 5 (149803737569230) box30328_18_gram182 box30328_18_gram185
private theorem box30328_18_gram181_checked : box30328_18_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram181_run box30328_18_gram181_left_eq box30328_18_gram181_right_eq box30328_18_gram182_checked box30328_18_gram185_checked

private def box30328_18_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram180_right.bind (run row30328Orientation.signs 29 0xa37072b571a56372a051a1b0b2a072b5a0b5b052a051a1b0b2a072a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram186_run0 : Option (Grid 12) := box30328_18_gram186_run0Rows.map Grid.ofRows
private theorem box30328_18_gram186_run0_eq : (box30328_18_gram180_right.bind (run row30328Orientation.signs 29 0xa37072b571a56372a051a1b0b2a072b5a0b5b052a051a1b0b2a072a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_18_gram186_run0 := by decide +kernel

private theorem box30328_18_gram186_run : box30328_18_gram180_right.bind (run row30328Orientation.signs 29 0xa37072b571a56372a051a1b0b2a072b5a0b5b052a051a1b0b2a072a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_18_gram186_run0 :=
  box30328_18_gram186_run0_eq

private def box30328_18_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram186_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram186_left : Option (Grid 12) := box30328_18_gram186_leftRows.map Grid.ofRows
private theorem box30328_18_gram186_left_eq : splitChild? row30328Orientation.signs box30328_18_gram186_run0 0 0 0 5 (149803737569230) false = box30328_18_gram186_left := by decide +kernel

private def box30328_18_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram186_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram186_right : Option (Grid 12) := box30328_18_gram186_rightRows.map Grid.ofRows
private theorem box30328_18_gram186_right_eq : splitChild? row30328Orientation.signs box30328_18_gram186_run0 0 0 0 5 (149803737569230) true = box30328_18_gram186_right := by decide +kernel

private def box30328_18_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram186_left.bind (run row30328Orientation.signs 16 0x317232a0a37232a0a37271b0b3a072a03120a0b5b0a5a372b052a05132a02150))).map Grid.toRows)
private def box30328_18_gram187_run0 : Option (Grid 12) := box30328_18_gram187_run0Rows.map Grid.ofRows
private theorem box30328_18_gram187_run0_eq : (box30328_18_gram186_left.bind (run row30328Orientation.signs 16 0x317232a0a37232a0a37271b0b3a072a03120a0b5b0a5a372b052a05132a02150)) = box30328_18_gram187_run0 := by decide +kernel

private theorem box30328_18_gram187_run : box30328_18_gram186_left.bind (run row30328Orientation.signs 16 0x317232a0a37232a0a37271b0b3a072a03120a0b5b0a5a372b052a05132a02150) = box30328_18_gram187_run0 :=
  box30328_18_gram187_run0_eq

private def box30328_18_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram187_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram187_left : Option (Grid 12) := box30328_18_gram187_leftRows.map Grid.ofRows
private theorem box30328_18_gram187_left_eq : splitChild? row30328Orientation.signs box30328_18_gram187_run0 0 0 0 7 (103808708221115) false = box30328_18_gram187_left := by decide +kernel

private def box30328_18_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram187_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram187_right : Option (Grid 12) := box30328_18_gram187_rightRows.map Grid.ofRows
private theorem box30328_18_gram187_right_eq : splitChild? row30328Orientation.signs box30328_18_gram187_run0 0 0 0 7 (103808708221115) true = box30328_18_gram187_right := by decide +kernel

private def box30328_18_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram187_left.bind (run row30328Orientation.signs 32 0x80738052876060b882b680b68673807363726072876286a072a063b882b6a8538253a672a3728670a8b753b787b3827380738753b370531032106072b07171b03170))).map Grid.toRows)
private def box30328_18_gram188_run0 : Option (Grid 12) := box30328_18_gram188_run0Rows.map Grid.ofRows
private theorem box30328_18_gram188_run0_eq : (box30328_18_gram187_left.bind (run row30328Orientation.signs 32 0x80738052876060b882b680b68673807363726072876286a072a063b882b6a8538253a672a3728670a8b753b787b3827380738753b370531032106072b07171b03170)) = box30328_18_gram188_run0 := by decide +kernel

private def box30328_18_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram188_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_18_gram188_run32 : Option (Grid 12) := box30328_18_gram188_run32Rows.map Grid.ofRows
private theorem box30328_18_gram188_run32_eq : (box30328_18_gram188_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_18_gram188_run32 := by decide +kernel

private theorem box30328_18_gram188_run : box30328_18_gram187_left.bind (run row30328Orientation.signs 33 0x80738052876060b882b680b68673807363726072876286a072a063b882b6a8538253a672a3728670a8b753b787b3827380738753b370531032106072b07171b03170) = box30328_18_gram188_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x80738052876060b882b680b68673807363726072876286a072a063b882b6a8538253a672a3728670a8b753b787b3827380738753b370531032106072b07171b03170 box30328_18_gram188_run0_eq (box30328_18_gram188_run32_eq)

def box30328_18_gram188 : Tree 12 := .close 33 0x80738052876060b882b680b68673807363726072876286a072a063b882b6a8538253a672a3728670a8b753b787b3827380738753b370531032106072b07171b03170
private theorem box30328_18_gram188_checked : box30328_18_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram187_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram188_run (by decide +kernel)

private def box30328_18_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram187_right.bind (run row30328Orientation.signs 9 0xa8b782308073875353103210b37031707230))).map Grid.toRows)
private def box30328_18_gram189_run0 : Option (Grid 12) := box30328_18_gram189_run0Rows.map Grid.ofRows
private theorem box30328_18_gram189_run0_eq : (box30328_18_gram187_right.bind (run row30328Orientation.signs 9 0xa8b782308073875353103210b37031707230)) = box30328_18_gram189_run0 := by decide +kernel

private theorem box30328_18_gram189_run : box30328_18_gram187_right.bind (run row30328Orientation.signs 9 0xa8b782308073875353103210b37031707230) = box30328_18_gram189_run0 :=
  box30328_18_gram189_run0_eq

private def box30328_18_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram189_run0 0 0 5 7 (-175236414211775) false).map Grid.toRows)
private def box30328_18_gram189_left : Option (Grid 12) := box30328_18_gram189_leftRows.map Grid.ofRows
private theorem box30328_18_gram189_left_eq : splitChild? row30328Orientation.signs box30328_18_gram189_run0 0 0 5 7 (-175236414211775) false = box30328_18_gram189_left := by decide +kernel

private def box30328_18_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram189_run0 0 0 5 7 (-175236414211775) true).map Grid.toRows)
private def box30328_18_gram189_right : Option (Grid 12) := box30328_18_gram189_rightRows.map Grid.ofRows
private theorem box30328_18_gram189_right_eq : splitChild? row30328Orientation.signs box30328_18_gram189_run0 0 0 5 7 (-175236414211775) true = box30328_18_gram189_right := by decide +kernel

private def box30328_18_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram189_left.bind (run row30328Orientation.signs 18 0x60b880b680738762605286a0b0a5ba758073a85387538253a6726572a372607253707250))).map Grid.toRows)
private def box30328_18_gram190_run0 : Option (Grid 12) := box30328_18_gram190_run0Rows.map Grid.ofRows
private theorem box30328_18_gram190_run0_eq : (box30328_18_gram189_left.bind (run row30328Orientation.signs 18 0x60b880b680738762605286a0b0a5ba758073a85387538253a6726572a372607253707250)) = box30328_18_gram190_run0 := by decide +kernel

private theorem box30328_18_gram190_run : box30328_18_gram189_left.bind (run row30328Orientation.signs 18 0x60b880b680738762605286a0b0a5ba758073a85387538253a6726572a372607253707250) = box30328_18_gram190_run0 :=
  box30328_18_gram190_run0_eq

def box30328_18_gram190 : Tree 12 := .close 18 0x60b880b680738762605286a0b0a5ba758073a85387538253a6726572a372607253707250
private theorem box30328_18_gram190_checked : box30328_18_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram189_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram190_run (by decide +kernel)

private def box30328_18_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram189_right.bind (run row30328Orientation.signs 31 0x652060b880b66583807365726372876286a072a0321063b853b782b686738073a8538753a2538253a672a37263726072b370317053b772b571a5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram191_run0 : Option (Grid 12) := box30328_18_gram191_run0Rows.map Grid.ofRows
private theorem box30328_18_gram191_run0_eq : (box30328_18_gram189_right.bind (run row30328Orientation.signs 31 0x652060b880b66583807365726372876286a072a0321063b853b782b686738073a8538753a2538253a672a37263726072b370317053b772b571a5b0a5ba75)) = box30328_18_gram191_run0 := by decide +kernel

private theorem box30328_18_gram191_run : box30328_18_gram189_right.bind (run row30328Orientation.signs 31 0x652060b880b66583807365726372876286a072a0321063b853b782b686738073a8538753a2538253a672a37263726072b370317053b772b571a5b0a5ba75) = box30328_18_gram191_run0 :=
  box30328_18_gram191_run0_eq

def box30328_18_gram191 : Tree 12 := .close 31 0x652060b880b66583807365726372876286a072a0321063b853b782b686738073a8538753a2538253a672a37263726072b370317053b772b571a5b0a5ba75
private theorem box30328_18_gram191_checked : box30328_18_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram191_run (by decide +kernel)

def box30328_18_gram189 : Tree 12 := .split 9 0xa8b782308073875353103210b37031707230 5 7 (-175236414211775) box30328_18_gram190 box30328_18_gram191
private theorem box30328_18_gram189_checked : box30328_18_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram187_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram189_run box30328_18_gram189_left_eq box30328_18_gram189_right_eq box30328_18_gram190_checked box30328_18_gram191_checked

def box30328_18_gram187 : Tree 12 := .split 16 0x317232a0a37232a0a37271b0b3a072a03120a0b5b0a5a372b052a05132a02150 0 7 (103808708221115) box30328_18_gram188 box30328_18_gram189
private theorem box30328_18_gram187_checked : box30328_18_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram186_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram187_run box30328_18_gram187_left_eq box30328_18_gram187_right_eq box30328_18_gram188_checked box30328_18_gram189_checked

private def box30328_18_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram186_right.bind (run row30328Orientation.signs 25 0x317232a0a37232a0a37232a0a37232a0a372b3a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_18_gram192_run0 : Option (Grid 12) := box30328_18_gram192_run0Rows.map Grid.ofRows
private theorem box30328_18_gram192_run0_eq : (box30328_18_gram186_right.bind (run row30328Orientation.signs 25 0x317232a0a37232a0a37232a0a37232a0a372b3a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5b052a0512150)) = box30328_18_gram192_run0 := by decide +kernel

private theorem box30328_18_gram192_run : box30328_18_gram186_right.bind (run row30328Orientation.signs 25 0x317232a0a37232a0a37232a0a37232a0a372b3a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5b052a0512150) = box30328_18_gram192_run0 :=
  box30328_18_gram192_run0_eq

private def box30328_18_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram192_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram192_left : Option (Grid 12) := box30328_18_gram192_leftRows.map Grid.ofRows
private theorem box30328_18_gram192_left_eq : splitChild? row30328Orientation.signs box30328_18_gram192_run0 0 0 0 7 (103808708221115) false = box30328_18_gram192_left := by decide +kernel

private def box30328_18_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram192_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram192_right : Option (Grid 12) := box30328_18_gram192_rightRows.map Grid.ofRows
private theorem box30328_18_gram192_right_eq : splitChild? row30328Orientation.signs box30328_18_gram192_run0 0 0 0 7 (103808708221115) true = box30328_18_gram192_right := by decide +kernel

private def box30328_18_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram192_left.bind (run row30328Orientation.signs 26 0x80528532825082b680738653876280526532637063b882b682538670823080738753531032103170652053b7607271b072a0b370))).map Grid.toRows)
private def box30328_18_gram193_run0 : Option (Grid 12) := box30328_18_gram193_run0Rows.map Grid.ofRows
private theorem box30328_18_gram193_run0_eq : (box30328_18_gram192_left.bind (run row30328Orientation.signs 26 0x80528532825082b680738653876280526532637063b882b682538670823080738753531032103170652053b7607271b072a0b370)) = box30328_18_gram193_run0 := by decide +kernel

private theorem box30328_18_gram193_run : box30328_18_gram192_left.bind (run row30328Orientation.signs 26 0x80528532825082b680738653876280526532637063b882b682538670823080738753531032103170652053b7607271b072a0b370) = box30328_18_gram193_run0 :=
  box30328_18_gram193_run0_eq

def box30328_18_gram193 : Tree 12 := .close 26 0x80528532825082b680738653876280526532637063b882b682538670823080738753531032103170652053b7607271b072a0b370
private theorem box30328_18_gram193_checked : box30328_18_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram193_run (by decide +kernel)

private def box30328_18_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram192_right.bind (run row30328Orientation.signs 24 0x807387628052825082b68673807387628052637063b882b6825386708230321080738753607253703170725071507230))).map Grid.toRows)
private def box30328_18_gram194_run0 : Option (Grid 12) := box30328_18_gram194_run0Rows.map Grid.ofRows
private theorem box30328_18_gram194_run0_eq : (box30328_18_gram192_right.bind (run row30328Orientation.signs 24 0x807387628052825082b68673807387628052637063b882b6825386708230321080738753607253703170725071507230)) = box30328_18_gram194_run0 := by decide +kernel

private theorem box30328_18_gram194_run : box30328_18_gram192_right.bind (run row30328Orientation.signs 24 0x807387628052825082b68673807387628052637063b882b6825386708230321080738753607253703170725071507230) = box30328_18_gram194_run0 :=
  box30328_18_gram194_run0_eq

def box30328_18_gram194 : Tree 12 := .close 24 0x807387628052825082b68673807387628052637063b882b6825386708230321080738753607253703170725071507230
private theorem box30328_18_gram194_checked : box30328_18_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram194_run (by decide +kernel)

def box30328_18_gram192 : Tree 12 := .split 25 0x317232a0a37232a0a37232a0a37232a0a372b3a072a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b0a5b052a0512150 0 7 (103808708221115) box30328_18_gram193 box30328_18_gram194
private theorem box30328_18_gram192_checked : box30328_18_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram186_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram192_run box30328_18_gram192_left_eq box30328_18_gram192_right_eq box30328_18_gram193_checked box30328_18_gram194_checked

def box30328_18_gram186 : Tree 12 := .split 29 0xa37072b571a56372a051a1b0b2a072b5a0b5b052a051a1b0b2a072a03270a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (149803737569230) box30328_18_gram187 box30328_18_gram192
private theorem box30328_18_gram186_checked : box30328_18_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram186_run box30328_18_gram186_left_eq box30328_18_gram186_right_eq box30328_18_gram187_checked box30328_18_gram192_checked

def box30328_18_gram180 : Tree 12 := .split 1 0x7230 5 7 (-185923450892641) box30328_18_gram181 box30328_18_gram186
private theorem box30328_18_gram180_checked : box30328_18_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram180_run box30328_18_gram180_left_eq box30328_18_gram180_right_eq box30328_18_gram181_checked box30328_18_gram186_checked

def box30328_18_gram166 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram167 box30328_18_gram180
theorem box30328_18_gram166_checked : box30328_18_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram130_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram166_run box30328_18_gram166_left_eq box30328_18_gram166_right_eq box30328_18_gram167_checked box30328_18_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
