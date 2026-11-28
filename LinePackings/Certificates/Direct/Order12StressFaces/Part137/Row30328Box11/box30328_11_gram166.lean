module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram165_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram166_run0 : Option (Grid 12) := box30328_11_gram166_run0Rows.map Grid.ofRows
private theorem box30328_11_gram166_run0_eq : (box30328_11_gram165_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_11_gram166_run0 := by decide +kernel

private theorem box30328_11_gram166_run : box30328_11_gram165_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_11_gram166_run0 :=
  box30328_11_gram166_run0_eq

private def box30328_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram166_run0 0 0 0 5 (182694384847535) false).map Grid.toRows)
private def box30328_11_gram166_left : Option (Grid 12) := box30328_11_gram166_leftRows.map Grid.ofRows
private theorem box30328_11_gram166_left_eq : splitChild? row30328Orientation.signs box30328_11_gram166_run0 0 0 0 5 (182694384847535) false = box30328_11_gram166_left := by decide +kernel

private def box30328_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram166_run0 0 0 0 5 (182694384847535) true).map Grid.toRows)
private def box30328_11_gram166_right : Option (Grid 12) := box30328_11_gram166_rightRows.map Grid.ofRows
private theorem box30328_11_gram166_right_eq : splitChild? row30328Orientation.signs box30328_11_gram166_run0 0 0 0 5 (182694384847535) true = box30328_11_gram166_right := by decide +kernel

private def box30328_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram166_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_11_gram167_run0 : Option (Grid 12) := box30328_11_gram167_run0Rows.map Grid.ofRows
private theorem box30328_11_gram167_run0_eq : (box30328_11_gram166_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150)) = box30328_11_gram167_run0 := by decide +kernel

private theorem box30328_11_gram167_run : box30328_11_gram166_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150) = box30328_11_gram167_run0 :=
  box30328_11_gram167_run0_eq

private def box30328_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram167_run0 0 0 0 7 (42833702452090) false).map Grid.toRows)
private def box30328_11_gram167_left : Option (Grid 12) := box30328_11_gram167_leftRows.map Grid.ofRows
private theorem box30328_11_gram167_left_eq : splitChild? row30328Orientation.signs box30328_11_gram167_run0 0 0 0 7 (42833702452090) false = box30328_11_gram167_left := by decide +kernel

private def box30328_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram167_run0 0 0 0 7 (42833702452090) true).map Grid.toRows)
private def box30328_11_gram167_right : Option (Grid 12) := box30328_11_gram167_rightRows.map Grid.ofRows
private theorem box30328_11_gram167_right_eq : splitChild? row30328Orientation.signs box30328_11_gram167_run0 0 0 0 7 (42833702452090) true = box30328_11_gram167_right := by decide +kernel

private def box30328_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram167_left.bind (run row30328Orientation.signs 32 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b172b1b271b071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_11_gram168_run0 : Option (Grid 12) := box30328_11_gram168_run0Rows.map Grid.ofRows
private theorem box30328_11_gram168_run0_eq : (box30328_11_gram167_left.bind (run row30328Orientation.signs 32 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b172b1b271b071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120)) = box30328_11_gram168_run0 := by decide +kernel

private def box30328_11_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram168_run0.bind (run row30328Orientation.signs 10 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b172b1))).map Grid.toRows)
private def box30328_11_gram168_run32 : Option (Grid 12) := box30328_11_gram168_run32Rows.map Grid.ofRows
private theorem box30328_11_gram168_run32_eq : (box30328_11_gram168_run0.bind (run row30328Orientation.signs 10 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b172b1)) = box30328_11_gram168_run32 := by decide +kernel

private theorem box30328_11_gram168_run : box30328_11_gram167_left.bind (run row30328Orientation.signs 42 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b172b1b271b071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120) = box30328_11_gram168_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b172b1b271b071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120 box30328_11_gram168_run0_eq (box30328_11_gram168_run32_eq)

def box30328_11_gram168 : Tree 12 := .close 42 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b172b1b271b071a051ba21a1b071b072a0ba70a270b170217072b571a5a172a072b052b271b071a051a1b071b072a0ba70712072b571a5a172a072b052b27172a07120
private theorem box30328_11_gram168_checked : box30328_11_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram167_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram168_run (by decide +kernel)

private theorem box30328_11_gram169_run : box30328_11_gram167_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram167_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram167_right

private def box30328_11_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram167_right 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram169_left : Option (Grid 12) := box30328_11_gram169_leftRows.map Grid.ofRows
private theorem box30328_11_gram169_left_eq : splitChild? row30328Orientation.signs box30328_11_gram167_right 0 0 5 7 (-183854079001750) false = box30328_11_gram169_left := by decide +kernel

private def box30328_11_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram167_right 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram169_right : Option (Grid 12) := box30328_11_gram169_rightRows.map Grid.ofRows
private theorem box30328_11_gram169_right_eq : splitChild? row30328Orientation.signs box30328_11_gram167_right 0 0 5 7 (-183854079001750) true = box30328_11_gram169_right := by decide +kernel

private def box30328_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram169_left.bind (run row30328Orientation.signs 32 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a0726072b052b271b071a051ba21a6b0a1b071b072a072b571a5a0726072b052b271b071a051ba21a1b071b072a071a5b0a5b0a2a05121ba72b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram170_run0 : Option (Grid 12) := box30328_11_gram170_run0Rows.map Grid.ofRows
private theorem box30328_11_gram170_run0_eq : (box30328_11_gram169_left.bind (run row30328Orientation.signs 32 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a0726072b052b271b071a051ba21a6b0a1b071b072a072b571a5a0726072b052b271b071a051ba21a1b071b072a071a5b0a5b0a2a05121ba72b5a1b5a0b5b2a5ba75)) = box30328_11_gram170_run0 := by decide +kernel

private def box30328_11_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram170_run0.bind (run row30328Orientation.signs 32 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a072))).map Grid.toRows)
private def box30328_11_gram170_run32 : Option (Grid 12) := box30328_11_gram170_run32Rows.map Grid.ofRows
private theorem box30328_11_gram170_run32_eq : (box30328_11_gram170_run0.bind (run row30328Orientation.signs 32 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a072)) = box30328_11_gram170_run32 := by decide +kernel

private def box30328_11_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram170_run32.bind (run row30328Orientation.signs 32 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a6729172))).map Grid.toRows)
private def box30328_11_gram170_run64 : Option (Grid 12) := box30328_11_gram170_run64Rows.map Grid.ofRows
private theorem box30328_11_gram170_run64_eq : (box30328_11_gram170_run32.bind (run row30328Orientation.signs 32 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a6729172)) = box30328_11_gram170_run64 := by decide +kernel

private def box30328_11_gram170_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram170_run64.bind (run row30328Orientation.signs 13 0x60a990a790a69076a672a0726072607197617261a0517621a6b0))).map Grid.toRows)
private def box30328_11_gram170_run96 : Option (Grid 12) := box30328_11_gram170_run96Rows.map Grid.ofRows
private theorem box30328_11_gram170_run96_eq : (box30328_11_gram170_run64.bind (run row30328Orientation.signs 13 0x60a990a790a69076a672a0726072607197617261a0517621a6b0)) = box30328_11_gram170_run96 := by decide +kernel

private theorem box30328_11_gram170_run : box30328_11_gram169_left.bind (run row30328Orientation.signs 109 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a0726072b052b271b071a051ba21a6b0a1b071b072a072b571a5a0726072b052b271b071a051ba21a1b071b072a071a5b0a5b0a2a05121ba72b5a1b5a0b5b2a5ba75) = box30328_11_gram170_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a0726072b052b271b071a051ba21a6b0a1b071b072a072b571a5a0726072b052b271b071a051ba21a1b071b072a071a5b0a5b0a2a05121ba72b5a1b5a0b5b2a5ba75 box30328_11_gram170_run0_eq (run_from_eq row30328Orientation.signs 32 45 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a072 box30328_11_gram170_run32_eq (run_from_eq row30328Orientation.signs 32 13 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a6729172 box30328_11_gram170_run64_eq (box30328_11_gram170_run96_eq)))

def box30328_11_gram170 : Tree 12 := .close 109 0x60a990a790a69076a672a0726072607197617261a0517621a6b076b0a1b071b072a0ba7061a9917621766172a0726072b052b0716071a051ba21a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a990a790a2a67291726172a0726072b052b071a051ba21a6b076b0a1b071b0b2a072a0ba70a270b17092a697a2a0726072b052b071a051ba21a6b0a1b071b0b2a072a092a6a672a0726072b052b271b071a051ba21a6b0a1b071b072a072b571a5a0726072b052b271b071a051ba21a1b071b072a071a5b0a5b0a2a05121ba72b5a1b5a0b5b2a5ba75
private theorem box30328_11_gram170_checked : box30328_11_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram170_run (by decide +kernel)

private def box30328_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram169_right.bind (run row30328Orientation.signs 32 0x719697a291726172927176b071b097a072a0a2709276907697a290a2a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5a672b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram171_run0 : Option (Grid 12) := box30328_11_gram171_run0Rows.map Grid.ofRows
private theorem box30328_11_gram171_run0_eq : (box30328_11_gram169_right.bind (run row30328Orientation.signs 32 0x719697a291726172927176b071b097a072a0a2709276907697a290a2a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5a672b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_11_gram171_run0 := by decide +kernel

private def box30328_11_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram171_run0.bind (run row30328Orientation.signs 22 0x719697a291726172927176b071b097a072a0a2709276907697a290a2a0726072b052b271b071a051a1b071b0))).map Grid.toRows)
private def box30328_11_gram171_run32 : Option (Grid 12) := box30328_11_gram171_run32Rows.map Grid.ofRows
private theorem box30328_11_gram171_run32_eq : (box30328_11_gram171_run0.bind (run row30328Orientation.signs 22 0x719697a291726172927176b071b097a072a0a2709276907697a290a2a0726072b052b271b071a051a1b071b0)) = box30328_11_gram171_run32 := by decide +kernel

private theorem box30328_11_gram171_run : box30328_11_gram169_right.bind (run row30328Orientation.signs 54 0x719697a291726172927176b071b097a072a0a2709276907697a290a2a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5a672b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_11_gram171_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x719697a291726172927176b071b097a072a0a2709276907697a290a2a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5a672b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_11_gram171_run0_eq (box30328_11_gram171_run32_eq)

def box30328_11_gram171 : Tree 12 := .close 54 0x719697a291726172927176b071b097a072a0a2709276907697a290a2a0726072b052b271b071a051a1b071b072a0a270b170217092a672b571a5a672b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_11_gram171_checked : box30328_11_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram169_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram171_run (by decide +kernel)

def box30328_11_gram169 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram170 box30328_11_gram171
private theorem box30328_11_gram169_checked : box30328_11_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram169_run box30328_11_gram169_left_eq box30328_11_gram169_right_eq box30328_11_gram170_checked box30328_11_gram171_checked

def box30328_11_gram167 : Tree 12 := .split 6 0x6120a0b5b0a5b052a0512150 0 7 (42833702452090) box30328_11_gram168 box30328_11_gram169
private theorem box30328_11_gram167_checked : box30328_11_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram167_run box30328_11_gram167_left_eq box30328_11_gram167_right_eq box30328_11_gram168_checked box30328_11_gram169_checked

private def box30328_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram166_right.bind (run row30328Orientation.signs 6 0xa0516120a0b5a1b2b0522150))).map Grid.toRows)
private def box30328_11_gram172_run0 : Option (Grid 12) := box30328_11_gram172_run0Rows.map Grid.ofRows
private theorem box30328_11_gram172_run0_eq : (box30328_11_gram166_right.bind (run row30328Orientation.signs 6 0xa0516120a0b5a1b2b0522150)) = box30328_11_gram172_run0 := by decide +kernel

private theorem box30328_11_gram172_run : box30328_11_gram166_right.bind (run row30328Orientation.signs 6 0xa0516120a0b5a1b2b0522150) = box30328_11_gram172_run0 :=
  box30328_11_gram172_run0_eq

private def box30328_11_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram172_run0 0 0 0 7 (42833702452090) false).map Grid.toRows)
private def box30328_11_gram172_left : Option (Grid 12) := box30328_11_gram172_leftRows.map Grid.ofRows
private theorem box30328_11_gram172_left_eq : splitChild? row30328Orientation.signs box30328_11_gram172_run0 0 0 0 7 (42833702452090) false = box30328_11_gram172_left := by decide +kernel

private def box30328_11_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram172_run0 0 0 0 7 (42833702452090) true).map Grid.toRows)
private def box30328_11_gram172_right : Option (Grid 12) := box30328_11_gram172_rightRows.map Grid.ofRows
private theorem box30328_11_gram172_right_eq : splitChild? row30328Orientation.signs box30328_11_gram172_run0 0 0 0 7 (42833702452090) true = box30328_11_gram172_right := by decide +kernel

private def box30328_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram172_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_11_gram173_run0 : Option (Grid 12) := box30328_11_gram173_run0Rows.map Grid.ofRows
private theorem box30328_11_gram173_run0_eq : (box30328_11_gram172_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_11_gram173_run0 := by decide +kernel

private theorem box30328_11_gram173_run : box30328_11_gram172_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_11_gram173_run0 :=
  box30328_11_gram173_run0_eq

private def box30328_11_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram173_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram173_left : Option (Grid 12) := box30328_11_gram173_leftRows.map Grid.ofRows
private theorem box30328_11_gram173_left_eq : splitChild? row30328Orientation.signs box30328_11_gram173_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram173_left := by decide +kernel

private def box30328_11_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram173_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram173_right : Option (Grid 12) := box30328_11_gram173_rightRows.map Grid.ofRows
private theorem box30328_11_gram173_right_eq : splitChild? row30328Orientation.signs box30328_11_gram173_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram173_right := by decide +kernel

private def box30328_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram173_left.bind (run row30328Orientation.signs 32 0x10b771a2b0a2a172a2b172b1a0b1b27171b0b1702170721021ba71a2b0a2a172a2b172b1a0b1b271ba21a1b021707120721021ba72b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram174_run0 : Option (Grid 12) := box30328_11_gram174_run0Rows.map Grid.ofRows
private theorem box30328_11_gram174_run0_eq : (box30328_11_gram173_left.bind (run row30328Orientation.signs 32 0x10b771a2b0a2a172a2b172b1a0b1b27171b0b1702170721021ba71a2b0a2a172a2b172b1a0b1b271ba21a1b021707120721021ba72b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_11_gram174_run0 := by decide +kernel

private def box30328_11_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram174_run0.bind (run row30328Orientation.signs 12 0x10b771a2b0a2a172a2b172b1a0b1b27171b0b17021707210))).map Grid.toRows)
private def box30328_11_gram174_run32 : Option (Grid 12) := box30328_11_gram174_run32Rows.map Grid.ofRows
private theorem box30328_11_gram174_run32_eq : (box30328_11_gram174_run0.bind (run row30328Orientation.signs 12 0x10b771a2b0a2a172a2b172b1a0b1b27171b0b17021707210)) = box30328_11_gram174_run32 := by decide +kernel

private theorem box30328_11_gram174_run : box30328_11_gram173_left.bind (run row30328Orientation.signs 44 0x10b771a2b0a2a172a2b172b1a0b1b27171b0b1702170721021ba71a2b0a2a172a2b172b1a0b1b271ba21a1b021707120721021ba72b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_11_gram174_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x10b771a2b0a2a172a2b172b1a0b1b27171b0b1702170721021ba71a2b0a2a172a2b172b1a0b1b271ba21a1b021707120721021ba72b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75 box30328_11_gram174_run0_eq (box30328_11_gram174_run32_eq)

def box30328_11_gram174 : Tree 12 := .close 44 0x10b771a2b0a2a172a2b172b1a0b1b27171b0b1702170721021ba71a2b0a2a172a2b172b1a0b1b271ba21a1b021707120721021ba72b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_11_gram174_checked : box30328_11_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram174_run (by decide +kernel)

private def box30328_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram173_right.bind (run row30328Orientation.signs 32 0x762176b061702170721021ba61a991a595a271a2a672a1727152b052a2b172b1b271b0717251ba21a1b0b1702170712021ba92a672b571a5a172a0726072b052b27121707120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram175_run0 : Option (Grid 12) := box30328_11_gram175_run0Rows.map Grid.ofRows
private theorem box30328_11_gram175_run0_eq : (box30328_11_gram173_right.bind (run row30328Orientation.signs 32 0x762176b061702170721021ba61a991a595a271a2a672a1727152b052a2b172b1b271b0717251ba21a1b0b1702170712021ba92a672b571a5a172a0726072b052b27121707120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_11_gram175_run0 := by decide +kernel

private def box30328_11_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram175_run0.bind (run row30328Orientation.signs 11 0x762176b061702170721021ba61a991a595a271a2a672))).map Grid.toRows)
private def box30328_11_gram175_run32 : Option (Grid 12) := box30328_11_gram175_run32Rows.map Grid.ofRows
private theorem box30328_11_gram175_run32_eq : (box30328_11_gram175_run0.bind (run row30328Orientation.signs 11 0x762176b061702170721021ba61a991a595a271a2a672)) = box30328_11_gram175_run32 := by decide +kernel

private theorem box30328_11_gram175_run : box30328_11_gram173_right.bind (run row30328Orientation.signs 43 0x762176b061702170721021ba61a991a595a271a2a672a1727152b052a2b172b1b271b0717251ba21a1b0b1702170712021ba92a672b571a5a172a0726072b052b27121707120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_11_gram175_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x762176b061702170721021ba61a991a595a271a2a672a1727152b052a2b172b1b271b0717251ba21a1b0b1702170712021ba92a672b571a5a172a0726072b052b27121707120721021ba72b5a1b5b2a571a5b0a5ba75 box30328_11_gram175_run0_eq (box30328_11_gram175_run32_eq)

def box30328_11_gram175 : Tree 12 := .close 43 0x762176b061702170721021ba61a991a595a271a2a672a1727152b052a2b172b1b271b0717251ba21a1b0b1702170712021ba92a672b571a5a172a0726072b052b27121707120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_11_gram175_checked : box30328_11_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram173_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram175_run (by decide +kernel)

def box30328_11_gram173 : Tree 12 := .split 1 0x72a0 5 7 (-183854079001750) box30328_11_gram174 box30328_11_gram175
private theorem box30328_11_gram173_checked : box30328_11_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram172_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram173_run box30328_11_gram173_left_eq box30328_11_gram173_right_eq box30328_11_gram174_checked box30328_11_gram175_checked

private theorem box30328_11_gram176_run : box30328_11_gram172_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram172_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram172_right

private def box30328_11_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram172_right 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram176_left : Option (Grid 12) := box30328_11_gram176_leftRows.map Grid.ofRows
private theorem box30328_11_gram176_left_eq : splitChild? row30328Orientation.signs box30328_11_gram172_right 0 0 5 7 (-183854079001750) false = box30328_11_gram176_left := by decide +kernel

private def box30328_11_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram172_right 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram176_right : Option (Grid 12) := box30328_11_gram176_rightRows.map Grid.ofRows
private theorem box30328_11_gram176_right_eq : splitChild? row30328Orientation.signs box30328_11_gram172_right 0 0 5 7 (-183854079001750) true = box30328_11_gram176_right := by decide +kernel

private def box30328_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram176_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram177_run0 : Option (Grid 12) := box30328_11_gram177_run0Rows.map Grid.ofRows
private theorem box30328_11_gram177_run0_eq : (box30328_11_gram176_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram177_run0 := by decide +kernel

private theorem box30328_11_gram177_run : box30328_11_gram176_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram177_run0 :=
  box30328_11_gram177_run0_eq

def box30328_11_gram177 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram177_checked : box30328_11_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram176_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram177_run (by decide +kernel)

private def box30328_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram176_right.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a0217072b571a5b0a2a072b071a051a1b0b2a072a072b571a5b0a2a072a0b1b2a1b071a051a1b07120721021ba72b5a0b571a5b0a5a1b2b052b2a1a05121baa1b5ba75))).map Grid.toRows)
private def box30328_11_gram178_run0 : Option (Grid 12) := box30328_11_gram178_run0Rows.map Grid.ofRows
private theorem box30328_11_gram178_run0_eq : (box30328_11_gram176_right.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a0217072b571a5b0a2a072b071a051a1b0b2a072a072b571a5b0a2a072a0b1b2a1b071a051a1b07120721021ba72b5a0b571a5b0a5a1b2b052b2a1a05121baa1b5ba75)) = box30328_11_gram178_run0 := by decide +kernel

private def box30328_11_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram178_run0.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a02170))).map Grid.toRows)
private def box30328_11_gram178_run32 : Option (Grid 12) := box30328_11_gram178_run32Rows.map Grid.ofRows
private theorem box30328_11_gram178_run32_eq : (box30328_11_gram178_run0.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a02170)) = box30328_11_gram178_run32 := by decide +kernel

private def box30328_11_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram178_run32.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5))).map Grid.toRows)
private def box30328_11_gram178_run64 : Option (Grid 12) := box30328_11_gram178_run64Rows.map Grid.ofRows
private theorem box30328_11_gram178_run64_eq : (box30328_11_gram178_run32.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5)) = box30328_11_gram178_run64 := by decide +kernel

private def box30328_11_gram178_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram178_run64.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9))).map Grid.toRows)
private def box30328_11_gram178_run96 : Option (Grid 12) := box30328_11_gram178_run96Rows.map Grid.ofRows
private theorem box30328_11_gram178_run96_eq : (box30328_11_gram178_run64.bind (run row30328Orientation.signs 32 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9)) = box30328_11_gram178_run96 := by decide +kernel

private def box30328_11_gram178_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram178_run96.bind (run row30328Orientation.signs 12 0x61a92176a672a172917261726072b062b0716071a6b07160))).map Grid.toRows)
private def box30328_11_gram178_run128 : Option (Grid 12) := box30328_11_gram178_run128Rows.map Grid.ofRows
private theorem box30328_11_gram178_run128_eq : (box30328_11_gram178_run96.bind (run row30328Orientation.signs 12 0x61a92176a672a172917261726072b062b0716071a6b07160)) = box30328_11_gram178_run128 := by decide +kernel

private theorem box30328_11_gram178_run : box30328_11_gram176_right.bind (run row30328Orientation.signs 140 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a0217072b571a5b0a2a072b071a051a1b0b2a072a072b571a5b0a2a072a0b1b2a1b071a051a1b07120721021ba72b5a0b571a5b0a5a1b2b052b2a1a05121baa1b5ba75) = box30328_11_gram178_run128 :=
  run_from_eq row30328Orientation.signs 32 108 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a0217072b571a5b0a2a072b071a051a1b0b2a072a072b571a5b0a2a072a0b1b2a1b071a051a1b07120721021ba72b5a0b571a5b0a5a1b2b052b2a1a05121baa1b5ba75 box30328_11_gram178_run0_eq (run_from_eq row30328Orientation.signs 32 76 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a02170 box30328_11_gram178_run32_eq (run_from_eq row30328Orientation.signs 32 44 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5 box30328_11_gram178_run64_eq (run_from_eq row30328Orientation.signs 32 12 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9 box30328_11_gram178_run96_eq (box30328_11_gram178_run128_eq))))

private def box30328_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram178_run128 0 0 0 5 (194349441713822) false).map Grid.toRows)
private def box30328_11_gram178_left : Option (Grid 12) := box30328_11_gram178_leftRows.map Grid.ofRows
private theorem box30328_11_gram178_left_eq : splitChild? row30328Orientation.signs box30328_11_gram178_run128 0 0 0 5 (194349441713822) false = box30328_11_gram178_left := by decide +kernel

private def box30328_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram178_run128 0 0 0 5 (194349441713822) true).map Grid.toRows)
private def box30328_11_gram178_right : Option (Grid 12) := box30328_11_gram178_rightRows.map Grid.ofRows
private theorem box30328_11_gram178_right_eq : splitChild? row30328Orientation.signs box30328_11_gram178_run128 0 0 0 5 (194349441713822) true = box30328_11_gram178_right := by decide +kernel

private def box30328_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram178_left.bind (run row30328Orientation.signs 4 0x726176b021507210))).map Grid.toRows)
private def box30328_11_gram179_run0 : Option (Grid 12) := box30328_11_gram179_run0Rows.map Grid.ofRows
private theorem box30328_11_gram179_run0_eq : (box30328_11_gram178_left.bind (run row30328Orientation.signs 4 0x726176b021507210)) = box30328_11_gram179_run0 := by decide +kernel

private theorem box30328_11_gram179_run : box30328_11_gram178_left.bind (run row30328Orientation.signs 4 0x726176b021507210) = box30328_11_gram179_run0 :=
  box30328_11_gram179_run0_eq

def box30328_11_gram179 : Tree 12 := .close 4 0x726176b021507210
private theorem box30328_11_gram179_checked : box30328_11_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram178_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram179_run (by decide +kernel)

private def box30328_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram178_right.bind (run row30328Orientation.signs 4 0x6521215065206510))).map Grid.toRows)
private def box30328_11_gram180_run0 : Option (Grid 12) := box30328_11_gram180_run0Rows.map Grid.ofRows
private theorem box30328_11_gram180_run0_eq : (box30328_11_gram178_right.bind (run row30328Orientation.signs 4 0x6521215065206510)) = box30328_11_gram180_run0 := by decide +kernel

private theorem box30328_11_gram180_run : box30328_11_gram178_right.bind (run row30328Orientation.signs 4 0x6521215065206510) = box30328_11_gram180_run0 :=
  box30328_11_gram180_run0_eq

def box30328_11_gram180 : Tree 12 := .close 4 0x6521215065206510
private theorem box30328_11_gram180_checked : box30328_11_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram178_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram180_run (by decide +kernel)

def box30328_11_gram178 : Tree 12 := .split 140 0x61a92176a672a172917261726072b062b0716071a6b07160721061a92176a2b5a172a0726072b062a0b1b0716071ba21a6b0a1b0b2a072a0716061a92176a2b5b1a5b0a2b0716071a051ba21a6b0a1b0b2a072a0716061a9a2b5b1a5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a021ba92a6a2b5b1a5a072b052b071a051ba21a6b0a1b071b0b2a072a0a0726072b052b071a051ba21a1b071b0b2a072a021bab0a2a072b271b071a051ba21a1b071b072a0217072b571a5b0a2a072b071a051a1b0b2a072a072b571a5b0a2a072a0b1b2a1b071a051a1b07120721021ba72b5a0b571a5b0a5a1b2b052b2a1a05121baa1b5ba75 0 5 (194349441713822) box30328_11_gram179 box30328_11_gram180
private theorem box30328_11_gram178_checked : box30328_11_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram176_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram178_run box30328_11_gram178_left_eq box30328_11_gram178_right_eq box30328_11_gram179_checked box30328_11_gram180_checked

def box30328_11_gram176 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram177 box30328_11_gram178
private theorem box30328_11_gram176_checked : box30328_11_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram172_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram176_run box30328_11_gram176_left_eq box30328_11_gram176_right_eq box30328_11_gram177_checked box30328_11_gram178_checked

def box30328_11_gram172 : Tree 12 := .split 6 0xa0516120a0b5a1b2b0522150 0 7 (42833702452090) box30328_11_gram173 box30328_11_gram176
private theorem box30328_11_gram172_checked : box30328_11_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram172_run box30328_11_gram172_left_eq box30328_11_gram172_right_eq box30328_11_gram173_checked box30328_11_gram176_checked

def box30328_11_gram166 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (182694384847535) box30328_11_gram167 box30328_11_gram172
theorem box30328_11_gram166_checked : box30328_11_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram166_run box30328_11_gram166_left_eq box30328_11_gram166_right_eq box30328_11_gram167_checked box30328_11_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
