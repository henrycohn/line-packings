module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram166_left.bind (run row30328Orientation.signs 7 0xa051612072b5a152b052b2512150))).map Grid.toRows)
private def box30328_2_gram167_run0 : Option (Grid 12) := box30328_2_gram167_run0Rows.map Grid.ofRows
private theorem box30328_2_gram167_run0_eq : (box30328_2_gram166_left.bind (run row30328Orientation.signs 7 0xa051612072b5a152b052b2512150)) = box30328_2_gram167_run0 := by decide +kernel

private theorem box30328_2_gram167_run : box30328_2_gram166_left.bind (run row30328Orientation.signs 7 0xa051612072b5a152b052b2512150) = box30328_2_gram167_run0 :=
  box30328_2_gram167_run0_eq

private def box30328_2_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram167_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram167_left : Option (Grid 12) := box30328_2_gram167_leftRows.map Grid.ofRows
private theorem box30328_2_gram167_left_eq : splitChild? row30328Orientation.signs box30328_2_gram167_run0 0 0 0 7 (85803722768117) false = box30328_2_gram167_left := by decide +kernel

private def box30328_2_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram167_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram167_right : Option (Grid 12) := box30328_2_gram167_rightRows.map Grid.ofRows
private theorem box30328_2_gram167_right_eq : splitChild? row30328Orientation.signs box30328_2_gram167_run0 0 0 0 7 (85803722768117) true = box30328_2_gram167_right := by decide +kernel

private def box30328_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram167_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_2_gram168_run0 : Option (Grid 12) := box30328_2_gram168_run0Rows.map Grid.ofRows
private theorem box30328_2_gram168_run0_eq : (box30328_2_gram167_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_2_gram168_run0 := by decide +kernel

private theorem box30328_2_gram168_run : box30328_2_gram167_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_2_gram168_run0 :=
  box30328_2_gram168_run0_eq

private def box30328_2_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram168_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram168_left : Option (Grid 12) := box30328_2_gram168_leftRows.map Grid.ofRows
private theorem box30328_2_gram168_left_eq : splitChild? row30328Orientation.signs box30328_2_gram168_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram168_left := by decide +kernel

private def box30328_2_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram168_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram168_right : Option (Grid 12) := box30328_2_gram168_rightRows.map Grid.ofRows
private theorem box30328_2_gram168_right_eq : splitChild? row30328Orientation.signs box30328_2_gram168_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram168_right := by decide +kernel

private def box30328_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram168_left.bind (run row30328Orientation.signs 32 0xb271b261726172a0b170716061a9a2b5a672a17291726172a0726072b052b271a051a1b071b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5b0a5a1b2a072b052b2a1a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_2_gram169_run0 : Option (Grid 12) := box30328_2_gram169_run0Rows.map Grid.ofRows
private theorem box30328_2_gram169_run0_eq : (box30328_2_gram168_left.bind (run row30328Orientation.signs 32 0xb271b261726172a0b170716061a9a2b5a672a17291726172a0726072b052b271a051a1b071b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5b0a5a1b2a072b052b2a1a051721072b5a1b5b2a571a5ba75)) = box30328_2_gram169_run0 := by decide +kernel

private def box30328_2_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram169_run0.bind (run row30328Orientation.signs 31 0xb271b261726172a0b170716061a9a2b5a672a17291726172a0726072b052b271a051a1b071b072a0a670a270b170217072b571a597a2a0726072b052b271))).map Grid.toRows)
private def box30328_2_gram169_run32 : Option (Grid 12) := box30328_2_gram169_run32Rows.map Grid.ofRows
private theorem box30328_2_gram169_run32_eq : (box30328_2_gram169_run0.bind (run row30328Orientation.signs 31 0xb271b261726172a0b170716061a9a2b5a672a17291726172a0726072b052b271a051a1b071b072a0a670a270b170217072b571a597a2a0726072b052b271)) = box30328_2_gram169_run32 := by decide +kernel

private theorem box30328_2_gram169_run : box30328_2_gram168_left.bind (run row30328Orientation.signs 63 0xb271b261726172a0b170716061a9a2b5a672a17291726172a0726072b052b271a051a1b071b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5b0a5a1b2a072b052b2a1a051721072b5a1b5b2a571a5ba75) = box30328_2_gram169_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0xb271b261726172a0b170716061a9a2b5a672a17291726172a0726072b052b271a051a1b071b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5b0a5a1b2a072b052b2a1a051721072b5a1b5b2a571a5ba75 box30328_2_gram169_run0_eq (box30328_2_gram169_run32_eq)

def box30328_2_gram169 : Tree 12 := .close 63 0xb271b261726172a0b170716061a9a2b5a672a17291726172a0726072b052b271a051a1b071b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5b0a5a1b2a072b052b2a1a051721072b5a1b5b2a571a5ba75
private theorem box30328_2_gram169_checked : box30328_2_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram168_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram169_run (by decide +kernel)

private def box30328_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram168_right.bind (run row30328Orientation.signs 17 0x21707250715072b571a5a172b2717120721072b571a5a172b2717120721072b571a5))).map Grid.toRows)
private def box30328_2_gram170_run0 : Option (Grid 12) := box30328_2_gram170_run0Rows.map Grid.ofRows
private theorem box30328_2_gram170_run0_eq : (box30328_2_gram168_right.bind (run row30328Orientation.signs 17 0x21707250715072b571a5a172b2717120721072b571a5a172b2717120721072b571a5)) = box30328_2_gram170_run0 := by decide +kernel

private theorem box30328_2_gram170_run : box30328_2_gram168_right.bind (run row30328Orientation.signs 17 0x21707250715072b571a5a172b2717120721072b571a5a172b2717120721072b571a5) = box30328_2_gram170_run0 :=
  box30328_2_gram170_run0_eq

def box30328_2_gram170 : Tree 12 := .close 17 0x21707250715072b571a5a172b2717120721072b571a5a172b2717120721072b571a5
private theorem box30328_2_gram170_checked : box30328_2_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram168_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram170_run (by decide +kernel)

def box30328_2_gram168 : Tree 12 := .split 2 0x72a07120 5 7 (-135273902871945) box30328_2_gram169 box30328_2_gram170
private theorem box30328_2_gram168_checked : box30328_2_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram167_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram168_run box30328_2_gram168_left_eq box30328_2_gram168_right_eq box30328_2_gram169_checked box30328_2_gram170_checked

private def box30328_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram167_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_2_gram171_run0 : Option (Grid 12) := box30328_2_gram171_run0Rows.map Grid.ofRows
private theorem box30328_2_gram171_run0_eq : (box30328_2_gram167_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_2_gram171_run0 := by decide +kernel

private theorem box30328_2_gram171_run : box30328_2_gram167_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_2_gram171_run0 :=
  box30328_2_gram171_run0_eq

private def box30328_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram171_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram171_left : Option (Grid 12) := box30328_2_gram171_leftRows.map Grid.ofRows
private theorem box30328_2_gram171_left_eq : splitChild? row30328Orientation.signs box30328_2_gram171_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram171_left := by decide +kernel

private def box30328_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram171_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram171_right : Option (Grid 12) := box30328_2_gram171_rightRows.map Grid.ofRows
private theorem box30328_2_gram171_right_eq : splitChild? row30328Orientation.signs box30328_2_gram171_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram171_right := by decide +kernel

private def box30328_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram171_left.bind (run row30328Orientation.signs 32 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a071303120a0b56372b052b2a03270a0b5b052b2a072a072b5a0b5b052b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram172_run0 : Option (Grid 12) := box30328_2_gram172_run0Rows.map Grid.ofRows
private theorem box30328_2_gram172_run0_eq : (box30328_2_gram171_left.bind (run row30328Orientation.signs 32 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a071303120a0b56372b052b2a03270a0b5b052b2a072a072b5a0b5b052b2a0a0b5b0a5ba75)) = box30328_2_gram172_run0 := by decide +kernel

private def box30328_2_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram172_run0.bind (run row30328Orientation.signs 32 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b5))).map Grid.toRows)
private def box30328_2_gram172_run32 : Option (Grid 12) := box30328_2_gram172_run32Rows.map Grid.ofRows
private theorem box30328_2_gram172_run32_eq : (box30328_2_gram172_run0.bind (run row30328Orientation.signs 32 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b5)) = box30328_2_gram172_run32 := by decide +kernel

private def box30328_2_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram172_run32.bind (run row30328Orientation.signs 32 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172))).map Grid.toRows)
private def box30328_2_gram172_run64 : Option (Grid 12) := box30328_2_gram172_run64Rows.map Grid.ofRows
private theorem box30328_2_gram172_run64_eq : (box30328_2_gram172_run32.bind (run row30328Orientation.signs 32 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172)) = box30328_2_gram172_run64 := by decide +kernel

private def box30328_2_gram172_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram172_run64.bind (run row30328Orientation.signs 5 0x72b571a53172a072b052))).map Grid.toRows)
private def box30328_2_gram172_run96 : Option (Grid 12) := box30328_2_gram172_run96Rows.map Grid.ofRows
private theorem box30328_2_gram172_run96_eq : (box30328_2_gram172_run64.bind (run row30328Orientation.signs 5 0x72b571a53172a072b052)) = box30328_2_gram172_run96 := by decide +kernel

private theorem box30328_2_gram172_run : box30328_2_gram171_left.bind (run row30328Orientation.signs 101 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a071303120a0b56372b052b2a03270a0b5b052b2a072a072b5a0b5b052b2a0a0b5b0a5ba75) = box30328_2_gram172_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a071303120a0b56372b052b2a03270a0b5b052b2a072a072b5a0b5b052b2a0a0b5b0a5ba75 box30328_2_gram172_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b5 box30328_2_gram172_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172 box30328_2_gram172_run64_eq (box30328_2_gram172_run96_eq)))

private def box30328_2_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram172_run96 0 0 0 5 (168780542729673) false).map Grid.toRows)
private def box30328_2_gram172_left : Option (Grid 12) := box30328_2_gram172_leftRows.map Grid.ofRows
private theorem box30328_2_gram172_left_eq : splitChild? row30328Orientation.signs box30328_2_gram172_run96 0 0 0 5 (168780542729673) false = box30328_2_gram172_left := by decide +kernel

private def box30328_2_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram172_run96 0 0 0 5 (168780542729673) true).map Grid.toRows)
private def box30328_2_gram172_right : Option (Grid 12) := box30328_2_gram172_rightRows.map Grid.ofRows
private theorem box30328_2_gram172_right_eq : splitChild? row30328Orientation.signs box30328_2_gram172_run96 0 0 0 5 (168780542729673) true = box30328_2_gram172_right := by decide +kernel

private def box30328_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram172_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536372653232a0531063b8a2b586756572a372a072a051a1b0b2a072a032a031706520b310a3723172a0726072b052b271b071a051a1b072a021507130))).map Grid.toRows)
private def box30328_2_gram173_run0 : Option (Grid 12) := box30328_2_gram173_run0Rows.map Grid.ofRows
private theorem box30328_2_gram173_run0_eq : (box30328_2_gram172_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b265658386536372653232a0531063b8a2b586756572a372a072a051a1b0b2a072a032a031706520b310a3723172a0726072b052b271b071a051a1b072a021507130)) = box30328_2_gram173_run0 := by decide +kernel

private def box30328_2_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram173_run0.bind (run row30328Orientation.signs 5 0x327676b572b56385b265))).map Grid.toRows)
private def box30328_2_gram173_run32 : Option (Grid 12) := box30328_2_gram173_run32Rows.map Grid.ofRows
private theorem box30328_2_gram173_run32_eq : (box30328_2_gram173_run0.bind (run row30328Orientation.signs 5 0x327676b572b56385b265)) = box30328_2_gram173_run32 := by decide +kernel

private theorem box30328_2_gram173_run : box30328_2_gram172_left.bind (run row30328Orientation.signs 37 0x327676b572b56385b265658386536372653232a0531063b8a2b586756572a372a072a051a1b0b2a072a032a031706520b310a3723172a0726072b052b271b071a051a1b072a021507130) = box30328_2_gram173_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x327676b572b56385b265658386536372653232a0531063b8a2b586756572a372a072a051a1b0b2a072a032a031706520b310a3723172a0726072b052b271b071a051a1b072a021507130 box30328_2_gram173_run0_eq (box30328_2_gram173_run32_eq)

def box30328_2_gram173 : Tree 12 := .close 37 0x327676b572b56385b265658386536372653232a0531063b8a2b586756572a372a072a051a1b0b2a072a032a031706520b310a3723172a0726072b052b271b071a051a1b072a021507130
private theorem box30328_2_gram173_checked : box30328_2_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram173_run (by decide +kernel)

private def box30328_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram172_right.bind (run row30328Orientation.signs 32 0x82b6b265658386538253653232a06370652063b8a0b5867382738753a253a3726072b052b271a051a1b072a06370b3105310321063b8a2b5a0b5b1a5b0a5a1726072b05286b1b271a051a1b072a031707130b31072b5a0b571a5b0a561723172b052b271a051a1b072a0327021507130))).map Grid.toRows)
private def box30328_2_gram174_run0 : Option (Grid 12) := box30328_2_gram174_run0Rows.map Grid.ofRows
private theorem box30328_2_gram174_run0_eq : (box30328_2_gram172_right.bind (run row30328Orientation.signs 32 0x82b6b265658386538253653232a06370652063b8a0b5867382738753a253a3726072b052b271a051a1b072a06370b3105310321063b8a2b5a0b5b1a5b0a5a1726072b05286b1b271a051a1b072a031707130b31072b5a0b571a5b0a561723172b052b271a051a1b072a0327021507130)) = box30328_2_gram174_run0 := by decide +kernel

private def box30328_2_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram174_run0.bind (run row30328Orientation.signs 24 0x82b6b265658386538253653232a06370652063b8a0b5867382738753a253a3726072b052b271a051a1b072a06370b310))).map Grid.toRows)
private def box30328_2_gram174_run32 : Option (Grid 12) := box30328_2_gram174_run32Rows.map Grid.ofRows
private theorem box30328_2_gram174_run32_eq : (box30328_2_gram174_run0.bind (run row30328Orientation.signs 24 0x82b6b265658386538253653232a06370652063b8a0b5867382738753a253a3726072b052b271a051a1b072a06370b310)) = box30328_2_gram174_run32 := by decide +kernel

private theorem box30328_2_gram174_run : box30328_2_gram172_right.bind (run row30328Orientation.signs 56 0x82b6b265658386538253653232a06370652063b8a0b5867382738753a253a3726072b052b271a051a1b072a06370b3105310321063b8a2b5a0b5b1a5b0a5a1726072b05286b1b271a051a1b072a031707130b31072b5a0b571a5b0a561723172b052b271a051a1b072a0327021507130) = box30328_2_gram174_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x82b6b265658386538253653232a06370652063b8a0b5867382738753a253a3726072b052b271a051a1b072a06370b3105310321063b8a2b5a0b5b1a5b0a5a1726072b05286b1b271a051a1b072a031707130b31072b5a0b571a5b0a561723172b052b271a051a1b072a0327021507130 box30328_2_gram174_run0_eq (box30328_2_gram174_run32_eq)

def box30328_2_gram174 : Tree 12 := .close 56 0x82b6b265658386538253653232a06370652063b8a0b5867382738753a253a3726072b052b271a051a1b072a06370b3105310321063b8a2b5a0b5b1a5b0a5a1726072b05286b1b271a051a1b072a031707130b31072b5a0b571a5b0a561723172b052b271a051a1b072a0327021507130
private theorem box30328_2_gram174_checked : box30328_2_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram174_run (by decide +kernel)

def box30328_2_gram172 : Tree 12 := .split 101 0x72b571a53172a072b052b071a051a1b0b2a072a0327072b571a5a072b052b071a051a1b0b2a072a0713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a53172b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a071303120a0b56372b052b2a03270a0b5b052b2a072a072b5a0b5b052b2a0a0b5b0a5ba75 0 5 (168780542729673) box30328_2_gram173 box30328_2_gram174
private theorem box30328_2_gram172_checked : box30328_2_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram171_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram172_run box30328_2_gram172_left_eq box30328_2_gram172_right_eq box30328_2_gram173_checked box30328_2_gram174_checked

private def box30328_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram171_right.bind (run row30328Orientation.signs 5 0x807372a0b3a787b5ba75))).map Grid.toRows)
private def box30328_2_gram175_run0 : Option (Grid 12) := box30328_2_gram175_run0Rows.map Grid.ofRows
private theorem box30328_2_gram175_run0_eq : (box30328_2_gram171_right.bind (run row30328Orientation.signs 5 0x807372a0b3a787b5ba75)) = box30328_2_gram175_run0 := by decide +kernel

private theorem box30328_2_gram175_run : box30328_2_gram171_right.bind (run row30328Orientation.signs 5 0x807372a0b3a787b5ba75) = box30328_2_gram175_run0 :=
  box30328_2_gram175_run0_eq

private def box30328_2_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram175_run0 0 0 0 5 (168780542729673) false).map Grid.toRows)
private def box30328_2_gram175_left : Option (Grid 12) := box30328_2_gram175_leftRows.map Grid.ofRows
private theorem box30328_2_gram175_left_eq : splitChild? row30328Orientation.signs box30328_2_gram175_run0 0 0 0 5 (168780542729673) false = box30328_2_gram175_left := by decide +kernel

private def box30328_2_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram175_run0 0 0 0 5 (168780542729673) true).map Grid.toRows)
private def box30328_2_gram175_right : Option (Grid 12) := box30328_2_gram175_rightRows.map Grid.ofRows
private theorem box30328_2_gram175_right_eq : splitChild? row30328Orientation.signs box30328_2_gram175_run0 0 0 0 5 (168780542729673) true = box30328_2_gram175_right := by decide +kernel

private def box30328_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram175_left.bind (run row30328Orientation.signs 32 0x8752873282a072a032a0a830a0b782b680b6a2b572b5a8758675b27587656572a3726072b052b271a0513270a1207210a0b772b571a5a172b052b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_2_gram176_run0 : Option (Grid 12) := box30328_2_gram176_run0Rows.map Grid.ofRows
private theorem box30328_2_gram176_run0_eq : (box30328_2_gram175_left.bind (run row30328Orientation.signs 32 0x8752873282a072a032a0a830a0b782b680b6a2b572b5a8758675b27587656572a3726072b052b271a0513270a1207210a0b772b571a5a172b052b2717120721072b571a5a152b2512150)) = box30328_2_gram176_run0 := by decide +kernel

private def box30328_2_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram176_run0.bind (run row30328Orientation.signs 5 0x8752873282a072a032a0))).map Grid.toRows)
private def box30328_2_gram176_run32 : Option (Grid 12) := box30328_2_gram176_run32Rows.map Grid.ofRows
private theorem box30328_2_gram176_run32_eq : (box30328_2_gram176_run0.bind (run row30328Orientation.signs 5 0x8752873282a072a032a0)) = box30328_2_gram176_run32 := by decide +kernel

private theorem box30328_2_gram176_run : box30328_2_gram175_left.bind (run row30328Orientation.signs 37 0x8752873282a072a032a0a830a0b782b680b6a2b572b5a8758675b27587656572a3726072b052b271a0513270a1207210a0b772b571a5a172b052b2717120721072b571a5a152b2512150) = box30328_2_gram176_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x8752873282a072a032a0a830a0b782b680b6a2b572b5a8758675b27587656572a3726072b052b271a0513270a1207210a0b772b571a5a172b052b2717120721072b571a5a152b2512150 box30328_2_gram176_run0_eq (box30328_2_gram176_run32_eq)

def box30328_2_gram176 : Tree 12 := .close 37 0x8752873282a072a032a0a830a0b782b680b6a2b572b5a8758675b27587656572a3726072b052b271a0513270a1207210a0b772b571a5a172b052b2717120721072b571a5a152b2512150
private theorem box30328_2_gram176_checked : box30328_2_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram175_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram176_run (by decide +kernel)

private def box30328_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram175_right.bind (run row30328Orientation.signs 32 0x765353828270873082305310321063b882b680b6876580738653657260723170b3105310721063b8b37672b5b1a571a5867587656572a1723172b052b271b0716370327065207120721072b571a5b0a56372a1726072b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_2_gram177_run0 : Option (Grid 12) := box30328_2_gram177_run0Rows.map Grid.ofRows
private theorem box30328_2_gram177_run0_eq : (box30328_2_gram175_right.bind (run row30328Orientation.signs 32 0x765353828270873082305310321063b882b680b6876580738653657260723170b3105310721063b8b37672b5b1a571a5867587656572a1723172b052b271b0716370327065207120721072b571a5b0a56372a1726072b27132707120721072b571a5a152b2512150)) = box30328_2_gram177_run0 := by decide +kernel

private def box30328_2_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram177_run0.bind (run row30328Orientation.signs 20 0x765353828270873082305310321063b882b680b6876580738653657260723170b3105310721063b8))).map Grid.toRows)
private def box30328_2_gram177_run32 : Option (Grid 12) := box30328_2_gram177_run32Rows.map Grid.ofRows
private theorem box30328_2_gram177_run32_eq : (box30328_2_gram177_run0.bind (run row30328Orientation.signs 20 0x765353828270873082305310321063b882b680b6876580738653657260723170b3105310721063b8)) = box30328_2_gram177_run32 := by decide +kernel

private theorem box30328_2_gram177_run : box30328_2_gram175_right.bind (run row30328Orientation.signs 52 0x765353828270873082305310321063b882b680b6876580738653657260723170b3105310721063b8b37672b5b1a571a5867587656572a1723172b052b271b0716370327065207120721072b571a5b0a56372a1726072b27132707120721072b571a5a152b2512150) = box30328_2_gram177_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x765353828270873082305310321063b882b680b6876580738653657260723170b3105310721063b8b37672b5b1a571a5867587656572a1723172b052b271b0716370327065207120721072b571a5b0a56372a1726072b27132707120721072b571a5a152b2512150 box30328_2_gram177_run0_eq (box30328_2_gram177_run32_eq)

def box30328_2_gram177 : Tree 12 := .close 52 0x765353828270873082305310321063b882b680b6876580738653657260723170b3105310721063b8b37672b5b1a571a5867587656572a1723172b052b271b0716370327065207120721072b571a5b0a56372a1726072b27132707120721072b571a5a152b2512150
private theorem box30328_2_gram177_checked : box30328_2_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram177_run (by decide +kernel)

def box30328_2_gram175 : Tree 12 := .split 5 0x807372a0b3a787b5ba75 0 5 (168780542729673) box30328_2_gram176 box30328_2_gram177
private theorem box30328_2_gram175_checked : box30328_2_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram175_run box30328_2_gram175_left_eq box30328_2_gram175_right_eq box30328_2_gram176_checked box30328_2_gram177_checked

def box30328_2_gram171 : Tree 12 := .split 1 0xa073 5 7 (-135273902871945) box30328_2_gram172 box30328_2_gram175
private theorem box30328_2_gram171_checked : box30328_2_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram171_run box30328_2_gram171_left_eq box30328_2_gram171_right_eq box30328_2_gram172_checked box30328_2_gram175_checked

def box30328_2_gram167 : Tree 12 := .split 7 0xa051612072b5a152b052b2512150 0 7 (85803722768117) box30328_2_gram168 box30328_2_gram171
theorem box30328_2_gram167_checked : box30328_2_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram167_run box30328_2_gram167_left_eq box30328_2_gram167_right_eq box30328_2_gram168_checked box30328_2_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
