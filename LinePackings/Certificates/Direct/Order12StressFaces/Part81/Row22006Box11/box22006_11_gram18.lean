module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

/-! # Gram checks for row 22006 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22006_11_gram18_run : box22006_11_gram4_right.bind (run row22006Orientation.signs 0 0x0) = box22006_11_gram4_right :=
  run_from_zero row22006Orientation.signs 0 box22006_11_gram4_right

private def box22006_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram4_right 0 0 7 11 (-93337617770343) false).map Grid.toRows)
private def box22006_11_gram18_left : Option (Grid 12) := box22006_11_gram18_leftRows.map Grid.ofRows
private theorem box22006_11_gram18_left_eq : splitChild? row22006Orientation.signs box22006_11_gram4_right 0 0 7 11 (-93337617770343) false = box22006_11_gram18_left := by decide +kernel

private def box22006_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram4_right 0 0 7 11 (-93337617770343) true).map Grid.toRows)
private def box22006_11_gram18_right : Option (Grid 12) := box22006_11_gram18_rightRows.map Grid.ofRows
private theorem box22006_11_gram18_right_eq : splitChild? row22006Orientation.signs box22006_11_gram4_right 0 0 7 11 (-93337617770343) true = box22006_11_gram18_right := by decide +kernel

private def box22006_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram18_left.bind (run row22006Orientation.signs 4 0x637273b8a8b7b397))).map Grid.toRows)
private def box22006_11_gram19_run0 : Option (Grid 12) := box22006_11_gram19_run0Rows.map Grid.ofRows
private theorem box22006_11_gram19_run0_eq : (box22006_11_gram18_left.bind (run row22006Orientation.signs 4 0x637273b8a8b7b397)) = box22006_11_gram19_run0 := by decide +kernel

private theorem box22006_11_gram19_run : box22006_11_gram18_left.bind (run row22006Orientation.signs 4 0x637273b8a8b7b397) = box22006_11_gram19_run0 :=
  box22006_11_gram19_run0_eq

private def box22006_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram19_run0 0 0 6 11 (79262193222307) false).map Grid.toRows)
private def box22006_11_gram19_left : Option (Grid 12) := box22006_11_gram19_leftRows.map Grid.ofRows
private theorem box22006_11_gram19_left_eq : splitChild? row22006Orientation.signs box22006_11_gram19_run0 0 0 6 11 (79262193222307) false = box22006_11_gram19_left := by decide +kernel

private def box22006_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram19_run0 0 0 6 11 (79262193222307) true).map Grid.toRows)
private def box22006_11_gram19_right : Option (Grid 12) := box22006_11_gram19_rightRows.map Grid.ofRows
private theorem box22006_11_gram19_right_eq : splitChild? row22006Orientation.signs box22006_11_gram19_run0 0 0 6 11 (79262193222307) true = box22006_11_gram19_right := by decide +kernel

private def box22006_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram19_left.bind (run row22006Orientation.signs 2 0x84a774b6))).map Grid.toRows)
private def box22006_11_gram20_run0 : Option (Grid 12) := box22006_11_gram20_run0Rows.map Grid.ofRows
private theorem box22006_11_gram20_run0_eq : (box22006_11_gram19_left.bind (run row22006Orientation.signs 2 0x84a774b6)) = box22006_11_gram20_run0 := by decide +kernel

private theorem box22006_11_gram20_run : box22006_11_gram19_left.bind (run row22006Orientation.signs 2 0x84a774b6) = box22006_11_gram20_run0 :=
  box22006_11_gram20_run0_eq

private def box22006_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram20_run0 0 0 7 11 (-104280172048346) false).map Grid.toRows)
private def box22006_11_gram20_left : Option (Grid 12) := box22006_11_gram20_leftRows.map Grid.ofRows
private theorem box22006_11_gram20_left_eq : splitChild? row22006Orientation.signs box22006_11_gram20_run0 0 0 7 11 (-104280172048346) false = box22006_11_gram20_left := by decide +kernel

private def box22006_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram20_run0 0 0 7 11 (-104280172048346) true).map Grid.toRows)
private def box22006_11_gram20_right : Option (Grid 12) := box22006_11_gram20_rightRows.map Grid.ofRows
private theorem box22006_11_gram20_right_eq : splitChild? row22006Orientation.signs box22006_11_gram20_run0 0 0 7 11 (-104280172048346) true = box22006_11_gram20_right := by decide +kernel

private def box22006_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram20_left.bind (run row22006Orientation.signs 32 0x8261824142318421432182402130321021a46184806443a242312130321084a7a28782a6a186427621a4618484a243a2a132846074baa6b8a3b8a8b7a6b786b784a7b397b38774b6))).map Grid.toRows)
private def box22006_11_gram21_run0 : Option (Grid 12) := box22006_11_gram21_run0Rows.map Grid.ofRows
private theorem box22006_11_gram21_run0_eq : (box22006_11_gram20_left.bind (run row22006Orientation.signs 32 0x8261824142318421432182402130321021a46184806443a242312130321084a7a28782a6a186427621a4618484a243a2a132846074baa6b8a3b8a8b7a6b786b784a7b397b38774b6)) = box22006_11_gram21_run0 := by decide +kernel

private def box22006_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram21_run0.bind (run row22006Orientation.signs 4 0x8261824142318421))).map Grid.toRows)
private def box22006_11_gram21_run32 : Option (Grid 12) := box22006_11_gram21_run32Rows.map Grid.ofRows
private theorem box22006_11_gram21_run32_eq : (box22006_11_gram21_run0.bind (run row22006Orientation.signs 4 0x8261824142318421)) = box22006_11_gram21_run32 := by decide +kernel

private theorem box22006_11_gram21_run : box22006_11_gram20_left.bind (run row22006Orientation.signs 36 0x8261824142318421432182402130321021a46184806443a242312130321084a7a28782a6a186427621a4618484a243a2a132846074baa6b8a3b8a8b7a6b786b784a7b397b38774b6) = box22006_11_gram21_run32 :=
  run_from_eq row22006Orientation.signs 32 4 0x8261824142318421432182402130321021a46184806443a242312130321084a7a28782a6a186427621a4618484a243a2a132846074baa6b8a3b8a8b7a6b786b784a7b397b38774b6 box22006_11_gram21_run0_eq (box22006_11_gram21_run32_eq)

def box22006_11_gram21 : Tree 12 := .close 36 0x8261824142318421432182402130321021a46184806443a242312130321084a7a28782a6a186427621a4618484a243a2a132846074baa6b8a3b8a8b7a6b786b784a7b397b38774b6
private theorem box22006_11_gram21_checked : box22006_11_gram21.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram21_run (by decide +kernel)

private def box22006_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram20_right.bind (run row22006Orientation.signs 32 0xa3424231432121303210a3b8b396b38621a443a26372423121303210a18661a421a442312130321086a7a186a27621a4618443a2a6b784a7a297a18661848460a6b8a3b8a9b7a8b7a6b786b7b397a39797b692b6b276))).map Grid.toRows)
private def box22006_11_gram22_run0 : Option (Grid 12) := box22006_11_gram22_run0Rows.map Grid.ofRows
private theorem box22006_11_gram22_run0_eq : (box22006_11_gram20_right.bind (run row22006Orientation.signs 32 0xa3424231432121303210a3b8b396b38621a443a26372423121303210a18661a421a442312130321086a7a186a27621a4618443a2a6b784a7a297a18661848460a6b8a3b8a9b7a8b7a6b786b7b397a39797b692b6b276)) = box22006_11_gram22_run0 := by decide +kernel

private def box22006_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram22_run0.bind (run row22006Orientation.signs 11 0xa3424231432121303210a3b8b396b38621a443a26372))).map Grid.toRows)
private def box22006_11_gram22_run32 : Option (Grid 12) := box22006_11_gram22_run32Rows.map Grid.ofRows
private theorem box22006_11_gram22_run32_eq : (box22006_11_gram22_run0.bind (run row22006Orientation.signs 11 0xa3424231432121303210a3b8b396b38621a443a26372)) = box22006_11_gram22_run32 := by decide +kernel

private theorem box22006_11_gram22_run : box22006_11_gram20_right.bind (run row22006Orientation.signs 43 0xa3424231432121303210a3b8b396b38621a443a26372423121303210a18661a421a442312130321086a7a186a27621a4618443a2a6b784a7a297a18661848460a6b8a3b8a9b7a8b7a6b786b7b397a39797b692b6b276) = box22006_11_gram22_run32 :=
  run_from_eq row22006Orientation.signs 32 11 0xa3424231432121303210a3b8b396b38621a443a26372423121303210a18661a421a442312130321086a7a186a27621a4618443a2a6b784a7a297a18661848460a6b8a3b8a9b7a8b7a6b786b7b397a39797b692b6b276 box22006_11_gram22_run0_eq (box22006_11_gram22_run32_eq)

def box22006_11_gram22 : Tree 12 := .close 43 0xa3424231432121303210a3b8b396b38621a443a26372423121303210a18661a421a442312130321086a7a186a27621a4618443a2a6b784a7a297a18661848460a6b8a3b8a9b7a8b7a6b786b7b397a39797b692b6b276
private theorem box22006_11_gram22_checked : box22006_11_gram22.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram22_run (by decide +kernel)

def box22006_11_gram20 : Tree 12 := .split 2 0x84a774b6 7 11 (-104280172048346) box22006_11_gram21 box22006_11_gram22
private theorem box22006_11_gram20_checked : box22006_11_gram20.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram20_run box22006_11_gram20_left_eq box22006_11_gram20_right_eq box22006_11_gram21_checked box22006_11_gram22_checked

private def box22006_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram19_right.bind (run row22006Orientation.signs 13 0x4321213032b6b39643a26352658163b9a3b865b7b396b386b276))).map Grid.toRows)
private def box22006_11_gram23_run0 : Option (Grid 12) := box22006_11_gram23_run0Rows.map Grid.ofRows
private theorem box22006_11_gram23_run0_eq : (box22006_11_gram19_right.bind (run row22006Orientation.signs 13 0x4321213032b6b39643a26352658163b9a3b865b7b396b386b276)) = box22006_11_gram23_run0 := by decide +kernel

private theorem box22006_11_gram23_run : box22006_11_gram19_right.bind (run row22006Orientation.signs 13 0x4321213032b6b39643a26352658163b9a3b865b7b396b386b276) = box22006_11_gram23_run0 :=
  box22006_11_gram23_run0_eq

def box22006_11_gram23 : Tree 12 := .close 13 0x4321213032b6b39643a26352658163b9a3b865b7b396b386b276
private theorem box22006_11_gram23_checked : box22006_11_gram23.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram23_run (by decide +kernel)

def box22006_11_gram19 : Tree 12 := .split 4 0x637273b8a8b7b397 6 11 (79262193222307) box22006_11_gram20 box22006_11_gram23
private theorem box22006_11_gram19_checked : box22006_11_gram19.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram19_run box22006_11_gram19_left_eq box22006_11_gram19_right_eq box22006_11_gram20_checked box22006_11_gram23_checked

private def box22006_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram18_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_11_gram24_run0 : Option (Grid 12) := box22006_11_gram24_run0Rows.map Grid.ofRows
private theorem box22006_11_gram24_run0_eq : (box22006_11_gram18_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_11_gram24_run0 := by decide +kernel

private theorem box22006_11_gram24_run : box22006_11_gram18_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_11_gram24_run0 :=
  box22006_11_gram24_run0_eq

private def box22006_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram24_run0 0 0 6 11 (79262193222307) false).map Grid.toRows)
private def box22006_11_gram24_left : Option (Grid 12) := box22006_11_gram24_leftRows.map Grid.ofRows
private theorem box22006_11_gram24_left_eq : splitChild? row22006Orientation.signs box22006_11_gram24_run0 0 0 6 11 (79262193222307) false = box22006_11_gram24_left := by decide +kernel

private def box22006_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram24_run0 0 0 6 11 (79262193222307) true).map Grid.toRows)
private def box22006_11_gram24_right : Option (Grid 12) := box22006_11_gram24_rightRows.map Grid.ofRows
private theorem box22006_11_gram24_right_eq : splitChild? row22006Orientation.signs box22006_11_gram24_run0 0 0 6 11 (79262193222307) true = box22006_11_gram24_right := by decide +kernel

private def box22006_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram24_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6))).map Grid.toRows)
private def box22006_11_gram25_run0 : Option (Grid 12) := box22006_11_gram25_run0Rows.map Grid.ofRows
private theorem box22006_11_gram25_run0_eq : (box22006_11_gram24_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6)) = box22006_11_gram25_run0 := by decide +kernel

private theorem box22006_11_gram25_run : box22006_11_gram24_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6) = box22006_11_gram25_run0 :=
  box22006_11_gram25_run0_eq

private def box22006_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram25_run0 0 0 7 11 (-82395063492341) false).map Grid.toRows)
private def box22006_11_gram25_left : Option (Grid 12) := box22006_11_gram25_leftRows.map Grid.ofRows
private theorem box22006_11_gram25_left_eq : splitChild? row22006Orientation.signs box22006_11_gram25_run0 0 0 7 11 (-82395063492341) false = box22006_11_gram25_left := by decide +kernel

private def box22006_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram25_run0 0 0 7 11 (-82395063492341) true).map Grid.toRows)
private def box22006_11_gram25_right : Option (Grid 12) := box22006_11_gram25_rightRows.map Grid.ofRows
private theorem box22006_11_gram25_right_eq : splitChild? row22006Orientation.signs box22006_11_gram25_run0 0 0 7 11 (-82395063492341) true = box22006_11_gram25_right := by decide +kernel

private def box22006_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram25_left.bind (run row22006Orientation.signs 32 0xa18661a421a421303210a18661a421a421303210a18661a421a492a0a19021303210a186a08661a421a4a18661a480a6b096a186a08661a49083b042a042a186427661848064846086a7b4a784a774a6b086a276a164a064a9b7a8b798b7a6b7a09797b674b6b276))).map Grid.toRows)
private def box22006_11_gram26_run0 : Option (Grid 12) := box22006_11_gram26_run0Rows.map Grid.ofRows
private theorem box22006_11_gram26_run0_eq : (box22006_11_gram25_left.bind (run row22006Orientation.signs 32 0xa18661a421a421303210a18661a421a421303210a18661a421a492a0a19021303210a186a08661a421a4a18661a480a6b096a186a08661a49083b042a042a186427661848064846086a7b4a784a774a6b086a276a164a064a9b7a8b798b7a6b7a09797b674b6b276)) = box22006_11_gram26_run0 := by decide +kernel

private def box22006_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram26_run0.bind (run row22006Orientation.signs 20 0xa18661a421a421303210a18661a421a421303210a18661a421a492a0a19021303210a186a08661a4))).map Grid.toRows)
private def box22006_11_gram26_run32 : Option (Grid 12) := box22006_11_gram26_run32Rows.map Grid.ofRows
private theorem box22006_11_gram26_run32_eq : (box22006_11_gram26_run0.bind (run row22006Orientation.signs 20 0xa18661a421a421303210a18661a421a421303210a18661a421a492a0a19021303210a186a08661a4)) = box22006_11_gram26_run32 := by decide +kernel

private theorem box22006_11_gram26_run : box22006_11_gram25_left.bind (run row22006Orientation.signs 52 0xa18661a421a421303210a18661a421a421303210a18661a421a492a0a19021303210a186a08661a421a4a18661a480a6b096a186a08661a49083b042a042a186427661848064846086a7b4a784a774a6b086a276a164a064a9b7a8b798b7a6b7a09797b674b6b276) = box22006_11_gram26_run32 :=
  run_from_eq row22006Orientation.signs 32 20 0xa18661a421a421303210a18661a421a421303210a18661a421a492a0a19021303210a186a08661a421a4a18661a480a6b096a186a08661a49083b042a042a186427661848064846086a7b4a784a774a6b086a276a164a064a9b7a8b798b7a6b7a09797b674b6b276 box22006_11_gram26_run0_eq (box22006_11_gram26_run32_eq)

private def box22006_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram26_run32 0 0 6 11 (70665543035644) false).map Grid.toRows)
private def box22006_11_gram26_left : Option (Grid 12) := box22006_11_gram26_leftRows.map Grid.ofRows
private theorem box22006_11_gram26_left_eq : splitChild? row22006Orientation.signs box22006_11_gram26_run32 0 0 6 11 (70665543035644) false = box22006_11_gram26_left := by decide +kernel

private def box22006_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram26_run32 0 0 6 11 (70665543035644) true).map Grid.toRows)
private def box22006_11_gram26_right : Option (Grid 12) := box22006_11_gram26_rightRows.map Grid.ofRows
private theorem box22006_11_gram26_right_eq : splitChild? row22006Orientation.signs box22006_11_gram26_run32 0 0 6 11 (70665543035644) true = box22006_11_gram26_right := by decide +kernel

private def box22006_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram26_left.bind (run row22006Orientation.signs 23 0xa382a3428241842143212130321084a774a62186427661a4a13274baa3b8b398a6b7b39798b674b682b6b276b460))).map Grid.toRows)
private def box22006_11_gram27_run0 : Option (Grid 12) := box22006_11_gram27_run0Rows.map Grid.ofRows
private theorem box22006_11_gram27_run0_eq : (box22006_11_gram26_left.bind (run row22006Orientation.signs 23 0xa382a3428241842143212130321084a774a62186427661a4a13274baa3b8b398a6b7b39798b674b682b6b276b460)) = box22006_11_gram27_run0 := by decide +kernel

private theorem box22006_11_gram27_run : box22006_11_gram26_left.bind (run row22006Orientation.signs 23 0xa382a3428241842143212130321084a774a62186427661a4a13274baa3b8b398a6b7b39798b674b682b6b276b460) = box22006_11_gram27_run0 :=
  box22006_11_gram27_run0_eq

def box22006_11_gram27 : Tree 12 := .close 23 0xa382a3428241842143212130321084a774a62186427661a4a13274baa3b8b398a6b7b39798b674b682b6b276b460
private theorem box22006_11_gram27_checked : box22006_11_gram27.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram27_run (by decide +kernel)

private def box22006_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram26_right.bind (run row22006Orientation.signs 28 0xa942943242314321946021303210a276427621a443a2a13221303210a3b8b398a9b7a6b7b397a29798b697b674b692b6b27621a421303210))).map Grid.toRows)
private def box22006_11_gram28_run0 : Option (Grid 12) := box22006_11_gram28_run0Rows.map Grid.ofRows
private theorem box22006_11_gram28_run0_eq : (box22006_11_gram26_right.bind (run row22006Orientation.signs 28 0xa942943242314321946021303210a276427621a443a2a13221303210a3b8b398a9b7a6b7b397a29798b697b674b692b6b27621a421303210)) = box22006_11_gram28_run0 := by decide +kernel

private theorem box22006_11_gram28_run : box22006_11_gram26_right.bind (run row22006Orientation.signs 28 0xa942943242314321946021303210a276427621a443a2a13221303210a3b8b398a9b7a6b7b397a29798b697b674b692b6b27621a421303210) = box22006_11_gram28_run0 :=
  box22006_11_gram28_run0_eq

def box22006_11_gram28 : Tree 12 := .close 28 0xa942943242314321946021303210a276427621a443a2a13221303210a3b8b398a9b7a6b7b397a29798b697b674b692b6b27621a421303210
private theorem box22006_11_gram28_checked : box22006_11_gram28.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram28_run (by decide +kernel)

def box22006_11_gram26 : Tree 12 := .split 52 0xa18661a421a421303210a18661a421a421303210a18661a421a492a0a19021303210a186a08661a421a4a18661a480a6b096a186a08661a49083b042a042a186427661848064846086a7b4a784a774a6b086a276a164a064a9b7a8b798b7a6b7a09797b674b6b276 6 11 (70665543035644) box22006_11_gram27 box22006_11_gram28
private theorem box22006_11_gram26_checked : box22006_11_gram26.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram26_run box22006_11_gram26_left_eq box22006_11_gram26_right_eq box22006_11_gram27_checked box22006_11_gram28_checked

private def box22006_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram25_right.bind (run row22006Orientation.signs 21 0x213032102130321021866184908384a284604276806484a286a774a6a276b052a8b798b7a6b782b7b276))).map Grid.toRows)
private def box22006_11_gram29_run0 : Option (Grid 12) := box22006_11_gram29_run0Rows.map Grid.ofRows
private theorem box22006_11_gram29_run0_eq : (box22006_11_gram25_right.bind (run row22006Orientation.signs 21 0x213032102130321021866184908384a284604276806484a286a774a6a276b052a8b798b7a6b782b7b276)) = box22006_11_gram29_run0 := by decide +kernel

private theorem box22006_11_gram29_run : box22006_11_gram25_right.bind (run row22006Orientation.signs 21 0x213032102130321021866184908384a284604276806484a286a774a6a276b052a8b798b7a6b782b7b276) = box22006_11_gram29_run0 :=
  box22006_11_gram29_run0_eq

private def box22006_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram29_run0 0 0 6 11 (70665543035644) false).map Grid.toRows)
private def box22006_11_gram29_left : Option (Grid 12) := box22006_11_gram29_leftRows.map Grid.ofRows
private theorem box22006_11_gram29_left_eq : splitChild? row22006Orientation.signs box22006_11_gram29_run0 0 0 6 11 (70665543035644) false = box22006_11_gram29_left := by decide +kernel

private def box22006_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram29_run0 0 0 6 11 (70665543035644) true).map Grid.toRows)
private def box22006_11_gram29_right : Option (Grid 12) := box22006_11_gram29_rightRows.map Grid.ofRows
private theorem box22006_11_gram29_right_eq : splitChild? row22006Orientation.signs box22006_11_gram29_run0 0 0 6 11 (70665543035644) true = box22006_11_gram29_right := by decide +kernel

private def box22006_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram29_left.bind (run row22006Orientation.signs 28 0x826182412130321082b621b6b1864276b16561a461b2a1322130321086a774a62186a276b165618465b284a2a3b8b398a6b798b682b6b276))).map Grid.toRows)
private def box22006_11_gram30_run0 : Option (Grid 12) := box22006_11_gram30_run0Rows.map Grid.ofRows
private theorem box22006_11_gram30_run0_eq : (box22006_11_gram29_left.bind (run row22006Orientation.signs 28 0x826182412130321082b621b6b1864276b16561a461b2a1322130321086a774a62186a276b165618465b284a2a3b8b398a6b798b682b6b276)) = box22006_11_gram30_run0 := by decide +kernel

private theorem box22006_11_gram30_run : box22006_11_gram29_left.bind (run row22006Orientation.signs 28 0x826182412130321082b621b6b1864276b16561a461b2a1322130321086a774a62186a276b165618465b284a2a3b8b398a6b798b682b6b276) = box22006_11_gram30_run0 :=
  box22006_11_gram30_run0_eq

def box22006_11_gram30 : Tree 12 := .close 28 0x826182412130321082b621b6b1864276b16561a461b2a1322130321086a774a62186a276b165618465b284a2a3b8b398a6b798b682b6b276
private theorem box22006_11_gram30_checked : box22006_11_gram30.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram30_run (by decide +kernel)

private def box22006_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram29_right.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321082b6427621a484a243a2a13221303210a3b8b39886a798b674b674a62186a27642766184a16484a2b460a6b786b782b774b682b6b096b276))).map Grid.toRows)
private def box22006_11_gram31_run0 : Option (Grid 12) := box22006_11_gram31_run0Rows.map Grid.ofRows
private theorem box22006_11_gram31_run0_eq : (box22006_11_gram29_right.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321082b6427621a484a243a2a13221303210a3b8b39886a798b674b674a62186a27642766184a16484a2b460a6b786b782b774b682b6b096b276)) = box22006_11_gram31_run0 := by decide +kernel

private def box22006_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram31_run0.bind (run row22006Orientation.signs 4 0xa382a34282414231))).map Grid.toRows)
private def box22006_11_gram31_run32 : Option (Grid 12) := box22006_11_gram31_run32Rows.map Grid.ofRows
private theorem box22006_11_gram31_run32_eq : (box22006_11_gram31_run0.bind (run row22006Orientation.signs 4 0xa382a34282414231)) = box22006_11_gram31_run32 := by decide +kernel

private theorem box22006_11_gram31_run : box22006_11_gram29_right.bind (run row22006Orientation.signs 36 0xa382a34282414231842143212130321082b6427621a484a243a2a13221303210a3b8b39886a798b674b674a62186a27642766184a16484a2b460a6b786b782b774b682b6b096b276) = box22006_11_gram31_run32 :=
  run_from_eq row22006Orientation.signs 32 4 0xa382a34282414231842143212130321082b6427621a484a243a2a13221303210a3b8b39886a798b674b674a62186a27642766184a16484a2b460a6b786b782b774b682b6b096b276 box22006_11_gram31_run0_eq (box22006_11_gram31_run32_eq)

def box22006_11_gram31 : Tree 12 := .close 36 0xa382a34282414231842143212130321082b6427621a484a243a2a13221303210a3b8b39886a798b674b674a62186a27642766184a16484a2b460a6b786b782b774b682b6b096b276
private theorem box22006_11_gram31_checked : box22006_11_gram31.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram31_run (by decide +kernel)

def box22006_11_gram29 : Tree 12 := .split 21 0x213032102130321021866184908384a284604276806484a286a774a6a276b052a8b798b7a6b782b7b276 6 11 (70665543035644) box22006_11_gram30 box22006_11_gram31
private theorem box22006_11_gram29_checked : box22006_11_gram29.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram29_run box22006_11_gram29_left_eq box22006_11_gram29_right_eq box22006_11_gram30_checked box22006_11_gram31_checked

def box22006_11_gram25 : Tree 12 := .split 6 0x7064a6b886b798a797b674b6 7 11 (-82395063492341) box22006_11_gram26 box22006_11_gram29
private theorem box22006_11_gram25_checked : box22006_11_gram25.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram25_run box22006_11_gram25_left_eq box22006_11_gram25_right_eq box22006_11_gram26_checked box22006_11_gram29_checked

private def box22006_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram24_right.bind (run row22006Orientation.signs 5 0x706498a784a797b674b6))).map Grid.toRows)
private def box22006_11_gram32_run0 : Option (Grid 12) := box22006_11_gram32_run0Rows.map Grid.ofRows
private theorem box22006_11_gram32_run0_eq : (box22006_11_gram24_right.bind (run row22006Orientation.signs 5 0x706498a784a797b674b6)) = box22006_11_gram32_run0 := by decide +kernel

private theorem box22006_11_gram32_run : box22006_11_gram24_right.bind (run row22006Orientation.signs 5 0x706498a784a797b674b6) = box22006_11_gram32_run0 :=
  box22006_11_gram32_run0_eq

private def box22006_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram32_run0 0 0 7 11 (-82395063492341) false).map Grid.toRows)
private def box22006_11_gram32_left : Option (Grid 12) := box22006_11_gram32_leftRows.map Grid.ofRows
private theorem box22006_11_gram32_left_eq : splitChild? row22006Orientation.signs box22006_11_gram32_run0 0 0 7 11 (-82395063492341) false = box22006_11_gram32_left := by decide +kernel

private def box22006_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram32_run0 0 0 7 11 (-82395063492341) true).map Grid.toRows)
private def box22006_11_gram32_right : Option (Grid 12) := box22006_11_gram32_rightRows.map Grid.ofRows
private theorem box22006_11_gram32_right_eq : splitChild? row22006Orientation.signs box22006_11_gram32_run0 0 0 7 11 (-82395063492341) true = box22006_11_gram32_right := by decide +kernel

private def box22006_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram32_left.bind (run row22006Orientation.signs 32 0x94a2a6429240a29794a29240a29794a29240a297908394a294609240b0968064b0839083a0428042946084a7b39782a64276a9b7a8b798b7a6b786b797b674b692b6b276))).map Grid.toRows)
private def box22006_11_gram33_run0 : Option (Grid 12) := box22006_11_gram33_run0Rows.map Grid.ofRows
private theorem box22006_11_gram33_run0_eq : (box22006_11_gram32_left.bind (run row22006Orientation.signs 32 0x94a2a6429240a29794a29240a29794a29240a297908394a294609240b0968064b0839083a0428042946084a7b39782a64276a9b7a8b798b7a6b786b797b674b692b6b276)) = box22006_11_gram33_run0 := by decide +kernel

private def box22006_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram33_run0.bind (run row22006Orientation.signs 2 0x94a2a642))).map Grid.toRows)
private def box22006_11_gram33_run32 : Option (Grid 12) := box22006_11_gram33_run32Rows.map Grid.ofRows
private theorem box22006_11_gram33_run32_eq : (box22006_11_gram33_run0.bind (run row22006Orientation.signs 2 0x94a2a642)) = box22006_11_gram33_run32 := by decide +kernel

private theorem box22006_11_gram33_run : box22006_11_gram32_left.bind (run row22006Orientation.signs 34 0x94a2a6429240a29794a29240a29794a29240a297908394a294609240b0968064b0839083a0428042946084a7b39782a64276a9b7a8b798b7a6b786b797b674b692b6b276) = box22006_11_gram33_run32 :=
  run_from_eq row22006Orientation.signs 32 2 0x94a2a6429240a29794a29240a29794a29240a297908394a294609240b0968064b0839083a0428042946084a7b39782a64276a9b7a8b798b7a6b786b797b674b692b6b276 box22006_11_gram33_run0_eq (box22006_11_gram33_run32_eq)

private def box22006_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram33_run32 0 0 6 11 (87858843408970) false).map Grid.toRows)
private def box22006_11_gram33_left : Option (Grid 12) := box22006_11_gram33_leftRows.map Grid.ofRows
private theorem box22006_11_gram33_left_eq : splitChild? row22006Orientation.signs box22006_11_gram33_run32 0 0 6 11 (87858843408970) false = box22006_11_gram33_left := by decide +kernel

private def box22006_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram33_run32 0 0 6 11 (87858843408970) true).map Grid.toRows)
private def box22006_11_gram33_right : Option (Grid 12) := box22006_11_gram33_rightRows.map Grid.ofRows
private theorem box22006_11_gram33_right_eq : splitChild? row22006Orientation.signs box22006_11_gram33_run32 0 0 6 11 (87858843408970) true = box22006_11_gram33_right := by decide +kernel

private def box22006_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram33_left.bind (run row22006Orientation.signs 16 0x207670a460a4a06460b2a0927092b042a9b7a6b7b4a7a297a09797b692b6b276))).map Grid.toRows)
private def box22006_11_gram34_run0 : Option (Grid 12) := box22006_11_gram34_run0Rows.map Grid.ofRows
private theorem box22006_11_gram34_run0_eq : (box22006_11_gram33_left.bind (run row22006Orientation.signs 16 0x207670a460a4a06460b2a0927092b042a9b7a6b7b4a7a297a09797b692b6b276)) = box22006_11_gram34_run0 := by decide +kernel

private theorem box22006_11_gram34_run : box22006_11_gram33_left.bind (run row22006Orientation.signs 16 0x207670a460a4a06460b2a0927092b042a9b7a6b7b4a7a297a09797b692b6b276) = box22006_11_gram34_run0 :=
  box22006_11_gram34_run0_eq

def box22006_11_gram34 : Tree 12 := .close 16 0x207670a460a4a06460b2a0927092b042a9b7a6b7b4a7a297a09797b692b6b276
private theorem box22006_11_gram34_checked : box22006_11_gram34.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram34_run (by decide +kernel)

private def box22006_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram33_right.bind (run row22006Orientation.signs 4 0x942092b6b2769240))).map Grid.toRows)
private def box22006_11_gram35_run0 : Option (Grid 12) := box22006_11_gram35_run0Rows.map Grid.ofRows
private theorem box22006_11_gram35_run0_eq : (box22006_11_gram33_right.bind (run row22006Orientation.signs 4 0x942092b6b2769240)) = box22006_11_gram35_run0 := by decide +kernel

private theorem box22006_11_gram35_run : box22006_11_gram33_right.bind (run row22006Orientation.signs 4 0x942092b6b2769240) = box22006_11_gram35_run0 :=
  box22006_11_gram35_run0_eq

def box22006_11_gram35 : Tree 12 := .close 4 0x942092b6b2769240
private theorem box22006_11_gram35_checked : box22006_11_gram35.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram35_run (by decide +kernel)

def box22006_11_gram33 : Tree 12 := .split 34 0x94a2a6429240a29794a29240a29794a29240a297908394a294609240b0968064b0839083a0428042946084a7b39782a64276a9b7a8b798b7a6b786b797b674b692b6b276 6 11 (87858843408970) box22006_11_gram34 box22006_11_gram35
private theorem box22006_11_gram33_checked : box22006_11_gram33.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box22006_11_gram33_run box22006_11_gram33_left_eq box22006_11_gram33_right_eq box22006_11_gram34_checked box22006_11_gram35_checked

private def box22006_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram32_right.bind (run row22006Orientation.signs 23 0xb096908380a6a086a04280429460a276a064a6b782a6b052a6b8a3b8b398a9b7a8b798b7a6b786b7a09797b6b276))).map Grid.toRows)
private def box22006_11_gram36_run0 : Option (Grid 12) := box22006_11_gram36_run0Rows.map Grid.ofRows
private theorem box22006_11_gram36_run0_eq : (box22006_11_gram32_right.bind (run row22006Orientation.signs 23 0xb096908380a6a086a04280429460a276a064a6b782a6b052a6b8a3b8b398a9b7a8b798b7a6b786b7a09797b6b276)) = box22006_11_gram36_run0 := by decide +kernel

private theorem box22006_11_gram36_run : box22006_11_gram32_right.bind (run row22006Orientation.signs 23 0xb096908380a6a086a04280429460a276a064a6b782a6b052a6b8a3b8b398a9b7a8b798b7a6b786b7a09797b6b276) = box22006_11_gram36_run0 :=
  box22006_11_gram36_run0_eq

private def box22006_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram36_run0 0 0 6 11 (87858843408970) false).map Grid.toRows)
private def box22006_11_gram36_left : Option (Grid 12) := box22006_11_gram36_leftRows.map Grid.ofRows
private theorem box22006_11_gram36_left_eq : splitChild? row22006Orientation.signs box22006_11_gram36_run0 0 0 6 11 (87858843408970) false = box22006_11_gram36_left := by decide +kernel

private def box22006_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram36_run0 0 0 6 11 (87858843408970) true).map Grid.toRows)
private def box22006_11_gram36_right : Option (Grid 12) := box22006_11_gram36_rightRows.map Grid.ofRows
private theorem box22006_11_gram36_right_eq : splitChild? row22006Orientation.signs box22006_11_gram36_run0 0 0 6 11 (87858843408970) true = box22006_11_gram36_right := by decide +kernel

private def box22006_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram36_left.bind (run row22006Orientation.signs 22 0xb0a7b09660a4a06460a2a092709292a070b6b096a086a276908360b270a9a9b7a6b786b798b697b692b6b276))).map Grid.toRows)
private def box22006_11_gram37_run0 : Option (Grid 12) := box22006_11_gram37_run0Rows.map Grid.ofRows
private theorem box22006_11_gram37_run0_eq : (box22006_11_gram36_left.bind (run row22006Orientation.signs 22 0xb0a7b09660a4a06460a2a092709292a070b6b096a086a276908360b270a9a9b7a6b786b798b697b692b6b276)) = box22006_11_gram37_run0 := by decide +kernel

private theorem box22006_11_gram37_run : box22006_11_gram36_left.bind (run row22006Orientation.signs 22 0xb0a7b09660a4a06460a2a092709292a070b6b096a086a276908360b270a9a9b7a6b786b798b697b692b6b276) = box22006_11_gram37_run0 :=
  box22006_11_gram37_run0_eq

def box22006_11_gram37 : Tree 12 := .close 22 0xb0a7b09660a4a06460a2a092709292a070b6b096a086a276908360b270a9a9b7a6b786b798b697b692b6b276
private theorem box22006_11_gram37_checked : box22006_11_gram37.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram37_run (by decide +kernel)

private def box22006_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram36_right.bind (run row22006Orientation.signs 19 0x943232514231432132a0213032a9a3b8a9b7a297a09797b692b670b6b096b386b27663a243a2))).map Grid.toRows)
private def box22006_11_gram38_run0 : Option (Grid 12) := box22006_11_gram38_run0Rows.map Grid.ofRows
private theorem box22006_11_gram38_run0_eq : (box22006_11_gram36_right.bind (run row22006Orientation.signs 19 0x943232514231432132a0213032a9a3b8a9b7a297a09797b692b670b6b096b386b27663a243a2)) = box22006_11_gram38_run0 := by decide +kernel

private theorem box22006_11_gram38_run : box22006_11_gram36_right.bind (run row22006Orientation.signs 19 0x943232514231432132a0213032a9a3b8a9b7a297a09797b692b670b6b096b386b27663a243a2) = box22006_11_gram38_run0 :=
  box22006_11_gram38_run0_eq

def box22006_11_gram38 : Tree 12 := .close 19 0x943232514231432132a0213032a9a3b8a9b7a297a09797b692b670b6b096b386b27663a243a2
private theorem box22006_11_gram38_checked : box22006_11_gram38.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram38_run (by decide +kernel)

def box22006_11_gram36 : Tree 12 := .split 23 0xb096908380a6a086a04280429460a276a064a6b782a6b052a6b8a3b8b398a9b7a8b798b7a6b786b7a09797b6b276 6 11 (87858843408970) box22006_11_gram37 box22006_11_gram38
private theorem box22006_11_gram36_checked : box22006_11_gram36.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram36_run box22006_11_gram36_left_eq box22006_11_gram36_right_eq box22006_11_gram37_checked box22006_11_gram38_checked

def box22006_11_gram32 : Tree 12 := .split 5 0x706498a784a797b674b6 7 11 (-82395063492341) box22006_11_gram33 box22006_11_gram36
private theorem box22006_11_gram32_checked : box22006_11_gram32.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram32_run box22006_11_gram32_left_eq box22006_11_gram32_right_eq box22006_11_gram33_checked box22006_11_gram36_checked

def box22006_11_gram24 : Tree 12 := .split 1 0xa8b7 6 11 (79262193222307) box22006_11_gram25 box22006_11_gram32
private theorem box22006_11_gram24_checked : box22006_11_gram24.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram24_run box22006_11_gram24_left_eq box22006_11_gram24_right_eq box22006_11_gram25_checked box22006_11_gram32_checked

def box22006_11_gram18 : Tree 12 := .split 0 0x0 7 11 (-93337617770343) box22006_11_gram19 box22006_11_gram24
theorem box22006_11_gram18_checked : box22006_11_gram18.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram18_run box22006_11_gram18_left_eq box22006_11_gram18_right_eq box22006_11_gram19_checked box22006_11_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
