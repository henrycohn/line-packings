module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.Bounds

/-! # Gram checks for row 22006 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22006_12_gram22_run : box22006_12_gram4_right.bind (run row22006Orientation.signs 0 0x0) = box22006_12_gram4_right :=
  run_from_zero row22006Orientation.signs 0 box22006_12_gram4_right

private def box22006_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram4_right 0 0 7 11 (-93302386778635) false).map Grid.toRows)
private def box22006_12_gram22_left : Option (Grid 12) := box22006_12_gram22_leftRows.map Grid.ofRows
private theorem box22006_12_gram22_left_eq : splitChild? row22006Orientation.signs box22006_12_gram4_right 0 0 7 11 (-93302386778635) false = box22006_12_gram22_left := by decide +kernel

private def box22006_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram4_right 0 0 7 11 (-93302386778635) true).map Grid.toRows)
private def box22006_12_gram22_right : Option (Grid 12) := box22006_12_gram22_rightRows.map Grid.ofRows
private theorem box22006_12_gram22_right_eq : splitChild? row22006Orientation.signs box22006_12_gram4_right 0 0 7 11 (-93302386778635) true = box22006_12_gram22_right := by decide +kernel

private def box22006_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram22_left.bind (run row22006Orientation.signs 5 0x637263b973b8a8b7b397))).map Grid.toRows)
private def box22006_12_gram23_run0 : Option (Grid 12) := box22006_12_gram23_run0Rows.map Grid.ofRows
private theorem box22006_12_gram23_run0_eq : (box22006_12_gram22_left.bind (run row22006Orientation.signs 5 0x637263b973b8a8b7b397)) = box22006_12_gram23_run0 := by decide +kernel

private theorem box22006_12_gram23_run : box22006_12_gram22_left.bind (run row22006Orientation.signs 5 0x637263b973b8a8b7b397) = box22006_12_gram23_run0 :=
  box22006_12_gram23_run0_eq

private def box22006_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram23_run0 0 0 6 11 (79062393365610) false).map Grid.toRows)
private def box22006_12_gram23_left : Option (Grid 12) := box22006_12_gram23_leftRows.map Grid.ofRows
private theorem box22006_12_gram23_left_eq : splitChild? row22006Orientation.signs box22006_12_gram23_run0 0 0 6 11 (79062393365610) false = box22006_12_gram23_left := by decide +kernel

private def box22006_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram23_run0 0 0 6 11 (79062393365610) true).map Grid.toRows)
private def box22006_12_gram23_right : Option (Grid 12) := box22006_12_gram23_rightRows.map Grid.ofRows
private theorem box22006_12_gram23_right_eq : splitChild? row22006Orientation.signs box22006_12_gram23_run0 0 0 6 11 (79062393365610) true = box22006_12_gram23_right := by decide +kernel

private def box22006_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram23_left.bind (run row22006Orientation.signs 2 0x84a774b6))).map Grid.toRows)
private def box22006_12_gram24_run0 : Option (Grid 12) := box22006_12_gram24_run0Rows.map Grid.ofRows
private theorem box22006_12_gram24_run0_eq : (box22006_12_gram23_left.bind (run row22006Orientation.signs 2 0x84a774b6)) = box22006_12_gram24_run0 := by decide +kernel

private theorem box22006_12_gram24_run : box22006_12_gram23_left.bind (run row22006Orientation.signs 2 0x84a774b6) = box22006_12_gram24_run0 :=
  box22006_12_gram24_run0_eq

private def box22006_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram24_run0 0 0 7 11 (-104056390865289) false).map Grid.toRows)
private def box22006_12_gram24_left : Option (Grid 12) := box22006_12_gram24_leftRows.map Grid.ofRows
private theorem box22006_12_gram24_left_eq : splitChild? row22006Orientation.signs box22006_12_gram24_run0 0 0 7 11 (-104056390865289) false = box22006_12_gram24_left := by decide +kernel

private def box22006_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram24_run0 0 0 7 11 (-104056390865289) true).map Grid.toRows)
private def box22006_12_gram24_right : Option (Grid 12) := box22006_12_gram24_rightRows.map Grid.ofRows
private theorem box22006_12_gram24_right_eq : splitChild? row22006Orientation.signs box22006_12_gram24_run0 0 0 7 11 (-104056390865289) true = box22006_12_gram24_right := by decide +kernel

private def box22006_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram24_left.bind (run row22006Orientation.signs 32 0x2176617561a4a16471537562536271626152a6326532a1322130321021a46184a132423121303210a3b884a7b387a28782b621a4718343a2a132846074ba63b9a3b873b8a8b786b765b784a7b397b38774b6b276))).map Grid.toRows)
private def box22006_12_gram25_run0 : Option (Grid 12) := box22006_12_gram25_run0Rows.map Grid.ofRows
private theorem box22006_12_gram25_run0_eq : (box22006_12_gram24_left.bind (run row22006Orientation.signs 32 0x2176617561a4a16471537562536271626152a6326532a1322130321021a46184a132423121303210a3b884a7b387a28782b621a4718343a2a132846074ba63b9a3b873b8a8b786b765b784a7b397b38774b6b276)) = box22006_12_gram25_run0 := by decide +kernel

private def box22006_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram25_run0.bind (run row22006Orientation.signs 10 0x2176617561a4a16471537562536271626152a632))).map Grid.toRows)
private def box22006_12_gram25_run32 : Option (Grid 12) := box22006_12_gram25_run32Rows.map Grid.ofRows
private theorem box22006_12_gram25_run32_eq : (box22006_12_gram25_run0.bind (run row22006Orientation.signs 10 0x2176617561a4a16471537562536271626152a632)) = box22006_12_gram25_run32 := by decide +kernel

private theorem box22006_12_gram25_run : box22006_12_gram24_left.bind (run row22006Orientation.signs 42 0x2176617561a4a16471537562536271626152a6326532a1322130321021a46184a132423121303210a3b884a7b387a28782b621a4718343a2a132846074ba63b9a3b873b8a8b786b765b784a7b397b38774b6b276) = box22006_12_gram25_run32 :=
  run_from_eq row22006Orientation.signs 32 10 0x2176617561a4a16471537562536271626152a6326532a1322130321021a46184a132423121303210a3b884a7b387a28782b621a4718343a2a132846074ba63b9a3b873b8a8b786b765b784a7b397b38774b6b276 box22006_12_gram25_run0_eq (box22006_12_gram25_run32_eq)

def box22006_12_gram25 : Tree 12 := .close 42 0x2176617561a4a16471537562536271626152a6326532a1322130321021a46184a132423121303210a3b884a7b387a28782b621a4718343a2a132846074ba63b9a3b873b8a8b786b765b784a7b397b38774b6b276
private theorem box22006_12_gram25_checked : box22006_12_gram25.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram25_run (by decide +kernel)

private def box22006_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram24_right.bind (run row22006Orientation.signs 32 0xa3424231432121303210a3b8b396b38621a443a26372a132423121303210a3b8b39621a443a26372423121303210a18661a421a443a22130321086a7a186a27621a46184a6b784a7a18661848460a6b8a3b8a8b7a6b786b7b387))).map Grid.toRows)
private def box22006_12_gram26_run0 : Option (Grid 12) := box22006_12_gram26_run0Rows.map Grid.ofRows
private theorem box22006_12_gram26_run0_eq : (box22006_12_gram24_right.bind (run row22006Orientation.signs 32 0xa3424231432121303210a3b8b396b38621a443a26372a132423121303210a3b8b39621a443a26372423121303210a18661a421a443a22130321086a7a186a27621a46184a6b784a7a18661848460a6b8a3b8a8b7a6b786b7b387)) = box22006_12_gram26_run0 := by decide +kernel

private def box22006_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram26_run0.bind (run row22006Orientation.signs 13 0xa3424231432121303210a3b8b396b38621a443a26372a1324231))).map Grid.toRows)
private def box22006_12_gram26_run32 : Option (Grid 12) := box22006_12_gram26_run32Rows.map Grid.ofRows
private theorem box22006_12_gram26_run32_eq : (box22006_12_gram26_run0.bind (run row22006Orientation.signs 13 0xa3424231432121303210a3b8b396b38621a443a26372a1324231)) = box22006_12_gram26_run32 := by decide +kernel

private theorem box22006_12_gram26_run : box22006_12_gram24_right.bind (run row22006Orientation.signs 45 0xa3424231432121303210a3b8b396b38621a443a26372a132423121303210a3b8b39621a443a26372423121303210a18661a421a443a22130321086a7a186a27621a46184a6b784a7a18661848460a6b8a3b8a8b7a6b786b7b387) = box22006_12_gram26_run32 :=
  run_from_eq row22006Orientation.signs 32 13 0xa3424231432121303210a3b8b396b38621a443a26372a132423121303210a3b8b39621a443a26372423121303210a18661a421a443a22130321086a7a186a27621a46184a6b784a7a18661848460a6b8a3b8a8b7a6b786b7b387 box22006_12_gram26_run0_eq (box22006_12_gram26_run32_eq)

def box22006_12_gram26 : Tree 12 := .close 45 0xa3424231432121303210a3b8b396b38621a443a26372a132423121303210a3b8b39621a443a26372423121303210a18661a421a443a22130321086a7a186a27621a46184a6b784a7a18661848460a6b8a3b8a8b7a6b786b7b387
private theorem box22006_12_gram26_checked : box22006_12_gram26.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram26_run (by decide +kernel)

def box22006_12_gram24 : Tree 12 := .split 2 0x84a774b6 7 11 (-104056390865289) box22006_12_gram25 box22006_12_gram26
private theorem box22006_12_gram24_checked : box22006_12_gram24.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram24_run box22006_12_gram24_left_eq box22006_12_gram24_right_eq box22006_12_gram25_checked box22006_12_gram26_checked

private def box22006_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram23_right.bind (run row22006Orientation.signs 16 0x423143212130321032b6b396b38621b543a2635263b9a3b865b7b396b186b276))).map Grid.toRows)
private def box22006_12_gram27_run0 : Option (Grid 12) := box22006_12_gram27_run0Rows.map Grid.ofRows
private theorem box22006_12_gram27_run0_eq : (box22006_12_gram23_right.bind (run row22006Orientation.signs 16 0x423143212130321032b6b396b38621b543a2635263b9a3b865b7b396b186b276)) = box22006_12_gram27_run0 := by decide +kernel

private theorem box22006_12_gram27_run : box22006_12_gram23_right.bind (run row22006Orientation.signs 16 0x423143212130321032b6b396b38621b543a2635263b9a3b865b7b396b186b276) = box22006_12_gram27_run0 :=
  box22006_12_gram27_run0_eq

def box22006_12_gram27 : Tree 12 := .close 16 0x423143212130321032b6b396b38621b543a2635263b9a3b865b7b396b186b276
private theorem box22006_12_gram27_checked : box22006_12_gram27.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram27_run (by decide +kernel)

def box22006_12_gram23 : Tree 12 := .split 5 0x637263b973b8a8b7b397 6 11 (79062393365610) box22006_12_gram24 box22006_12_gram27
private theorem box22006_12_gram23_checked : box22006_12_gram23.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram23_run box22006_12_gram23_left_eq box22006_12_gram23_right_eq box22006_12_gram24_checked box22006_12_gram27_checked

private def box22006_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram22_right.bind (run row22006Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box22006_12_gram28_run0 : Option (Grid 12) := box22006_12_gram28_run0Rows.map Grid.ofRows
private theorem box22006_12_gram28_run0_eq : (box22006_12_gram22_right.bind (run row22006Orientation.signs 1 0xa8b7)) = box22006_12_gram28_run0 := by decide +kernel

private theorem box22006_12_gram28_run : box22006_12_gram22_right.bind (run row22006Orientation.signs 1 0xa8b7) = box22006_12_gram28_run0 :=
  box22006_12_gram28_run0_eq

private def box22006_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram28_run0 0 0 6 11 (79062393365610) false).map Grid.toRows)
private def box22006_12_gram28_left : Option (Grid 12) := box22006_12_gram28_leftRows.map Grid.ofRows
private theorem box22006_12_gram28_left_eq : splitChild? row22006Orientation.signs box22006_12_gram28_run0 0 0 6 11 (79062393365610) false = box22006_12_gram28_left := by decide +kernel

private def box22006_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram28_run0 0 0 6 11 (79062393365610) true).map Grid.toRows)
private def box22006_12_gram28_right : Option (Grid 12) := box22006_12_gram28_rightRows.map Grid.ofRows
private theorem box22006_12_gram28_right_eq : splitChild? row22006Orientation.signs box22006_12_gram28_run0 0 0 6 11 (79062393365610) true = box22006_12_gram28_right := by decide +kernel

private def box22006_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram28_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6))).map Grid.toRows)
private def box22006_12_gram29_run0 : Option (Grid 12) := box22006_12_gram29_run0Rows.map Grid.ofRows
private theorem box22006_12_gram29_run0_eq : (box22006_12_gram28_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6)) = box22006_12_gram29_run0 := by decide +kernel

private theorem box22006_12_gram29_run : box22006_12_gram28_left.bind (run row22006Orientation.signs 6 0x7064a6b886b798a797b674b6) = box22006_12_gram29_run0 :=
  box22006_12_gram29_run0_eq

private def box22006_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram29_run0 0 0 7 11 (-82548382691981) false).map Grid.toRows)
private def box22006_12_gram29_left : Option (Grid 12) := box22006_12_gram29_leftRows.map Grid.ofRows
private theorem box22006_12_gram29_left_eq : splitChild? row22006Orientation.signs box22006_12_gram29_run0 0 0 7 11 (-82548382691981) false = box22006_12_gram29_left := by decide +kernel

private def box22006_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram29_run0 0 0 7 11 (-82548382691981) true).map Grid.toRows)
private def box22006_12_gram29_right : Option (Grid 12) := box22006_12_gram29_rightRows.map Grid.ofRows
private theorem box22006_12_gram29_right_eq : splitChild? row22006Orientation.signs box22006_12_gram29_run0 0 0 7 11 (-82548382691981) true = box22006_12_gram29_right := by decide +kernel

private def box22006_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram29_left.bind (run row22006Orientation.signs 19 0xb0969083b0424276806486a7b4a784a774a6b086a276a064a8b798b7a6b7a09797b674b6b276))).map Grid.toRows)
private def box22006_12_gram30_run0 : Option (Grid 12) := box22006_12_gram30_run0Rows.map Grid.ofRows
private theorem box22006_12_gram30_run0_eq : (box22006_12_gram29_left.bind (run row22006Orientation.signs 19 0xb0969083b0424276806486a7b4a784a774a6b086a276a064a8b798b7a6b7a09797b674b6b276)) = box22006_12_gram30_run0 := by decide +kernel

private theorem box22006_12_gram30_run : box22006_12_gram29_left.bind (run row22006Orientation.signs 19 0xb0969083b0424276806486a7b4a784a774a6b086a276a064a8b798b7a6b7a09797b674b6b276) = box22006_12_gram30_run0 :=
  box22006_12_gram30_run0_eq

private def box22006_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram30_run0 0 0 6 11 (70681721514460) false).map Grid.toRows)
private def box22006_12_gram30_left : Option (Grid 12) := box22006_12_gram30_leftRows.map Grid.ofRows
private theorem box22006_12_gram30_left_eq : splitChild? row22006Orientation.signs box22006_12_gram30_run0 0 0 6 11 (70681721514460) false = box22006_12_gram30_left := by decide +kernel

private def box22006_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram30_run0 0 0 6 11 (70681721514460) true).map Grid.toRows)
private def box22006_12_gram30_right : Option (Grid 12) := box22006_12_gram30_rightRows.map Grid.ofRows
private theorem box22006_12_gram30_right_eq : splitChild? row22006Orientation.signs box22006_12_gram30_run0 0 0 6 11 (70681721514460) true = box22006_12_gram30_right := by decide +kernel

private def box22006_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram30_left.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321084a774b682b6427621a443a2a132a190b46021303210a3b8b39886a798b674a6b0962186a27642766184908384a28460a6b786b782b7b39798b674b682b6b276b460))).map Grid.toRows)
private def box22006_12_gram31_run0 : Option (Grid 12) := box22006_12_gram31_run0Rows.map Grid.ofRows
private theorem box22006_12_gram31_run0_eq : (box22006_12_gram30_left.bind (run row22006Orientation.signs 32 0xa382a34282414231842143212130321084a774b682b6427621a443a2a132a190b46021303210a3b8b39886a798b674a6b0962186a27642766184908384a28460a6b786b782b7b39798b674b682b6b276b460)) = box22006_12_gram31_run0 := by decide +kernel

private def box22006_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram31_run0.bind (run row22006Orientation.signs 9 0xa382a34282414231842143212130321084a7))).map Grid.toRows)
private def box22006_12_gram31_run32 : Option (Grid 12) := box22006_12_gram31_run32Rows.map Grid.ofRows
private theorem box22006_12_gram31_run32_eq : (box22006_12_gram31_run0.bind (run row22006Orientation.signs 9 0xa382a34282414231842143212130321084a7)) = box22006_12_gram31_run32 := by decide +kernel

private theorem box22006_12_gram31_run : box22006_12_gram30_left.bind (run row22006Orientation.signs 41 0xa382a34282414231842143212130321084a774b682b6427621a443a2a132a190b46021303210a3b8b39886a798b674a6b0962186a27642766184908384a28460a6b786b782b7b39798b674b682b6b276b460) = box22006_12_gram31_run32 :=
  run_from_eq row22006Orientation.signs 32 9 0xa382a34282414231842143212130321084a774b682b6427621a443a2a132a190b46021303210a3b8b39886a798b674a6b0962186a27642766184908384a28460a6b786b782b7b39798b674b682b6b276b460 box22006_12_gram31_run0_eq (box22006_12_gram31_run32_eq)

def box22006_12_gram31 : Tree 12 := .close 41 0xa382a34282414231842143212130321084a774b682b6427621a443a2a132a190b46021303210a3b8b39886a798b674a6b0962186a27642766184908384a28460a6b786b782b7b39798b674b682b6b276b460
private theorem box22006_12_gram31_checked : box22006_12_gram31.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram31_run (by decide +kernel)

private def box22006_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram30_right.bind (run row22006Orientation.signs 32 0x432132a0a390a340a240213043103210427621a443a290a240a2a092a04292a0a3b874a6a186a086a276427661849083a042a9b7a6b786b784a7b39798b697b674b692b6b276))).map Grid.toRows)
private def box22006_12_gram32_run0 : Option (Grid 12) := box22006_12_gram32_run0Rows.map Grid.ofRows
private theorem box22006_12_gram32_run0_eq : (box22006_12_gram30_right.bind (run row22006Orientation.signs 32 0x432132a0a390a340a240213043103210427621a443a290a240a2a092a04292a0a3b874a6a186a086a276427661849083a042a9b7a6b786b784a7b39798b697b674b692b6b276)) = box22006_12_gram32_run0 := by decide +kernel

private def box22006_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram32_run0.bind (run row22006Orientation.signs 3 0x432132a0a390))).map Grid.toRows)
private def box22006_12_gram32_run32 : Option (Grid 12) := box22006_12_gram32_run32Rows.map Grid.ofRows
private theorem box22006_12_gram32_run32_eq : (box22006_12_gram32_run0.bind (run row22006Orientation.signs 3 0x432132a0a390)) = box22006_12_gram32_run32 := by decide +kernel

private theorem box22006_12_gram32_run : box22006_12_gram30_right.bind (run row22006Orientation.signs 35 0x432132a0a390a340a240213043103210427621a443a290a240a2a092a04292a0a3b874a6a186a086a276427661849083a042a9b7a6b786b784a7b39798b697b674b692b6b276) = box22006_12_gram32_run32 :=
  run_from_eq row22006Orientation.signs 32 3 0x432132a0a390a340a240213043103210427621a443a290a240a2a092a04292a0a3b874a6a186a086a276427661849083a042a9b7a6b786b784a7b39798b697b674b692b6b276 box22006_12_gram32_run0_eq (box22006_12_gram32_run32_eq)

def box22006_12_gram32 : Tree 12 := .close 35 0x432132a0a390a340a240213043103210427621a443a290a240a2a092a04292a0a3b874a6a186a086a276427661849083a042a9b7a6b786b784a7b39798b697b674b692b6b276
private theorem box22006_12_gram32_checked : box22006_12_gram32.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram32_run (by decide +kernel)

def box22006_12_gram30 : Tree 12 := .split 19 0xb0969083b0424276806486a7b4a784a774a6b086a276a064a8b798b7a6b7a09797b674b6b276 6 11 (70681721514460) box22006_12_gram31 box22006_12_gram32
private theorem box22006_12_gram30_checked : box22006_12_gram30.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram30_run box22006_12_gram30_left_eq box22006_12_gram30_right_eq box22006_12_gram31_checked box22006_12_gram32_checked

private def box22006_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram29_right.bind (run row22006Orientation.signs 8 0x4276846086a784a774a6a276a8b7a6b7))).map Grid.toRows)
private def box22006_12_gram33_run0 : Option (Grid 12) := box22006_12_gram33_run0Rows.map Grid.ofRows
private theorem box22006_12_gram33_run0_eq : (box22006_12_gram29_right.bind (run row22006Orientation.signs 8 0x4276846086a784a774a6a276a8b7a6b7)) = box22006_12_gram33_run0 := by decide +kernel

private theorem box22006_12_gram33_run : box22006_12_gram29_right.bind (run row22006Orientation.signs 8 0x4276846086a784a774a6a276a8b7a6b7) = box22006_12_gram33_run0 :=
  box22006_12_gram33_run0_eq

private def box22006_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram33_run0 0 0 6 11 (70681721514460) false).map Grid.toRows)
private def box22006_12_gram33_left : Option (Grid 12) := box22006_12_gram33_leftRows.map Grid.ofRows
private theorem box22006_12_gram33_left_eq : splitChild? row22006Orientation.signs box22006_12_gram33_run0 0 0 6 11 (70681721514460) false = box22006_12_gram33_left := by decide +kernel

private def box22006_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram33_run0 0 0 6 11 (70681721514460) true).map Grid.toRows)
private def box22006_12_gram33_right : Option (Grid 12) := box22006_12_gram33_rightRows.map Grid.ofRows
private theorem box22006_12_gram33_right_eq : splitChild? row22006Orientation.signs box22006_12_gram33_run0 0 0 6 11 (70681721514460) true = box22006_12_gram33_right := by decide +kernel

private def box22006_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram33_left.bind (run row22006Orientation.signs 32 0xa04343a2a382a342a0428241423140314321213032102186427661a484a243a2a1322130321086a774a62186a086a2766184806484a2a3b8b398a6b782b798b682b6b276))).map Grid.toRows)
private def box22006_12_gram34_run0 : Option (Grid 12) := box22006_12_gram34_run0Rows.map Grid.ofRows
private theorem box22006_12_gram34_run0_eq : (box22006_12_gram33_left.bind (run row22006Orientation.signs 32 0xa04343a2a382a342a0428241423140314321213032102186427661a484a243a2a1322130321086a774a62186a086a2766184806484a2a3b8b398a6b782b798b682b6b276)) = box22006_12_gram34_run0 := by decide +kernel

private def box22006_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram34_run0.bind (run row22006Orientation.signs 2 0xa04343a2))).map Grid.toRows)
private def box22006_12_gram34_run32 : Option (Grid 12) := box22006_12_gram34_run32Rows.map Grid.ofRows
private theorem box22006_12_gram34_run32_eq : (box22006_12_gram34_run0.bind (run row22006Orientation.signs 2 0xa04343a2)) = box22006_12_gram34_run32 := by decide +kernel

private theorem box22006_12_gram34_run : box22006_12_gram33_left.bind (run row22006Orientation.signs 34 0xa04343a2a382a342a0428241423140314321213032102186427661a484a243a2a1322130321086a774a62186a086a2766184806484a2a3b8b398a6b782b798b682b6b276) = box22006_12_gram34_run32 :=
  run_from_eq row22006Orientation.signs 32 2 0xa04343a2a382a342a0428241423140314321213032102186427661a484a243a2a1322130321086a774a62186a086a2766184806484a2a3b8b398a6b782b798b682b6b276 box22006_12_gram34_run0_eq (box22006_12_gram34_run32_eq)

def box22006_12_gram34 : Tree 12 := .close 34 0xa04343a2a382a342a0428241423140314321213032102186427661a484a243a2a1322130321086a774a62186a086a2766184806484a2a3b8b398a6b782b798b682b6b276
private theorem box22006_12_gram34_checked : box22006_12_gram34.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram34_run (by decide +kernel)

private def box22006_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram33_right.bind (run row22006Orientation.signs 32 0x86212130321081a6a1862186618484a281a26182a1428241423184212130321082b6218642766184a16484a243a26182842121303210a3b8b39886a798b674a62186a2764276618484a2a6b782b774b682b6b276))).map Grid.toRows)
private def box22006_12_gram35_run0 : Option (Grid 12) := box22006_12_gram35_run0Rows.map Grid.ofRows
private theorem box22006_12_gram35_run0_eq : (box22006_12_gram33_right.bind (run row22006Orientation.signs 32 0x86212130321081a6a1862186618484a281a26182a1428241423184212130321082b6218642766184a16484a243a26182842121303210a3b8b39886a798b674a62186a2764276618484a2a6b782b774b682b6b276)) = box22006_12_gram35_run0 := by decide +kernel

private def box22006_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram35_run0.bind (run row22006Orientation.signs 10 0x86212130321081a6a1862186618484a281a26182))).map Grid.toRows)
private def box22006_12_gram35_run32 : Option (Grid 12) := box22006_12_gram35_run32Rows.map Grid.ofRows
private theorem box22006_12_gram35_run32_eq : (box22006_12_gram35_run0.bind (run row22006Orientation.signs 10 0x86212130321081a6a1862186618484a281a26182)) = box22006_12_gram35_run32 := by decide +kernel

private theorem box22006_12_gram35_run : box22006_12_gram33_right.bind (run row22006Orientation.signs 42 0x86212130321081a6a1862186618484a281a26182a1428241423184212130321082b6218642766184a16484a243a26182842121303210a3b8b39886a798b674a62186a2764276618484a2a6b782b774b682b6b276) = box22006_12_gram35_run32 :=
  run_from_eq row22006Orientation.signs 32 10 0x86212130321081a6a1862186618484a281a26182a1428241423184212130321082b6218642766184a16484a243a26182842121303210a3b8b39886a798b674a62186a2764276618484a2a6b782b774b682b6b276 box22006_12_gram35_run0_eq (box22006_12_gram35_run32_eq)

def box22006_12_gram35 : Tree 12 := .close 42 0x86212130321081a6a1862186618484a281a26182a1428241423184212130321082b6218642766184a16484a243a26182842121303210a3b8b39886a798b674a62186a2764276618484a2a6b782b774b682b6b276
private theorem box22006_12_gram35_checked : box22006_12_gram35.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram35_run (by decide +kernel)

def box22006_12_gram33 : Tree 12 := .split 8 0x4276846086a784a774a6a276a8b7a6b7 6 11 (70681721514460) box22006_12_gram34 box22006_12_gram35
private theorem box22006_12_gram33_checked : box22006_12_gram33.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram33_run box22006_12_gram33_left_eq box22006_12_gram33_right_eq box22006_12_gram34_checked box22006_12_gram35_checked

def box22006_12_gram29 : Tree 12 := .split 6 0x7064a6b886b798a797b674b6 7 11 (-82548382691981) box22006_12_gram30 box22006_12_gram33
private theorem box22006_12_gram29_checked : box22006_12_gram29.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram29_run box22006_12_gram29_left_eq box22006_12_gram29_right_eq box22006_12_gram30_checked box22006_12_gram33_checked

private def box22006_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram28_right.bind (run row22006Orientation.signs 5 0x706498a784a797b674b6))).map Grid.toRows)
private def box22006_12_gram36_run0 : Option (Grid 12) := box22006_12_gram36_run0Rows.map Grid.ofRows
private theorem box22006_12_gram36_run0_eq : (box22006_12_gram28_right.bind (run row22006Orientation.signs 5 0x706498a784a797b674b6)) = box22006_12_gram36_run0 := by decide +kernel

private theorem box22006_12_gram36_run : box22006_12_gram28_right.bind (run row22006Orientation.signs 5 0x706498a784a797b674b6) = box22006_12_gram36_run0 :=
  box22006_12_gram36_run0_eq

private def box22006_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram36_run0 0 0 7 11 (-82548382691981) false).map Grid.toRows)
private def box22006_12_gram36_left : Option (Grid 12) := box22006_12_gram36_leftRows.map Grid.ofRows
private theorem box22006_12_gram36_left_eq : splitChild? row22006Orientation.signs box22006_12_gram36_run0 0 0 7 11 (-82548382691981) false = box22006_12_gram36_left := by decide +kernel

private def box22006_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram36_run0 0 0 7 11 (-82548382691981) true).map Grid.toRows)
private def box22006_12_gram36_right : Option (Grid 12) := box22006_12_gram36_rightRows.map Grid.ofRows
private theorem box22006_12_gram36_right_eq : splitChild? row22006Orientation.signs box22006_12_gram36_run0 0 0 7 11 (-82548382691981) true = box22006_12_gram36_right := by decide +kernel

private def box22006_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram36_left.bind (run row22006Orientation.signs 31 0x8253321063b973b842969460218590832130321082a621858064b083a64284a7b397a297b38782a6a064a9b7a8b798b7a6b786b765b797b674b692b6b276))).map Grid.toRows)
private def box22006_12_gram37_run0 : Option (Grid 12) := box22006_12_gram37_run0Rows.map Grid.ofRows
private theorem box22006_12_gram37_run0_eq : (box22006_12_gram36_left.bind (run row22006Orientation.signs 31 0x8253321063b973b842969460218590832130321082a621858064b083a64284a7b397a297b38782a6a064a9b7a8b798b7a6b786b765b797b674b692b6b276)) = box22006_12_gram37_run0 := by decide +kernel

private theorem box22006_12_gram37_run : box22006_12_gram36_left.bind (run row22006Orientation.signs 31 0x8253321063b973b842969460218590832130321082a621858064b083a64284a7b397a297b38782a6a064a9b7a8b798b7a6b786b765b797b674b692b6b276) = box22006_12_gram37_run0 :=
  box22006_12_gram37_run0_eq

private def box22006_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram37_run0 0 0 6 11 (87443065216760) false).map Grid.toRows)
private def box22006_12_gram37_left : Option (Grid 12) := box22006_12_gram37_leftRows.map Grid.ofRows
private theorem box22006_12_gram37_left_eq : splitChild? row22006Orientation.signs box22006_12_gram37_run0 0 0 6 11 (87443065216760) false = box22006_12_gram37_left := by decide +kernel

private def box22006_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram37_run0 0 0 6 11 (87443065216760) true).map Grid.toRows)
private def box22006_12_gram37_right : Option (Grid 12) := box22006_12_gram37_rightRows.map Grid.ofRows
private theorem box22006_12_gram37_right_eq : splitChild? row22006Orientation.signs box22006_12_gram37_run0 0 0 6 11 (87443065216760) true = box22006_12_gram37_right := by decide +kernel

private def box22006_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram37_left.bind (run row22006Orientation.signs 32 0xa241a290a240a130213032b94296b386a064908360b263a2a392a092b0428042a3b8a9b798b7a6b782b7b4a7b397a297a09797b692b670b6b096b27690838042))).map Grid.toRows)
private def box22006_12_gram38_run0 : Option (Grid 12) := box22006_12_gram38_run0Rows.map Grid.ofRows
private theorem box22006_12_gram38_run0_eq : (box22006_12_gram37_left.bind (run row22006Orientation.signs 32 0xa241a290a240a130213032b94296b386a064908360b263a2a392a092b0428042a3b8a9b798b7a6b782b7b4a7b397a297a09797b692b670b6b096b27690838042)) = box22006_12_gram38_run0 := by decide +kernel

private theorem box22006_12_gram38_run : box22006_12_gram37_left.bind (run row22006Orientation.signs 32 0xa241a290a240a130213032b94296b386a064908360b263a2a392a092b0428042a3b8a9b798b7a6b782b7b4a7b397a297a09797b692b670b6b096b27690838042) = box22006_12_gram38_run0 :=
  box22006_12_gram38_run0_eq

def box22006_12_gram38 : Tree 12 := .close 32 0xa241a290a240a130213032b94296b386a064908360b263a2a392a092b0428042a3b8a9b798b7a6b782b7b4a7b397a297a09797b692b670b6b096b27690838042
private theorem box22006_12_gram38_checked : box22006_12_gram38.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram38_run (by decide +kernel)

private def box22006_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram37_right.bind (run row22006Orientation.signs 7 0x312032b992b6b396b386b2766352))).map Grid.toRows)
private def box22006_12_gram39_run0 : Option (Grid 12) := box22006_12_gram39_run0Rows.map Grid.ofRows
private theorem box22006_12_gram39_run0_eq : (box22006_12_gram37_right.bind (run row22006Orientation.signs 7 0x312032b992b6b396b386b2766352)) = box22006_12_gram39_run0 := by decide +kernel

private theorem box22006_12_gram39_run : box22006_12_gram37_right.bind (run row22006Orientation.signs 7 0x312032b992b6b396b386b2766352) = box22006_12_gram39_run0 :=
  box22006_12_gram39_run0_eq

def box22006_12_gram39 : Tree 12 := .close 7 0x312032b992b6b396b386b2766352
private theorem box22006_12_gram39_checked : box22006_12_gram39.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram39_run (by decide +kernel)

def box22006_12_gram37 : Tree 12 := .split 31 0x8253321063b973b842969460218590832130321082a621858064b083a64284a7b397a297b38782a6a064a9b7a8b798b7a6b786b765b797b674b692b6b276 6 11 (87443065216760) box22006_12_gram38 box22006_12_gram39
private theorem box22006_12_gram37_checked : box22006_12_gram37.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box22006_12_gram37_run box22006_12_gram37_left_eq box22006_12_gram37_right_eq box22006_12_gram38_checked box22006_12_gram39_checked

private def box22006_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram36_right.bind (run row22006Orientation.signs 30 0x63a243a292a03210908394602130321080a6a08621859083a042804282a6a276a064a6b7b052a6b8a3b8b398a9b7a8b798b786b782b7a09797b6b276))).map Grid.toRows)
private def box22006_12_gram40_run0 : Option (Grid 12) := box22006_12_gram40_run0Rows.map Grid.ofRows
private theorem box22006_12_gram40_run0_eq : (box22006_12_gram36_right.bind (run row22006Orientation.signs 30 0x63a243a292a03210908394602130321080a6a08621859083a042804282a6a276a064a6b7b052a6b8a3b8b398a9b7a8b798b786b782b7a09797b6b276)) = box22006_12_gram40_run0 := by decide +kernel

private theorem box22006_12_gram40_run : box22006_12_gram36_right.bind (run row22006Orientation.signs 30 0x63a243a292a03210908394602130321080a6a08621859083a042804282a6a276a064a6b7b052a6b8a3b8b398a9b7a8b798b786b782b7a09797b6b276) = box22006_12_gram40_run0 :=
  box22006_12_gram40_run0_eq

private def box22006_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram40_run0 0 0 6 11 (87443065216760) false).map Grid.toRows)
private def box22006_12_gram40_left : Option (Grid 12) := box22006_12_gram40_leftRows.map Grid.ofRows
private theorem box22006_12_gram40_left_eq : splitChild? row22006Orientation.signs box22006_12_gram40_run0 0 0 6 11 (87443065216760) false = box22006_12_gram40_left := by decide +kernel

private def box22006_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram40_run0 0 0 6 11 (87443065216760) true).map Grid.toRows)
private def box22006_12_gram40_right : Option (Grid 12) := box22006_12_gram40_rightRows.map Grid.ofRows
private theorem box22006_12_gram40_right_eq : splitChild? row22006Orientation.signs box22006_12_gram40_run0 0 0 6 11 (87443065216760) true = box22006_12_gram40_right := by decide +kernel

private def box22006_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram40_left.bind (run row22006Orientation.signs 32 0x9632634192a032a0a340a24061306310431063b94396b386427660a46184a064908363a260a240a2a092a04292a032a09460846063b9a3b8b39884a798b674a64296b386a086a276908363a243a2a3b8b398a9b798b7a6b786b7a29798b697b692b6b276))).map Grid.toRows)
private def box22006_12_gram41_run0 : Option (Grid 12) := box22006_12_gram41_run0Rows.map Grid.ofRows
private theorem box22006_12_gram41_run0_eq : (box22006_12_gram40_left.bind (run row22006Orientation.signs 32 0x9632634192a032a0a340a24061306310431063b94396b386427660a46184a064908363a260a240a2a092a04292a032a09460846063b9a3b8b39884a798b674a64296b386a086a276908363a243a2a3b8b398a9b798b7a6b786b7a29798b697b692b6b276)) = box22006_12_gram41_run0 := by decide +kernel

private def box22006_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram41_run0.bind (run row22006Orientation.signs 18 0x9632634192a032a0a340a24061306310431063b94396b386427660a46184a064908363a2))).map Grid.toRows)
private def box22006_12_gram41_run32 : Option (Grid 12) := box22006_12_gram41_run32Rows.map Grid.ofRows
private theorem box22006_12_gram41_run32_eq : (box22006_12_gram41_run0.bind (run row22006Orientation.signs 18 0x9632634192a032a0a340a24061306310431063b94396b386427660a46184a064908363a2)) = box22006_12_gram41_run32 := by decide +kernel

private theorem box22006_12_gram41_run : box22006_12_gram40_left.bind (run row22006Orientation.signs 50 0x9632634192a032a0a340a24061306310431063b94396b386427660a46184a064908363a260a240a2a092a04292a032a09460846063b9a3b8b39884a798b674a64296b386a086a276908363a243a2a3b8b398a9b798b7a6b786b7a29798b697b692b6b276) = box22006_12_gram41_run32 :=
  run_from_eq row22006Orientation.signs 32 18 0x9632634192a032a0a340a24061306310431063b94396b386427660a46184a064908363a260a240a2a092a04292a032a09460846063b9a3b8b39884a798b674a64296b386a086a276908363a243a2a3b8b398a9b798b7a6b786b7a29798b697b692b6b276 box22006_12_gram41_run0_eq (box22006_12_gram41_run32_eq)

def box22006_12_gram41 : Tree 12 := .close 50 0x9632634192a032a0a340a24061306310431063b94396b386427660a46184a064908363a260a240a2a092a04292a032a09460846063b9a3b8b39884a798b674a64296b386a086a276908363a243a2a3b8b398a9b798b7a6b786b7a29798b697b692b6b276
private theorem box22006_12_gram41_checked : box22006_12_gram41.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram41_run (by decide +kernel)

private def box22006_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram40_right.bind (run row22006Orientation.signs 19 0x943232514231432132a0213032a9a3b8b398a9b798b7a297a09797b692b670b6b096b386b276))).map Grid.toRows)
private def box22006_12_gram42_run0 : Option (Grid 12) := box22006_12_gram42_run0Rows.map Grid.ofRows
private theorem box22006_12_gram42_run0_eq : (box22006_12_gram40_right.bind (run row22006Orientation.signs 19 0x943232514231432132a0213032a9a3b8b398a9b798b7a297a09797b692b670b6b096b386b276)) = box22006_12_gram42_run0 := by decide +kernel

private theorem box22006_12_gram42_run : box22006_12_gram40_right.bind (run row22006Orientation.signs 19 0x943232514231432132a0213032a9a3b8b398a9b798b7a297a09797b692b670b6b096b386b276) = box22006_12_gram42_run0 :=
  box22006_12_gram42_run0_eq

def box22006_12_gram42 : Tree 12 := .close 19 0x943232514231432132a0213032a9a3b8b398a9b798b7a297a09797b692b670b6b096b386b276
private theorem box22006_12_gram42_checked : box22006_12_gram42.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram42_run (by decide +kernel)

def box22006_12_gram40 : Tree 12 := .split 30 0x63a243a292a03210908394602130321080a6a08621859083a042804282a6a276a064a6b7b052a6b8a3b8b398a9b7a8b798b786b782b7a09797b6b276 6 11 (87443065216760) box22006_12_gram41 box22006_12_gram42
private theorem box22006_12_gram40_checked : box22006_12_gram40.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram40_run box22006_12_gram40_left_eq box22006_12_gram40_right_eq box22006_12_gram41_checked box22006_12_gram42_checked

def box22006_12_gram36 : Tree 12 := .split 5 0x706498a784a797b674b6 7 11 (-82548382691981) box22006_12_gram37 box22006_12_gram40
private theorem box22006_12_gram36_checked : box22006_12_gram36.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram36_run box22006_12_gram36_left_eq box22006_12_gram36_right_eq box22006_12_gram37_checked box22006_12_gram40_checked

def box22006_12_gram28 : Tree 12 := .split 1 0xa8b7 6 11 (79062393365610) box22006_12_gram29 box22006_12_gram36
private theorem box22006_12_gram28_checked : box22006_12_gram28.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram28_run box22006_12_gram28_left_eq box22006_12_gram28_right_eq box22006_12_gram29_checked box22006_12_gram36_checked

def box22006_12_gram22 : Tree 12 := .split 0 0x0 7 11 (-93302386778635) box22006_12_gram23 box22006_12_gram28
theorem box22006_12_gram22_checked : box22006_12_gram22.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram22_run box22006_12_gram22_left_eq box22006_12_gram22_right_eq box22006_12_gram23_checked box22006_12_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
