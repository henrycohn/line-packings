module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram277_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_12_gram361_run0 : Option (Grid 12) := box21995_12_gram361_run0Rows.map Grid.ofRows
private theorem box21995_12_gram361_run0_eq : (box21995_12_gram277_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_12_gram361_run0 := by decide +kernel

private theorem box21995_12_gram361_run : box21995_12_gram277_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_12_gram361_run0 :=
  box21995_12_gram361_run0_eq

private def box21995_12_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram361_run0 0 0 0 5 (187108982191953) false).map Grid.toRows)
private def box21995_12_gram361_left : Option (Grid 12) := box21995_12_gram361_leftRows.map Grid.ofRows
private theorem box21995_12_gram361_left_eq : splitChild? row21995Orientation.signs box21995_12_gram361_run0 0 0 0 5 (187108982191953) false = box21995_12_gram361_left := by decide +kernel

private def box21995_12_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram361_run0 0 0 0 5 (187108982191953) true).map Grid.toRows)
private def box21995_12_gram361_right : Option (Grid 12) := box21995_12_gram361_rightRows.map Grid.ofRows
private theorem box21995_12_gram361_right_eq : splitChild? row21995Orientation.signs box21995_12_gram361_run0 0 0 0 5 (187108982191953) true = box21995_12_gram361_right := by decide +kernel

private theorem box21995_12_gram362_run : box21995_12_gram361_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram361_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram361_left

private def box21995_12_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram361_left 0 0 1 11 (148339018278257) false).map Grid.toRows)
private def box21995_12_gram362_left : Option (Grid 12) := box21995_12_gram362_leftRows.map Grid.ofRows
private theorem box21995_12_gram362_left_eq : splitChild? row21995Orientation.signs box21995_12_gram361_left 0 0 1 11 (148339018278257) false = box21995_12_gram362_left := by decide +kernel

private def box21995_12_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram361_left 0 0 1 11 (148339018278257) true).map Grid.toRows)
private def box21995_12_gram362_right : Option (Grid 12) := box21995_12_gram362_rightRows.map Grid.ofRows
private theorem box21995_12_gram362_right_eq : splitChild? row21995Orientation.signs box21995_12_gram361_left 0 0 1 11 (148339018278257) true = box21995_12_gram362_right := by decide +kernel

private def box21995_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram362_left.bind (run row21995Orientation.signs 3 0x718590b1b051))).map Grid.toRows)
private def box21995_12_gram363_run0 : Option (Grid 12) := box21995_12_gram363_run0Rows.map Grid.ofRows
private theorem box21995_12_gram363_run0_eq : (box21995_12_gram362_left.bind (run row21995Orientation.signs 3 0x718590b1b051)) = box21995_12_gram363_run0 := by decide +kernel

private theorem box21995_12_gram363_run : box21995_12_gram362_left.bind (run row21995Orientation.signs 3 0x718590b1b051) = box21995_12_gram363_run0 :=
  box21995_12_gram363_run0_eq

private def box21995_12_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram363_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box21995_12_gram363_left : Option (Grid 12) := box21995_12_gram363_leftRows.map Grid.ofRows
private theorem box21995_12_gram363_left_eq : splitChild? row21995Orientation.signs box21995_12_gram363_run0 0 0 0 5 (176368198323610) false = box21995_12_gram363_left := by decide +kernel

private def box21995_12_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram363_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box21995_12_gram363_right : Option (Grid 12) := box21995_12_gram363_rightRows.map Grid.ofRows
private theorem box21995_12_gram363_right_eq : splitChild? row21995Orientation.signs box21995_12_gram363_run0 0 0 0 5 (176368198323610) true = box21995_12_gram363_right := by decide +kernel

private def box21995_12_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram363_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051))).map Grid.toRows)
private def box21995_12_gram364_run0 : Option (Grid 12) := box21995_12_gram364_run0Rows.map Grid.ofRows
private theorem box21995_12_gram364_run0_eq : (box21995_12_gram363_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051)) = box21995_12_gram364_run0 := by decide +kernel

private theorem box21995_12_gram364_run : box21995_12_gram363_left.bind (run row21995Orientation.signs 5 0x98b18130809390b1b051) = box21995_12_gram364_run0 :=
  box21995_12_gram364_run0_eq

def box21995_12_gram364 : Tree 12 := .close 5 0x98b18130809390b1b051
private theorem box21995_12_gram364_checked : box21995_12_gram364.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram363_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram364_run (by decide +kernel)

private def box21995_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram363_right.bind (run row21995Orientation.signs 32 0xb398a09798b3b25360b2b69071203210b39898b3b25360b2b6902130321097b8b39898b3b25360b2b7327132a091a1b9b398a09798b3b2537032978191b0b6902130b7207120321097b8b398738598b3b753b351b05121505310))).map Grid.toRows)
private def box21995_12_gram365_run0 : Option (Grid 12) := box21995_12_gram365_run0Rows.map Grid.ofRows
private theorem box21995_12_gram365_run0_eq : (box21995_12_gram363_right.bind (run row21995Orientation.signs 32 0xb398a09798b3b25360b2b69071203210b39898b3b25360b2b6902130321097b8b39898b3b25360b2b7327132a091a1b9b398a09798b3b2537032978191b0b6902130b7207120321097b8b398738598b3b753b351b05121505310)) = box21995_12_gram365_run0 := by decide +kernel

private def box21995_12_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram365_run0.bind (run row21995Orientation.signs 13 0xb398a09798b3b25360b2b69071203210b39898b3b25360b2b690))).map Grid.toRows)
private def box21995_12_gram365_run32 : Option (Grid 12) := box21995_12_gram365_run32Rows.map Grid.ofRows
private theorem box21995_12_gram365_run32_eq : (box21995_12_gram365_run0.bind (run row21995Orientation.signs 13 0xb398a09798b3b25360b2b69071203210b39898b3b25360b2b690)) = box21995_12_gram365_run32 := by decide +kernel

private theorem box21995_12_gram365_run : box21995_12_gram363_right.bind (run row21995Orientation.signs 45 0xb398a09798b3b25360b2b69071203210b39898b3b25360b2b6902130321097b8b39898b3b25360b2b7327132a091a1b9b398a09798b3b2537032978191b0b6902130b7207120321097b8b398738598b3b753b351b05121505310) = box21995_12_gram365_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xb398a09798b3b25360b2b69071203210b39898b3b25360b2b6902130321097b8b39898b3b25360b2b7327132a091a1b9b398a09798b3b2537032978191b0b6902130b7207120321097b8b398738598b3b753b351b05121505310 box21995_12_gram365_run0_eq (box21995_12_gram365_run32_eq)

private def box21995_12_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram365_run32 0 0 1 11 (142804888423993) false).map Grid.toRows)
private def box21995_12_gram365_left : Option (Grid 12) := box21995_12_gram365_leftRows.map Grid.ofRows
private theorem box21995_12_gram365_left_eq : splitChild? row21995Orientation.signs box21995_12_gram365_run32 0 0 1 11 (142804888423993) false = box21995_12_gram365_left := by decide +kernel

private def box21995_12_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram365_run32 0 0 1 11 (142804888423993) true).map Grid.toRows)
private def box21995_12_gram365_right : Option (Grid 12) := box21995_12_gram365_rightRows.map Grid.ofRows
private theorem box21995_12_gram365_right_eq : splitChild? row21995Orientation.signs box21995_12_gram365_run32 0 0 1 11 (142804888423993) true = box21995_12_gram365_right := by decide +kernel

private def box21995_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram365_left.bind (run row21995Orientation.signs 32 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690b460946074baa1b981b997b8b398a097a064b25360b298b1b7819781a6b091b0b690b4608130b31081b9b398a06498b38093b25360b290b1b351b051a6b0b690))).map Grid.toRows)
private def box21995_12_gram366_run0 : Option (Grid 12) := box21995_12_gram366_run0Rows.map Grid.ofRows
private theorem box21995_12_gram366_run0_eq : (box21995_12_gram365_left.bind (run row21995Orientation.signs 32 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690b460946074baa1b981b997b8b398a097a064b25360b298b1b7819781a6b091b0b690b4608130b31081b9b398a06498b38093b25360b290b1b351b051a6b0b690)) = box21995_12_gram366_run0 := by decide +kernel

private def box21995_12_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram366_run0.bind (run row21995Orientation.signs 32 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690))).map Grid.toRows)
private def box21995_12_gram366_run32 : Option (Grid 12) := box21995_12_gram366_run32Rows.map Grid.ofRows
private theorem box21995_12_gram366_run32_eq : (box21995_12_gram366_run0.bind (run row21995Orientation.signs 32 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690)) = box21995_12_gram366_run32 := by decide +kernel

private def box21995_12_gram366_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram366_run32.bind (run row21995Orientation.signs 16 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197))).map Grid.toRows)
private def box21995_12_gram366_run64 : Option (Grid 12) := box21995_12_gram366_run64Rows.map Grid.ofRows
private theorem box21995_12_gram366_run64_eq : (box21995_12_gram366_run32.bind (run row21995Orientation.signs 16 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197)) = box21995_12_gram366_run64 := by decide +kernel

private theorem box21995_12_gram366_run : box21995_12_gram365_left.bind (run row21995Orientation.signs 80 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690b460946074baa1b981b997b8b398a097a064b25360b298b1b7819781a6b091b0b690b4608130b31081b9b398a06498b38093b25360b290b1b351b051a6b0b690) = box21995_12_gram366_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690b460946074baa1b981b997b8b398a097a064b25360b298b1b7819781a6b091b0b690b4608130b31081b9b398a06498b38093b25360b290b1b351b051a6b0b690 box21995_12_gram366_run0_eq (run_from_eq row21995Orientation.signs 32 16 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690 box21995_12_gram366_run32_eq (box21995_12_gram366_run64_eq))

def box21995_12_gram366 : Tree 12 := .close 80 0xa174a164a67261727462a2b142b17691978197416190b460946074ba71baa197b7a471a461a4a194a16460b2b762764242b17691749140919781a6b094b0b4a0b6906190b460946074baa0977194a064b25360b24091b7819781a6b061b0b690b460946074baa1b981b997b8b398a097a064b25360b298b1b7819781a6b091b0b690b4608130b31081b9b398a06498b38093b25360b290b1b351b051a6b0b690
private theorem box21995_12_gram366_checked : box21995_12_gram366.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram365_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram366_run (by decide +kernel)

private def box21995_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram365_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b091b051))).map Grid.toRows)
private def box21995_12_gram367_run0 : Option (Grid 12) := box21995_12_gram367_run0Rows.map Grid.ofRows
private theorem box21995_12_gram367_run0_eq : (box21995_12_gram365_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b091b051)) = box21995_12_gram367_run0 := by decide +kernel

private theorem box21995_12_gram367_run : box21995_12_gram365_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b091b051) = box21995_12_gram367_run0 :=
  box21995_12_gram367_run0_eq

def box21995_12_gram367 : Tree 12 := .close 5 0x10b8809390b1b091b051
private theorem box21995_12_gram367_checked : box21995_12_gram367.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram365_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram367_run (by decide +kernel)

def box21995_12_gram365 : Tree 12 := .split 45 0xb398a09798b3b25360b2b69071203210b39898b3b25360b2b6902130321097b8b39898b3b25360b2b7327132a091a1b9b398a09798b3b2537032978191b0b6902130b7207120321097b8b398738598b3b753b351b05121505310 1 11 (142804888423993) box21995_12_gram366 box21995_12_gram367
private theorem box21995_12_gram365_checked : box21995_12_gram365.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram363_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram365_run box21995_12_gram365_left_eq box21995_12_gram365_right_eq box21995_12_gram366_checked box21995_12_gram367_checked

def box21995_12_gram363 : Tree 12 := .split 3 0x718590b1b051 0 5 (176368198323610) box21995_12_gram364 box21995_12_gram365
private theorem box21995_12_gram363_checked : box21995_12_gram363.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram362_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram363_run box21995_12_gram363_left_eq box21995_12_gram363_right_eq box21995_12_gram364_checked box21995_12_gram365_checked

private def box21995_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram362_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_12_gram368_run0 : Option (Grid 12) := box21995_12_gram368_run0Rows.map Grid.ofRows
private theorem box21995_12_gram368_run0_eq : (box21995_12_gram362_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_12_gram368_run0 := by decide +kernel

private theorem box21995_12_gram368_run : box21995_12_gram362_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_12_gram368_run0 :=
  box21995_12_gram368_run0_eq

def box21995_12_gram368 : Tree 12 := .close 1 0x98b1
private theorem box21995_12_gram368_checked : box21995_12_gram368.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram362_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram368_run (by decide +kernel)

def box21995_12_gram362 : Tree 12 := .split 0 0x0 1 11 (148339018278257) box21995_12_gram363 box21995_12_gram368
private theorem box21995_12_gram362_checked : box21995_12_gram362.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram361_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram362_run box21995_12_gram362_left_eq box21995_12_gram362_right_eq box21995_12_gram363_checked box21995_12_gram368_checked

private def box21995_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram361_right.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_12_gram369_run0 : Option (Grid 12) := box21995_12_gram369_run0Rows.map Grid.ofRows
private theorem box21995_12_gram369_run0_eq : (box21995_12_gram361_right.bind (run row21995Orientation.signs 1 0x7385)) = box21995_12_gram369_run0 := by decide +kernel

private theorem box21995_12_gram369_run : box21995_12_gram361_right.bind (run row21995Orientation.signs 1 0x7385) = box21995_12_gram369_run0 :=
  box21995_12_gram369_run0_eq

private def box21995_12_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram369_run0 0 0 1 11 (148339018278257) false).map Grid.toRows)
private def box21995_12_gram369_left : Option (Grid 12) := box21995_12_gram369_leftRows.map Grid.ofRows
private theorem box21995_12_gram369_left_eq : splitChild? row21995Orientation.signs box21995_12_gram369_run0 0 0 1 11 (148339018278257) false = box21995_12_gram369_left := by decide +kernel

private def box21995_12_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram369_run0 0 0 1 11 (148339018278257) true).map Grid.toRows)
private def box21995_12_gram369_right : Option (Grid 12) := box21995_12_gram369_rightRows.map Grid.ofRows
private theorem box21995_12_gram369_right_eq : splitChild? row21995Orientation.signs box21995_12_gram369_run0 0 0 1 11 (148339018278257) true = box21995_12_gram369_right := by decide +kernel

private theorem box21995_12_gram370_run : box21995_12_gram369_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram369_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram369_left

private def box21995_12_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram369_left 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box21995_12_gram370_left : Option (Grid 12) := box21995_12_gram370_leftRows.map Grid.ofRows
private theorem box21995_12_gram370_left_eq : splitChild? row21995Orientation.signs box21995_12_gram369_left 0 0 0 5 (197849766060296) false = box21995_12_gram370_left := by decide +kernel

private def box21995_12_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram369_left 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box21995_12_gram370_right : Option (Grid 12) := box21995_12_gram370_rightRows.map Grid.ofRows
private theorem box21995_12_gram370_right_eq : splitChild? row21995Orientation.signs box21995_12_gram369_left 0 0 0 5 (197849766060296) true = box21995_12_gram370_right := by decide +kernel

private def box21995_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram370_left.bind (run row21995Orientation.signs 22 0xa097a1b997b898b37032b78191b0b72071203210b3987385908380537053703290b1b351b051325021505310))).map Grid.toRows)
private def box21995_12_gram371_run0 : Option (Grid 12) := box21995_12_gram371_run0Rows.map Grid.ofRows
private theorem box21995_12_gram371_run0_eq : (box21995_12_gram370_left.bind (run row21995Orientation.signs 22 0xa097a1b997b898b37032b78191b0b72071203210b3987385908380537053703290b1b351b051325021505310)) = box21995_12_gram371_run0 := by decide +kernel

private theorem box21995_12_gram371_run : box21995_12_gram370_left.bind (run row21995Orientation.signs 22 0xa097a1b997b898b37032b78191b0b72071203210b3987385908380537053703290b1b351b051325021505310) = box21995_12_gram371_run0 :=
  box21995_12_gram371_run0_eq

private def box21995_12_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram371_run0 0 0 1 11 (142804888423993) false).map Grid.toRows)
private def box21995_12_gram371_left : Option (Grid 12) := box21995_12_gram371_leftRows.map Grid.ofRows
private theorem box21995_12_gram371_left_eq : splitChild? row21995Orientation.signs box21995_12_gram371_run0 0 0 1 11 (142804888423993) false = box21995_12_gram371_left := by decide +kernel

private def box21995_12_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram371_run0 0 0 1 11 (142804888423993) true).map Grid.toRows)
private def box21995_12_gram371_right : Option (Grid 12) := box21995_12_gram371_rightRows.map Grid.ofRows
private theorem box21995_12_gram371_right_eq : splitChild? row21995Orientation.signs box21995_12_gram371_run0 0 0 1 11 (142804888423993) true = box21995_12_gram371_right := by decide +kernel

private def box21995_12_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram371_left.bind (run row21995Orientation.signs 19 0x97b860b2b69060b2b69098b3b25360b2a09191b0b690b720b310b398b25390b1b781b351b051))).map Grid.toRows)
private def box21995_12_gram372_run0 : Option (Grid 12) := box21995_12_gram372_run0Rows.map Grid.ofRows
private theorem box21995_12_gram372_run0_eq : (box21995_12_gram371_left.bind (run row21995Orientation.signs 19 0x97b860b2b69060b2b69098b3b25360b2a09191b0b690b720b310b398b25390b1b781b351b051)) = box21995_12_gram372_run0 := by decide +kernel

private theorem box21995_12_gram372_run : box21995_12_gram371_left.bind (run row21995Orientation.signs 19 0x97b860b2b69060b2b69098b3b25360b2a09191b0b690b720b310b398b25390b1b781b351b051) = box21995_12_gram372_run0 :=
  box21995_12_gram372_run0_eq

private def box21995_12_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram372_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram372_left : Option (Grid 12) := box21995_12_gram372_leftRows.map Grid.ofRows
private theorem box21995_12_gram372_left_eq : splitChild? row21995Orientation.signs box21995_12_gram372_run0 0 0 0 5 (192479374126124) false = box21995_12_gram372_left := by decide +kernel

private def box21995_12_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram372_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram372_right : Option (Grid 12) := box21995_12_gram372_rightRows.map Grid.ofRows
private theorem box21995_12_gram372_right_eq : splitChild? row21995Orientation.signs box21995_12_gram372_run0 0 0 0 5 (192479374126124) true = box21995_12_gram372_right := by decide +kernel

private def box21995_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram372_left.bind (run row21995Orientation.signs 32 0xb175b7a471a4a1947491b4a0a190b460946074baa1b997b8a097a094a06460b2b73240919781a6b091b0b690b4909460b72071203210b398a097738598b39083b253805360b2713290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram373_run0 : Option (Grid 12) := box21995_12_gram373_run0Rows.map Grid.ofRows
private theorem box21995_12_gram373_run0_eq : (box21995_12_gram372_left.bind (run row21995Orientation.signs 32 0xb175b7a471a4a1947491b4a0a190b460946074baa1b997b8a097a094a06460b2b73240919781a6b091b0b690b4909460b72071203210b398a097738598b39083b253805360b2713290b1b351b251b051325021505310)) = box21995_12_gram373_run0 := by decide +kernel

private def box21995_12_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram373_run0.bind (run row21995Orientation.signs 11 0xb175b7a471a4a1947491b4a0a190b460946074baa1b9))).map Grid.toRows)
private def box21995_12_gram373_run32 : Option (Grid 12) := box21995_12_gram373_run32Rows.map Grid.ofRows
private theorem box21995_12_gram373_run32_eq : (box21995_12_gram373_run0.bind (run row21995Orientation.signs 11 0xb175b7a471a4a1947491b4a0a190b460946074baa1b9)) = box21995_12_gram373_run32 := by decide +kernel

private theorem box21995_12_gram373_run : box21995_12_gram372_left.bind (run row21995Orientation.signs 43 0xb175b7a471a4a1947491b4a0a190b460946074baa1b997b8a097a094a06460b2b73240919781a6b091b0b690b4909460b72071203210b398a097738598b39083b253805360b2713290b1b351b251b051325021505310) = box21995_12_gram373_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb175b7a471a4a1947491b4a0a190b460946074baa1b997b8a097a094a06460b2b73240919781a6b091b0b690b4909460b72071203210b398a097738598b39083b253805360b2713290b1b351b251b051325021505310 box21995_12_gram373_run0_eq (box21995_12_gram373_run32_eq)

def box21995_12_gram373 : Tree 12 := .close 43 0xb175b7a471a4a1947491b4a0a190b460946074baa1b997b8a097a094a06460b2b73240919781a6b091b0b690b4909460b72071203210b398a097738598b39083b253805360b2713290b1b351b251b051325021505310
private theorem box21995_12_gram373_checked : box21995_12_gram373.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram372_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram373_run (by decide +kernel)

private def box21995_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram372_right.bind (run row21995Orientation.signs 32 0xa18771b5b7a471a4a194a85481b3a5b154b1849174919781b34194b043b0b4a0b460946074ba71baa1b981b9b398a0978475a16498b360b274914091978191b0b690a690b49061909460b720712081b9b398a09798b39083b253805360b271327032a0b1b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_12_gram374_run0 : Option (Grid 12) := box21995_12_gram374_run0Rows.map Grid.ofRows
private theorem box21995_12_gram374_run0_eq : (box21995_12_gram372_right.bind (run row21995Orientation.signs 32 0xa18771b5b7a471a4a194a85481b3a5b154b1849174919781b34194b043b0b4a0b460946074ba71baa1b981b9b398a0978475a16498b360b274914091978191b0b690a690b49061909460b720712081b9b398a09798b39083b253805360b271327032a0b1b351b251b051b690325021505310)) = box21995_12_gram374_run0 := by decide +kernel

private def box21995_12_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram374_run0.bind (run row21995Orientation.signs 25 0xa18771b5b7a471a4a194a85481b3a5b154b1849174919781b34194b043b0b4a0b460946074ba71baa1b981b9b398a0978475))).map Grid.toRows)
private def box21995_12_gram374_run32 : Option (Grid 12) := box21995_12_gram374_run32Rows.map Grid.ofRows
private theorem box21995_12_gram374_run32_eq : (box21995_12_gram374_run0.bind (run row21995Orientation.signs 25 0xa18771b5b7a471a4a194a85481b3a5b154b1849174919781b34194b043b0b4a0b460946074ba71baa1b981b9b398a0978475)) = box21995_12_gram374_run32 := by decide +kernel

private theorem box21995_12_gram374_run : box21995_12_gram372_right.bind (run row21995Orientation.signs 57 0xa18771b5b7a471a4a194a85481b3a5b154b1849174919781b34194b043b0b4a0b460946074ba71baa1b981b9b398a0978475a16498b360b274914091978191b0b690a690b49061909460b720712081b9b398a09798b39083b253805360b271327032a0b1b351b251b051b690325021505310) = box21995_12_gram374_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa18771b5b7a471a4a194a85481b3a5b154b1849174919781b34194b043b0b4a0b460946074ba71baa1b981b9b398a0978475a16498b360b274914091978191b0b690a690b49061909460b720712081b9b398a09798b39083b253805360b271327032a0b1b351b251b051b690325021505310 box21995_12_gram374_run0_eq (box21995_12_gram374_run32_eq)

def box21995_12_gram374 : Tree 12 := .close 57 0xa18771b5b7a471a4a194a85481b3a5b154b1849174919781b34194b043b0b4a0b460946074ba71baa1b981b9b398a0978475a16498b360b274914091978191b0b690a690b49061909460b720712081b9b398a09798b39083b253805360b271327032a0b1b351b251b051b690325021505310
private theorem box21995_12_gram374_checked : box21995_12_gram374.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram372_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram374_run (by decide +kernel)

def box21995_12_gram372 : Tree 12 := .split 19 0x97b860b2b69060b2b69098b3b25360b2a09191b0b690b720b310b398b25390b1b781b351b051 0 5 (192479374126124) box21995_12_gram373 box21995_12_gram374
private theorem box21995_12_gram372_checked : box21995_12_gram372.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram371_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram372_run box21995_12_gram372_left_eq box21995_12_gram372_right_eq box21995_12_gram373_checked box21995_12_gram374_checked

private def box21995_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram371_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_12_gram375_run0 : Option (Grid 12) := box21995_12_gram375_run0Rows.map Grid.ofRows
private theorem box21995_12_gram375_run0_eq : (box21995_12_gram371_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_12_gram375_run0 := by decide +kernel

private theorem box21995_12_gram375_run : box21995_12_gram371_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_12_gram375_run0 :=
  box21995_12_gram375_run0_eq

def box21995_12_gram375 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_12_gram375_checked : box21995_12_gram375.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram371_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram375_run (by decide +kernel)

def box21995_12_gram371 : Tree 12 := .split 22 0xa097a1b997b898b37032b78191b0b72071203210b3987385908380537053703290b1b351b051325021505310 1 11 (142804888423993) box21995_12_gram372 box21995_12_gram375
private theorem box21995_12_gram371_checked : box21995_12_gram371.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram370_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram371_run box21995_12_gram371_left_eq box21995_12_gram371_right_eq box21995_12_gram372_checked box21995_12_gram375_checked

private def box21995_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram370_right.bind (run row21995Orientation.signs 32 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a091409191b0b69094603210a1b9b39898b39083b2532153a0b260b23210b39898b380b3b253215391b0b6903210b398738598b3908321538053b351b051325021505310))).map Grid.toRows)
private def box21995_12_gram376_run0 : Option (Grid 12) := box21995_12_gram376_run0Rows.map Grid.ofRows
private theorem box21995_12_gram376_run0_eq : (box21995_12_gram370_right.bind (run row21995Orientation.signs 32 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a091409191b0b69094603210a1b9b39898b39083b2532153a0b260b23210b39898b380b3b253215391b0b6903210b398738598b3908321538053b351b051325021505310)) = box21995_12_gram376_run0 := by decide +kernel

private def box21995_12_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram376_run0.bind (run row21995Orientation.signs 32 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a0914091))).map Grid.toRows)
private def box21995_12_gram376_run32 : Option (Grid 12) := box21995_12_gram376_run32Rows.map Grid.ofRows
private theorem box21995_12_gram376_run32_eq : (box21995_12_gram376_run0.bind (run row21995Orientation.signs 32 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a0914091)) = box21995_12_gram376_run32 := by decide +kernel

private def box21995_12_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram376_run32.bind (run row21995Orientation.signs 14 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a0))).map Grid.toRows)
private def box21995_12_gram376_run64 : Option (Grid 12) := box21995_12_gram376_run64Rows.map Grid.ofRows
private theorem box21995_12_gram376_run64_eq : (box21995_12_gram376_run32.bind (run row21995Orientation.signs 14 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a0)) = box21995_12_gram376_run64 := by decide +kernel

private theorem box21995_12_gram376_run : box21995_12_gram370_right.bind (run row21995Orientation.signs 78 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a091409191b0b69094603210a1b9b39898b39083b2532153a0b260b23210b39898b380b3b253215391b0b6903210b398738598b3908321538053b351b051325021505310) = box21995_12_gram376_run64 :=
  run_from_eq row21995Orientation.signs 32 46 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a091409191b0b69094603210a1b9b39898b39083b2532153a0b260b23210b39898b380b3b253215391b0b6903210b398738598b3908321538053b351b051325021505310 box21995_12_gram376_run0_eq (run_from_eq row21995Orientation.signs 32 14 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a0914091 box21995_12_gram376_run32_eq (box21995_12_gram376_run64_eq))

private def box21995_12_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram376_run64 0 0 1 11 (142804888423993) false).map Grid.toRows)
private def box21995_12_gram376_left : Option (Grid 12) := box21995_12_gram376_leftRows.map Grid.ofRows
private theorem box21995_12_gram376_left_eq : splitChild? row21995Orientation.signs box21995_12_gram376_run64 0 0 1 11 (142804888423993) false = box21995_12_gram376_left := by decide +kernel

private def box21995_12_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram376_run64 0 0 1 11 (142804888423993) true).map Grid.toRows)
private def box21995_12_gram376_right : Option (Grid 12) := box21995_12_gram376_rightRows.map Grid.ofRows
private theorem box21995_12_gram376_right_eq : splitChild? row21995Orientation.signs box21995_12_gram376_run64 0 0 1 11 (142804888423993) true = box21995_12_gram376_right := by decide +kernel

private def box21995_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram376_left.bind (run row21995Orientation.signs 32 0xa187a875a194a5b19460a8b971a997b8a194a85498b3a5b360b2a5b154b184914091a9b091b0b4a0b690a190b4609460b72084baa3b970a9b398a094a85498b360b2a5b154b1a0b184914091b351b051b4a0b690b4609460))).map Grid.toRows)
private def box21995_12_gram377_run0 : Option (Grid 12) := box21995_12_gram377_run0Rows.map Grid.ofRows
private theorem box21995_12_gram377_run0_eq : (box21995_12_gram376_left.bind (run row21995Orientation.signs 32 0xa187a875a194a5b19460a8b971a997b8a194a85498b3a5b360b2a5b154b184914091a9b091b0b4a0b690a190b4609460b72084baa3b970a9b398a094a85498b360b2a5b154b1a0b184914091b351b051b4a0b690b4609460)) = box21995_12_gram377_run0 := by decide +kernel

private def box21995_12_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram377_run0.bind (run row21995Orientation.signs 12 0xa187a875a194a5b19460a8b971a997b8a194a85498b3a5b3))).map Grid.toRows)
private def box21995_12_gram377_run32 : Option (Grid 12) := box21995_12_gram377_run32Rows.map Grid.ofRows
private theorem box21995_12_gram377_run32_eq : (box21995_12_gram377_run0.bind (run row21995Orientation.signs 12 0xa187a875a194a5b19460a8b971a997b8a194a85498b3a5b3)) = box21995_12_gram377_run32 := by decide +kernel

private theorem box21995_12_gram377_run : box21995_12_gram376_left.bind (run row21995Orientation.signs 44 0xa187a875a194a5b19460a8b971a997b8a194a85498b3a5b360b2a5b154b184914091a9b091b0b4a0b690a190b4609460b72084baa3b970a9b398a094a85498b360b2a5b154b1a0b184914091b351b051b4a0b690b4609460) = box21995_12_gram377_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa187a875a194a5b19460a8b971a997b8a194a85498b3a5b360b2a5b154b184914091a9b091b0b4a0b690a190b4609460b72084baa3b970a9b398a094a85498b360b2a5b154b1a0b184914091b351b051b4a0b690b4609460 box21995_12_gram377_run0_eq (box21995_12_gram377_run32_eq)

def box21995_12_gram377 : Tree 12 := .close 44 0xa187a875a194a5b19460a8b971a997b8a194a85498b3a5b360b2a5b154b184914091a9b091b0b4a0b690a190b4609460b72084baa3b970a9b398a094a85498b360b2a5b154b1a0b184914091b351b051b4a0b690b4609460
private theorem box21995_12_gram377_checked : box21995_12_gram377.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram376_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram377_run (by decide +kernel)

private def box21995_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram376_right.bind (run row21995Orientation.signs 3 0x93b898b3b351))).map Grid.toRows)
private def box21995_12_gram378_run0 : Option (Grid 12) := box21995_12_gram378_run0Rows.map Grid.ofRows
private theorem box21995_12_gram378_run0_eq : (box21995_12_gram376_right.bind (run row21995Orientation.signs 3 0x93b898b3b351)) = box21995_12_gram378_run0 := by decide +kernel

private theorem box21995_12_gram378_run : box21995_12_gram376_right.bind (run row21995Orientation.signs 3 0x93b898b3b351) = box21995_12_gram378_run0 :=
  box21995_12_gram378_run0_eq

def box21995_12_gram378 : Tree 12 := .close 3 0x93b898b3b351
private theorem box21995_12_gram378_checked : box21995_12_gram378.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram376_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram378_run (by decide +kernel)

def box21995_12_gram376 : Tree 12 := .split 78 0x84ba845354b1a89140914351b4a09460a097849354b140914351b4a09460712060b254b14091b4a0b690946097b8a09760b24091b690b4609460b72097b898b3b753b25360b24091b6909460b720b39898b3b25360b27032a091409191b0b69094603210a1b9b39898b39083b2532153a0b260b23210b39898b380b3b253215391b0b6903210b398738598b3908321538053b351b051325021505310 1 11 (142804888423993) box21995_12_gram377 box21995_12_gram378
private theorem box21995_12_gram376_checked : box21995_12_gram376.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram370_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram376_run box21995_12_gram376_left_eq box21995_12_gram376_right_eq box21995_12_gram377_checked box21995_12_gram378_checked

def box21995_12_gram370 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box21995_12_gram371 box21995_12_gram376
private theorem box21995_12_gram370_checked : box21995_12_gram370.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram369_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram370_run box21995_12_gram370_left_eq box21995_12_gram370_right_eq box21995_12_gram371_checked box21995_12_gram376_checked

private def box21995_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram369_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_12_gram379_run0 : Option (Grid 12) := box21995_12_gram379_run0Rows.map Grid.ofRows
private theorem box21995_12_gram379_run0_eq : (box21995_12_gram369_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_12_gram379_run0 := by decide +kernel

private theorem box21995_12_gram379_run : box21995_12_gram369_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_12_gram379_run0 :=
  box21995_12_gram379_run0_eq

def box21995_12_gram379 : Tree 12 := .close 1 0x98b1
private theorem box21995_12_gram379_checked : box21995_12_gram379.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram369_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram379_run (by decide +kernel)

def box21995_12_gram369 : Tree 12 := .split 1 0x7385 1 11 (148339018278257) box21995_12_gram370 box21995_12_gram379
private theorem box21995_12_gram369_checked : box21995_12_gram369.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram361_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram369_run box21995_12_gram369_left_eq box21995_12_gram369_right_eq box21995_12_gram370_checked box21995_12_gram379_checked

def box21995_12_gram361 : Tree 12 := .split 1 0x98b1 0 5 (187108982191953) box21995_12_gram362 box21995_12_gram369
theorem box21995_12_gram361_checked : box21995_12_gram361.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram277_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram361_run box21995_12_gram361_left_eq box21995_12_gram361_right_eq box21995_12_gram362_checked box21995_12_gram369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
