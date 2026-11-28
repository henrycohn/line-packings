module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram146_run : box17503_9_gram114_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram114_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram114_right

private def box17503_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram114_right 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram146_left : Option (Grid 11) := box17503_9_gram146_leftRows.map Grid.ofRows
private theorem box17503_9_gram146_left_eq : splitChild? row17503Orientation.signs box17503_9_gram114_right 0 0 8 10 (-173368048372835) false = box17503_9_gram146_left := by decide +kernel

private def box17503_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram114_right 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram146_right : Option (Grid 11) := box17503_9_gram146_rightRows.map Grid.ofRows
private theorem box17503_9_gram146_right_eq : splitChild? row17503Orientation.signs box17503_9_gram114_right 0 0 8 10 (-173368048372835) true = box17503_9_gram146_right := by decide +kernel

private def box17503_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram146_left.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_9_gram147_run0 : Option (Grid 11) := box17503_9_gram147_run0Rows.map Grid.ofRows
private theorem box17503_9_gram147_run0_eq : (box17503_9_gram146_left.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_9_gram147_run0 := by decide +kernel

private theorem box17503_9_gram147_run : box17503_9_gram146_left.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_9_gram147_run0 :=
  box17503_9_gram147_run0_eq

private def box17503_9_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram147_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram147_left : Option (Grid 11) := box17503_9_gram147_leftRows.map Grid.ofRows
private theorem box17503_9_gram147_left_eq : splitChild? row17503Orientation.signs box17503_9_gram147_run0 0 0 1 8 (125347651575098) false = box17503_9_gram147_left := by decide +kernel

private def box17503_9_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram147_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram147_right : Option (Grid 11) := box17503_9_gram147_rightRows.map Grid.ofRows
private theorem box17503_9_gram147_right_eq : splitChild? row17503Orientation.signs box17503_9_gram147_run0 0 0 1 8 (125347651575098) true = box17503_9_gram147_right := by decide +kernel

private def box17503_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram147_left.bind (run row17503Orientation.signs 8 0x90a17481a041904184a1a981a08140818031))).map Grid.toRows)
private def box17503_9_gram148_run0 : Option (Grid 11) := box17503_9_gram148_run0Rows.map Grid.ofRows
private theorem box17503_9_gram148_run0_eq : (box17503_9_gram147_left.bind (run row17503Orientation.signs 8 0x90a17481a041904184a1a981a08140818031)) = box17503_9_gram148_run0 := by decide +kernel

private def box17503_9_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram148_run0.bind (run row17503Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box17503_9_gram148_run8 : Option (Grid 11) := box17503_9_gram148_run8Rows.map Grid.ofRows
private theorem box17503_9_gram148_run8_eq : (box17503_9_gram148_run0.bind (run row17503Orientation.signs 1 0x90a1)) = box17503_9_gram148_run8 := by decide +kernel

private theorem box17503_9_gram148_run : box17503_9_gram147_left.bind (run row17503Orientation.signs 9 0x90a17481a041904184a1a981a08140818031) = box17503_9_gram148_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90a17481a041904184a1a981a08140818031 box17503_9_gram148_run0_eq (box17503_9_gram148_run8_eq)

private def box17503_9_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram148_run8 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram148_left : Option (Grid 11) := box17503_9_gram148_leftRows.map Grid.ofRows
private theorem box17503_9_gram148_left_eq : splitChild? row17503Orientation.signs box17503_9_gram148_run8 0 0 1 10 (85348871611685) false = box17503_9_gram148_left := by decide +kernel

private def box17503_9_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram148_run8 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram148_right : Option (Grid 11) := box17503_9_gram148_rightRows.map Grid.ofRows
private theorem box17503_9_gram148_right_eq : splitChild? row17503Orientation.signs box17503_9_gram148_run8 0 0 1 10 (85348871611685) true = box17503_9_gram148_right := by decide +kernel

private def box17503_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram148_left.bind (run row17503Orientation.signs 8 0x518353a8a38575a897a187a190a1a041))).map Grid.toRows)
private def box17503_9_gram149_run0 : Option (Grid 11) := box17503_9_gram149_run0Rows.map Grid.ofRows
private theorem box17503_9_gram149_run0_eq : (box17503_9_gram148_left.bind (run row17503Orientation.signs 8 0x518353a8a38575a897a187a190a1a041)) = box17503_9_gram149_run0 := by decide +kernel

private theorem box17503_9_gram149_run : box17503_9_gram148_left.bind (run row17503Orientation.signs 8 0x518353a8a38575a897a187a190a1a041) = box17503_9_gram149_run0 :=
  box17503_9_gram149_run0_eq

private def box17503_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram149_run0 0 0 8 10 (-185942216481570) false).map Grid.toRows)
private def box17503_9_gram149_left : Option (Grid 11) := box17503_9_gram149_leftRows.map Grid.ofRows
private theorem box17503_9_gram149_left_eq : splitChild? row17503Orientation.signs box17503_9_gram149_run0 0 0 8 10 (-185942216481570) false = box17503_9_gram149_left := by decide +kernel

private def box17503_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram149_run0 0 0 8 10 (-185942216481570) true).map Grid.toRows)
private def box17503_9_gram149_right : Option (Grid 11) := box17503_9_gram149_rightRows.map Grid.ofRows
private theorem box17503_9_gram149_right_eq : splitChild? row17503Orientation.signs box17503_9_gram149_run0 0 0 8 10 (-185942216481570) true = box17503_9_gram149_right := by decide +kernel

private def box17503_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram149_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a142a0218064a921a0a98090a1a08184a0a980))).map Grid.toRows)
private def box17503_9_gram150_run0 : Option (Grid 11) := box17503_9_gram150_run0Rows.map Grid.ofRows
private theorem box17503_9_gram150_run0_eq : (box17503_9_gram149_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a142a0218064a921a0a98090a1a08184a0a980)) = box17503_9_gram150_run0 := by decide +kernel

private def box17503_9_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram150_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a142a0))).map Grid.toRows)
private def box17503_9_gram150_run8 : Option (Grid 11) := box17503_9_gram150_run8Rows.map Grid.ofRows
private theorem box17503_9_gram150_run8_eq : (box17503_9_gram150_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a142a0)) = box17503_9_gram150_run8 := by decide +kernel

private theorem box17503_9_gram150_run : box17503_9_gram149_left.bind (run row17503Orientation.signs 16 0xa852a271218082407296429692a142a0218064a921a0a98090a1a08184a0a980) = box17503_9_gram150_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa852a271218082407296429692a142a0218064a921a0a98090a1a08184a0a980 box17503_9_gram150_run0_eq (box17503_9_gram150_run8_eq)

def box17503_9_gram150 : Tree 11 := .close 16 0xa852a271218082407296429692a142a0218064a921a0a98090a1a08184a0a980
private theorem box17503_9_gram150_checked : box17503_9_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram149_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram150_run (by decide +kernel)

private def box17503_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram149_right.bind (run row17503Orientation.signs 5 0xa98051a8518787a1a081))).map Grid.toRows)
private def box17503_9_gram151_run0 : Option (Grid 11) := box17503_9_gram151_run0Rows.map Grid.ofRows
private theorem box17503_9_gram151_run0_eq : (box17503_9_gram149_right.bind (run row17503Orientation.signs 5 0xa98051a8518787a1a081)) = box17503_9_gram151_run0 := by decide +kernel

private theorem box17503_9_gram151_run : box17503_9_gram149_right.bind (run row17503Orientation.signs 5 0xa98051a8518787a1a081) = box17503_9_gram151_run0 :=
  box17503_9_gram151_run0_eq

private def box17503_9_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram151_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram151_left : Option (Grid 11) := box17503_9_gram151_leftRows.map Grid.ofRows
private theorem box17503_9_gram151_left_eq : splitChild? row17503Orientation.signs box17503_9_gram151_run0 0 0 1 8 (113152862739230) false = box17503_9_gram151_left := by decide +kernel

private def box17503_9_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram151_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram151_right : Option (Grid 11) := box17503_9_gram151_rightRows.map Grid.ofRows
private theorem box17503_9_gram151_right_eq : splitChild? row17503Orientation.signs box17503_9_gram151_run0 0 0 1 8 (113152862739230) true = box17503_9_gram151_right := by decide +kernel

private def box17503_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram151_left.bind (run row17503Orientation.signs 8 0x821021877296927682a5718387a192a17281a25180312180))).map Grid.toRows)
private def box17503_9_gram152_run0 : Option (Grid 11) := box17503_9_gram152_run0Rows.map Grid.ofRows
private theorem box17503_9_gram152_run0_eq : (box17503_9_gram151_left.bind (run row17503Orientation.signs 8 0x821021877296927682a5718387a192a17281a25180312180)) = box17503_9_gram152_run0 := by decide +kernel

private def box17503_9_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram152_run0.bind (run row17503Orientation.signs 4 0x8210218772969276))).map Grid.toRows)
private def box17503_9_gram152_run8 : Option (Grid 11) := box17503_9_gram152_run8Rows.map Grid.ofRows
private theorem box17503_9_gram152_run8_eq : (box17503_9_gram152_run0.bind (run row17503Orientation.signs 4 0x8210218772969276)) = box17503_9_gram152_run8 := by decide +kernel

private theorem box17503_9_gram152_run : box17503_9_gram151_left.bind (run row17503Orientation.signs 12 0x821021877296927682a5718387a192a17281a25180312180) = box17503_9_gram152_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x821021877296927682a5718387a192a17281a25180312180 box17503_9_gram152_run0_eq (box17503_9_gram152_run8_eq)

def box17503_9_gram152 : Tree 11 := .close 12 0x821021877296927682a5718387a192a17281a25180312180
private theorem box17503_9_gram152_checked : box17503_9_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram151_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram152_run (by decide +kernel)

private def box17503_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram151_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2512180215051a850a8a081))).map Grid.toRows)
private def box17503_9_gram153_run0 : Option (Grid 11) := box17503_9_gram153_run0Rows.map Grid.ofRows
private theorem box17503_9_gram153_run0_eq : (box17503_9_gram151_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2512180215051a850a8a081)) = box17503_9_gram153_run0 := by decide +kernel

private def box17503_9_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram153_run0.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_9_gram153_run8 : Option (Grid 11) := box17503_9_gram153_run8Rows.map Grid.ofRows
private theorem box17503_9_gram153_run8_eq : (box17503_9_gram153_run0.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_9_gram153_run8 := by decide +kernel

private theorem box17503_9_gram153_run : box17503_9_gram151_right.bind (run row17503Orientation.signs 11 0x21a77296a28592a182a1a2512180215051a850a8a081) = box17503_9_gram153_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a182a1a2512180215051a850a8a081 box17503_9_gram153_run0_eq (box17503_9_gram153_run8_eq)

def box17503_9_gram153 : Tree 11 := .close 11 0x21a77296a28592a182a1a2512180215051a850a8a081
private theorem box17503_9_gram153_checked : box17503_9_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram151_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram153_run (by decide +kernel)

def box17503_9_gram151 : Tree 11 := .split 5 0xa98051a8518787a1a081 1 8 (113152862739230) box17503_9_gram152 box17503_9_gram153
private theorem box17503_9_gram151_checked : box17503_9_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram149_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram151_run box17503_9_gram151_left_eq box17503_9_gram151_right_eq box17503_9_gram152_checked box17503_9_gram153_checked

def box17503_9_gram149 : Tree 11 := .split 8 0x518353a8a38575a897a187a190a1a041 8 10 (-185942216481570) box17503_9_gram150 box17503_9_gram151
private theorem box17503_9_gram149_checked : box17503_9_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram148_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram149_run box17503_9_gram149_left_eq box17503_9_gram149_right_eq box17503_9_gram150_checked box17503_9_gram151_checked

private def box17503_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram148_right.bind (run row17503Orientation.signs 7 0x97a19081a98091a4918484a174a1))).map Grid.toRows)
private def box17503_9_gram154_run0 : Option (Grid 11) := box17503_9_gram154_run0Rows.map Grid.ofRows
private theorem box17503_9_gram154_run0_eq : (box17503_9_gram148_right.bind (run row17503Orientation.signs 7 0x97a19081a98091a4918484a174a1)) = box17503_9_gram154_run0 := by decide +kernel

private theorem box17503_9_gram154_run : box17503_9_gram148_right.bind (run row17503Orientation.signs 7 0x97a19081a98091a4918484a174a1) = box17503_9_gram154_run0 :=
  box17503_9_gram154_run0_eq

private def box17503_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram154_run0 0 0 8 10 (-185942216481570) false).map Grid.toRows)
private def box17503_9_gram154_left : Option (Grid 11) := box17503_9_gram154_leftRows.map Grid.ofRows
private theorem box17503_9_gram154_left_eq : splitChild? row17503Orientation.signs box17503_9_gram154_run0 0 0 8 10 (-185942216481570) false = box17503_9_gram154_left := by decide +kernel

private def box17503_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram154_run0 0 0 8 10 (-185942216481570) true).map Grid.toRows)
private def box17503_9_gram154_right : Option (Grid 11) := box17503_9_gram154_rightRows.map Grid.ofRows
private theorem box17503_9_gram154_right_eq : splitChild? row17503Orientation.signs box17503_9_gram154_run0 0 0 8 10 (-185942216481570) true = box17503_9_gram154_right := by decide +kernel

private def box17503_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram154_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296429682a5a285824392a1428121803210429692a1438142a021a064a984a1a081a980))).map Grid.toRows)
private def box17503_9_gram155_run0 : Option (Grid 11) := box17503_9_gram155_run0Rows.map Grid.ofRows
private theorem box17503_9_gram155_run0_eq : (box17503_9_gram154_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296429682a5a285824392a1428121803210429692a1438142a021a064a984a1a081a980)) = box17503_9_gram155_run0 := by decide +kernel

private def box17503_9_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram155_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296429682a5a285824392a14281218032104296))).map Grid.toRows)
private def box17503_9_gram155_run8 : Option (Grid 11) := box17503_9_gram155_run8Rows.map Grid.ofRows
private theorem box17503_9_gram155_run8_eq : (box17503_9_gram155_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296429682a5a285824392a14281218032104296)) = box17503_9_gram155_run8 := by decide +kernel

private def box17503_9_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram155_run8.bind (run row17503Orientation.signs 6 0xa852a2712180824072964296))).map Grid.toRows)
private def box17503_9_gram155_run16 : Option (Grid 11) := box17503_9_gram155_run16Rows.map Grid.ofRows
private theorem box17503_9_gram155_run16_eq : (box17503_9_gram155_run8.bind (run row17503Orientation.signs 6 0xa852a2712180824072964296)) = box17503_9_gram155_run16 := by decide +kernel

private theorem box17503_9_gram155_run : box17503_9_gram154_left.bind (run row17503Orientation.signs 22 0xa852a271218082407296429682a5a285824392a1428121803210429692a1438142a021a064a984a1a081a980) = box17503_9_gram155_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa852a271218082407296429682a5a285824392a1428121803210429692a1438142a021a064a984a1a081a980 box17503_9_gram155_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a271218082407296429682a5a285824392a14281218032104296 box17503_9_gram155_run8_eq (box17503_9_gram155_run16_eq))

def box17503_9_gram155 : Tree 11 := .close 22 0xa852a271218082407296429682a5a285824392a1428121803210429692a1438142a021a064a984a1a081a980
private theorem box17503_9_gram155_checked : box17503_9_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram154_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram155_run (by decide +kernel)

private def box17503_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram154_right.bind (run row17503Orientation.signs 8 0x804240214280218082408420427682a5a28572a14281a271823142103210729692a1218064a921a0a98082a5a285a081))).map Grid.toRows)
private def box17503_9_gram156_run0 : Option (Grid 11) := box17503_9_gram156_run0Rows.map Grid.ofRows
private theorem box17503_9_gram156_run0_eq : (box17503_9_gram154_right.bind (run row17503Orientation.signs 8 0x804240214280218082408420427682a5a28572a14281a271823142103210729692a1218064a921a0a98082a5a285a081)) = box17503_9_gram156_run0 := by decide +kernel

private def box17503_9_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram156_run0.bind (run row17503Orientation.signs 8 0x804240214280218082408420427682a5a28572a14281a2718231421032107296))).map Grid.toRows)
private def box17503_9_gram156_run8 : Option (Grid 11) := box17503_9_gram156_run8Rows.map Grid.ofRows
private theorem box17503_9_gram156_run8_eq : (box17503_9_gram156_run0.bind (run row17503Orientation.signs 8 0x804240214280218082408420427682a5a28572a14281a2718231421032107296)) = box17503_9_gram156_run8 := by decide +kernel

private def box17503_9_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram156_run8.bind (run row17503Orientation.signs 8 0x804240214280218082408420427682a5))).map Grid.toRows)
private def box17503_9_gram156_run16 : Option (Grid 11) := box17503_9_gram156_run16Rows.map Grid.ofRows
private theorem box17503_9_gram156_run16_eq : (box17503_9_gram156_run8.bind (run row17503Orientation.signs 8 0x804240214280218082408420427682a5)) = box17503_9_gram156_run16 := by decide +kernel

private theorem box17503_9_gram156_run : box17503_9_gram154_right.bind (run row17503Orientation.signs 24 0x804240214280218082408420427682a5a28572a14281a271823142103210729692a1218064a921a0a98082a5a285a081) = box17503_9_gram156_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x804240214280218082408420427682a5a28572a14281a271823142103210729692a1218064a921a0a98082a5a285a081 box17503_9_gram156_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x804240214280218082408420427682a5a28572a14281a2718231421032107296 box17503_9_gram156_run8_eq (box17503_9_gram156_run16_eq))

def box17503_9_gram156 : Tree 11 := .close 24 0x804240214280218082408420427682a5a28572a14281a271823142103210729692a1218064a921a0a98082a5a285a081
private theorem box17503_9_gram156_checked : box17503_9_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram154_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram156_run (by decide +kernel)

def box17503_9_gram154 : Tree 11 := .split 7 0x97a19081a98091a4918484a174a1 8 10 (-185942216481570) box17503_9_gram155 box17503_9_gram156
private theorem box17503_9_gram154_checked : box17503_9_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram148_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram154_run box17503_9_gram154_left_eq box17503_9_gram154_right_eq box17503_9_gram155_checked box17503_9_gram156_checked

def box17503_9_gram148 : Tree 11 := .split 9 0x90a17481a041904184a1a981a08140818031 1 10 (85348871611685) box17503_9_gram149 box17503_9_gram154
private theorem box17503_9_gram148_checked : box17503_9_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram147_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram148_run box17503_9_gram148_left_eq box17503_9_gram148_right_eq box17503_9_gram149_checked box17503_9_gram154_checked

private def box17503_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram147_right.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a04191a874837183908387a184a193814381a08140818031))).map Grid.toRows)
private def box17503_9_gram157_run0 : Option (Grid 11) := box17503_9_gram157_run0Rows.map Grid.ofRows
private theorem box17503_9_gram157_run0_eq : (box17503_9_gram147_right.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a04191a874837183908387a184a193814381a08140818031)) = box17503_9_gram157_run0 := by decide +kernel

private def box17503_9_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram157_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a04191a874837183))).map Grid.toRows)
private def box17503_9_gram157_run8 : Option (Grid 11) := box17503_9_gram157_run8Rows.map Grid.ofRows
private theorem box17503_9_gram157_run8_eq : (box17503_9_gram157_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a14381a941a04191a874837183)) = box17503_9_gram157_run8 := by decide +kernel

private def box17503_9_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram157_run8.bind (run row17503Orientation.signs 2 0x9081a041))).map Grid.toRows)
private def box17503_9_gram157_run16 : Option (Grid 11) := box17503_9_gram157_run16Rows.map Grid.ofRows
private theorem box17503_9_gram157_run16_eq : (box17503_9_gram157_run8.bind (run row17503Orientation.signs 2 0x9081a041)) = box17503_9_gram157_run16 := by decide +kernel

private theorem box17503_9_gram157_run : box17503_9_gram147_right.bind (run row17503Orientation.signs 18 0x9081a041403190a14381a941a04191a874837183908387a184a193814381a08140818031) = box17503_9_gram157_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9081a041403190a14381a941a04191a874837183908387a184a193814381a08140818031 box17503_9_gram157_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9081a041403190a14381a941a04191a874837183 box17503_9_gram157_run8_eq (box17503_9_gram157_run16_eq))

private def box17503_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram157_run16 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram157_left : Option (Grid 11) := box17503_9_gram157_leftRows.map Grid.ofRows
private theorem box17503_9_gram157_left_eq : splitChild? row17503Orientation.signs box17503_9_gram157_run16 0 0 1 10 (85348871611685) false = box17503_9_gram157_left := by decide +kernel

private def box17503_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram157_run16 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram157_right : Option (Grid 11) := box17503_9_gram157_rightRows.map Grid.ofRows
private theorem box17503_9_gram157_right_eq : splitChild? row17503Orientation.signs box17503_9_gram157_run16 0 0 1 10 (85348871611685) true = box17503_9_gram157_right := by decide +kernel

private def box17503_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram157_left.bind (run row17503Orientation.signs 8 0x3210427672a121a0a041403164a7729697a192a1438121a0a980718387a184a174a1a041))).map Grid.toRows)
private def box17503_9_gram158_run0 : Option (Grid 11) := box17503_9_gram158_run0Rows.map Grid.ofRows
private theorem box17503_9_gram158_run0_eq : (box17503_9_gram157_left.bind (run row17503Orientation.signs 8 0x3210427672a121a0a041403164a7729697a192a1438121a0a980718387a184a174a1a041)) = box17503_9_gram158_run0 := by decide +kernel

private def box17503_9_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram158_run0.bind (run row17503Orientation.signs 8 0x3210427672a121a0a041403164a7729697a192a1))).map Grid.toRows)
private def box17503_9_gram158_run8 : Option (Grid 11) := box17503_9_gram158_run8Rows.map Grid.ofRows
private theorem box17503_9_gram158_run8_eq : (box17503_9_gram158_run0.bind (run row17503Orientation.signs 8 0x3210427672a121a0a041403164a7729697a192a1)) = box17503_9_gram158_run8 := by decide +kernel

private def box17503_9_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram158_run8.bind (run row17503Orientation.signs 2 0x32104276))).map Grid.toRows)
private def box17503_9_gram158_run16 : Option (Grid 11) := box17503_9_gram158_run16Rows.map Grid.ofRows
private theorem box17503_9_gram158_run16_eq : (box17503_9_gram158_run8.bind (run row17503Orientation.signs 2 0x32104276)) = box17503_9_gram158_run16 := by decide +kernel

private theorem box17503_9_gram158_run : box17503_9_gram157_left.bind (run row17503Orientation.signs 18 0x3210427672a121a0a041403164a7729697a192a1438121a0a980718387a184a174a1a041) = box17503_9_gram158_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x3210427672a121a0a041403164a7729697a192a1438121a0a980718387a184a174a1a041 box17503_9_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x3210427672a121a0a041403164a7729697a192a1 box17503_9_gram158_run8_eq (box17503_9_gram158_run16_eq))

private def box17503_9_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram158_run16 0 0 8 10 (-185942216481570) false).map Grid.toRows)
private def box17503_9_gram158_left : Option (Grid 11) := box17503_9_gram158_leftRows.map Grid.ofRows
private theorem box17503_9_gram158_left_eq : splitChild? row17503Orientation.signs box17503_9_gram158_run16 0 0 8 10 (-185942216481570) false = box17503_9_gram158_left := by decide +kernel

private def box17503_9_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram158_run16 0 0 8 10 (-185942216481570) true).map Grid.toRows)
private def box17503_9_gram158_right : Option (Grid 11) := box17503_9_gram158_rightRows.map Grid.ofRows
private theorem box17503_9_gram158_right_eq : splitChild? row17503Orientation.signs box17503_9_gram158_run16 0 0 8 10 (-185942216481570) true = box17503_9_gram158_right := by decide +kernel

private def box17503_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram158_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980))).map Grid.toRows)
private def box17503_9_gram159_run0 : Option (Grid 11) := box17503_9_gram159_run0Rows.map Grid.ofRows
private theorem box17503_9_gram159_run0_eq : (box17503_9_gram158_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980)) = box17503_9_gram159_run0 := by decide +kernel

private def box17503_9_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram159_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a9))).map Grid.toRows)
private def box17503_9_gram159_run8 : Option (Grid 11) := box17503_9_gram159_run8Rows.map Grid.ofRows
private theorem box17503_9_gram159_run8_eq : (box17503_9_gram159_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a9)) = box17503_9_gram159_run8 := by decide +kernel

private def box17503_9_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram159_run8.bind (run row17503Orientation.signs 6 0x21a72187729682a5a2857183))).map Grid.toRows)
private def box17503_9_gram159_run16 : Option (Grid 11) := box17503_9_gram159_run16Rows.map Grid.ofRows
private theorem box17503_9_gram159_run16_eq : (box17503_9_gram159_run8.bind (run row17503Orientation.signs 6 0x21a72187729682a5a2857183)) = box17503_9_gram159_run16 := by decide +kernel

private theorem box17503_9_gram159_run : box17503_9_gram158_left.bind (run row17503Orientation.signs 22 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980) = box17503_9_gram159_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980 box17503_9_gram159_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a9 box17503_9_gram159_run8_eq (box17503_9_gram159_run16_eq))

def box17503_9_gram159 : Tree 11 := .close 22 0x21a72187729682a5a2857183824397a192a14381a27142a021a087a991a87296718387a184a192a1a081a980
private theorem box17503_9_gram159_checked : box17503_9_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram158_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram159_run (by decide +kernel)

private def box17503_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram158_right.bind (run row17503Orientation.signs 7 0x4276729692a172a121a0a28582a5))).map Grid.toRows)
private def box17503_9_gram160_run0 : Option (Grid 11) := box17503_9_gram160_run0Rows.map Grid.ofRows
private theorem box17503_9_gram160_run0_eq : (box17503_9_gram158_right.bind (run row17503Orientation.signs 7 0x4276729692a172a121a0a28582a5)) = box17503_9_gram160_run0 := by decide +kernel

private theorem box17503_9_gram160_run : box17503_9_gram158_right.bind (run row17503Orientation.signs 7 0x4276729692a172a121a0a28582a5) = box17503_9_gram160_run0 :=
  box17503_9_gram160_run0_eq

private def box17503_9_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram160_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram160_left : Option (Grid 11) := box17503_9_gram160_leftRows.map Grid.ofRows
private theorem box17503_9_gram160_left_eq : splitChild? row17503Orientation.signs box17503_9_gram160_run0 0 0 1 8 (137542440410966) false = box17503_9_gram160_left := by decide +kernel

private def box17503_9_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram160_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram160_right : Option (Grid 11) := box17503_9_gram160_rightRows.map Grid.ofRows
private theorem box17503_9_gram160_right_eq : splitChild? row17503Orientation.signs box17503_9_gram160_run0 0 0 1 8 (137542440410966) true = box17503_9_gram160_right := by decide +kernel

private def box17503_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram160_left.bind (run row17503Orientation.signs 8 0x21a772969276a285824397a192a172a14381a27142a0a9802180718387a184a140a1a081908140818031))).map Grid.toRows)
private def box17503_9_gram161_run0 : Option (Grid 11) := box17503_9_gram161_run0Rows.map Grid.ofRows
private theorem box17503_9_gram161_run0_eq : (box17503_9_gram160_left.bind (run row17503Orientation.signs 8 0x21a772969276a285824397a192a172a14381a27142a0a9802180718387a184a140a1a081908140818031)) = box17503_9_gram161_run0 := by decide +kernel

private def box17503_9_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram161_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824397a192a172a14381a27142a0a9802180))).map Grid.toRows)
private def box17503_9_gram161_run8 : Option (Grid 11) := box17503_9_gram161_run8Rows.map Grid.ofRows
private theorem box17503_9_gram161_run8_eq : (box17503_9_gram161_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824397a192a172a14381a27142a0a9802180)) = box17503_9_gram161_run8 := by decide +kernel

private def box17503_9_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram161_run8.bind (run row17503Orientation.signs 5 0x21a772969276a2858243))).map Grid.toRows)
private def box17503_9_gram161_run16 : Option (Grid 11) := box17503_9_gram161_run16Rows.map Grid.ofRows
private theorem box17503_9_gram161_run16_eq : (box17503_9_gram161_run8.bind (run row17503Orientation.signs 5 0x21a772969276a2858243)) = box17503_9_gram161_run16 := by decide +kernel

private theorem box17503_9_gram161_run : box17503_9_gram160_left.bind (run row17503Orientation.signs 21 0x21a772969276a285824397a192a172a14381a27142a0a9802180718387a184a140a1a081908140818031) = box17503_9_gram161_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a772969276a285824397a192a172a14381a27142a0a9802180718387a184a140a1a081908140818031 box17503_9_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a285824397a192a172a14381a27142a0a9802180 box17503_9_gram161_run8_eq (box17503_9_gram161_run16_eq))

def box17503_9_gram161 : Tree 11 := .close 21 0x21a772969276a285824397a192a172a14381a27142a0a9802180718387a184a140a1a081908140818031
private theorem box17503_9_gram161_checked : box17503_9_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram160_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram161_run (by decide +kernel)

private def box17503_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram160_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0718387a184a140a14381a081))).map Grid.toRows)
private def box17503_9_gram162_run0 : Option (Grid 11) := box17503_9_gram162_run0Rows.map Grid.ofRows
private theorem box17503_9_gram162_run0_eq : (box17503_9_gram160_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a0718387a184a140a14381a081)) = box17503_9_gram162_run0 := by decide +kernel

private def box17503_9_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram162_run0.bind (run row17503Orientation.signs 6 0x21a77296a285824397a192a1))).map Grid.toRows)
private def box17503_9_gram162_run8 : Option (Grid 11) := box17503_9_gram162_run8Rows.map Grid.ofRows
private theorem box17503_9_gram162_run8_eq : (box17503_9_gram162_run0.bind (run row17503Orientation.signs 6 0x21a77296a285824397a192a1)) = box17503_9_gram162_run8 := by decide +kernel

private theorem box17503_9_gram162_run : box17503_9_gram160_right.bind (run row17503Orientation.signs 14 0x21a77296a285824397a192a142a021a0718387a184a140a14381a081) = box17503_9_gram162_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a285824397a192a142a021a0718387a184a140a14381a081 box17503_9_gram162_run0_eq (box17503_9_gram162_run8_eq)

def box17503_9_gram162 : Tree 11 := .close 14 0x21a77296a285824397a192a142a021a0718387a184a140a14381a081
private theorem box17503_9_gram162_checked : box17503_9_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram160_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram162_run (by decide +kernel)

def box17503_9_gram160 : Tree 11 := .split 7 0x4276729692a172a121a0a28582a5 1 8 (137542440410966) box17503_9_gram161 box17503_9_gram162
private theorem box17503_9_gram160_checked : box17503_9_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram158_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram160_run box17503_9_gram160_left_eq box17503_9_gram160_right_eq box17503_9_gram161_checked box17503_9_gram162_checked

def box17503_9_gram158 : Tree 11 := .split 18 0x3210427672a121a0a041403164a7729697a192a1438121a0a980718387a184a174a1a041 8 10 (-185942216481570) box17503_9_gram159 box17503_9_gram160
private theorem box17503_9_gram158_checked : box17503_9_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram157_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram158_run box17503_9_gram158_left_eq box17503_9_gram158_right_eq box17503_9_gram159_checked box17503_9_gram160_checked

private def box17503_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram157_right.bind (run row17503Orientation.signs 8 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081))).map Grid.toRows)
private def box17503_9_gram163_run0 : Option (Grid 11) := box17503_9_gram163_run0Rows.map Grid.ofRows
private theorem box17503_9_gram163_run0_eq : (box17503_9_gram157_right.bind (run row17503Orientation.signs 8 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081)) = box17503_9_gram163_run0 := by decide +kernel

private def box17503_9_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram163_run0.bind (run row17503Orientation.signs 8 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a941))).map Grid.toRows)
private def box17503_9_gram163_run8 : Option (Grid 11) := box17503_9_gram163_run8Rows.map Grid.ofRows
private theorem box17503_9_gram163_run8_eq : (box17503_9_gram163_run0.bind (run row17503Orientation.signs 8 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a941)) = box17503_9_gram163_run8 := by decide +kernel

private def box17503_9_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram163_run8.bind (run row17503Orientation.signs 8 0xa285827372a13281a2717261218061a982a5a671))).map Grid.toRows)
private def box17503_9_gram163_run16 : Option (Grid 11) := box17503_9_gram163_run16Rows.map Grid.ofRows
private theorem box17503_9_gram163_run16_eq : (box17503_9_gram163_run8.bind (run row17503Orientation.signs 8 0xa285827372a13281a2717261218061a982a5a671)) = box17503_9_gram163_run16 := by decide +kernel

private def box17503_9_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram163_run16.bind (run row17503Orientation.signs 2 0xa2858273))).map Grid.toRows)
private def box17503_9_gram163_run24 : Option (Grid 11) := box17503_9_gram163_run24Rows.map Grid.ofRows
private theorem box17503_9_gram163_run24_eq : (box17503_9_gram163_run16.bind (run row17503Orientation.signs 2 0xa2858273)) = box17503_9_gram163_run24 := by decide +kernel

private theorem box17503_9_gram163_run : box17503_9_gram157_right.bind (run row17503Orientation.signs 26 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081) = box17503_9_gram163_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081 box17503_9_gram163_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a941 box17503_9_gram163_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa285827372a13281a2717261218061a982a5a671 box17503_9_gram163_run16_eq (box17503_9_gram163_run24_eq)))

def box17503_9_gram163 : Tree 11 := .close 26 0xa285827372a13281a2717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a864a791a4718387a174a1a081
private theorem box17503_9_gram163_checked : box17503_9_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram163_run (by decide +kernel)

def box17503_9_gram157 : Tree 11 := .split 18 0x9081a041403190a14381a941a04191a874837183908387a184a193814381a08140818031 1 10 (85348871611685) box17503_9_gram158 box17503_9_gram163
private theorem box17503_9_gram157_checked : box17503_9_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram147_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram157_run box17503_9_gram157_left_eq box17503_9_gram157_right_eq box17503_9_gram158_checked box17503_9_gram163_checked

def box17503_9_gram147 : Tree 11 := .split 2 0x91a884a1 1 8 (125347651575098) box17503_9_gram148 box17503_9_gram157
private theorem box17503_9_gram147_checked : box17503_9_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram146_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram147_run box17503_9_gram147_left_eq box17503_9_gram147_right_eq box17503_9_gram148_checked box17503_9_gram157_checked

private theorem box17503_9_gram164_run : box17503_9_gram146_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram146_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram146_right

private def box17503_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram146_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram164_left : Option (Grid 11) := box17503_9_gram164_leftRows.map Grid.ofRows
private theorem box17503_9_gram164_left_eq : splitChild? row17503Orientation.signs box17503_9_gram146_right 0 0 1 8 (125347651575098) false = box17503_9_gram164_left := by decide +kernel

private def box17503_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram146_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram164_right : Option (Grid 11) := box17503_9_gram164_rightRows.map Grid.ofRows
private theorem box17503_9_gram164_right_eq : splitChild? row17503Orientation.signs box17503_9_gram146_right 0 0 1 8 (125347651575098) true = box17503_9_gram164_right := by decide +kernel

private def box17503_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram164_left.bind (run row17503Orientation.signs 5 0xa04175a8408187318031))).map Grid.toRows)
private def box17503_9_gram165_run0 : Option (Grid 11) := box17503_9_gram165_run0Rows.map Grid.ofRows
private theorem box17503_9_gram165_run0_eq : (box17503_9_gram164_left.bind (run row17503Orientation.signs 5 0xa04175a8408187318031)) = box17503_9_gram165_run0 := by decide +kernel

private theorem box17503_9_gram165_run : box17503_9_gram164_left.bind (run row17503Orientation.signs 5 0xa04175a8408187318031) = box17503_9_gram165_run0 :=
  box17503_9_gram165_run0_eq

private def box17503_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram165_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram165_left : Option (Grid 11) := box17503_9_gram165_leftRows.map Grid.ofRows
private theorem box17503_9_gram165_left_eq : splitChild? row17503Orientation.signs box17503_9_gram165_run0 0 0 1 10 (85348871611685) false = box17503_9_gram165_left := by decide +kernel

private def box17503_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram165_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram165_right : Option (Grid 11) := box17503_9_gram165_rightRows.map Grid.ofRows
private theorem box17503_9_gram165_right_eq : splitChild? row17503Orientation.signs box17503_9_gram165_run0 0 0 1 10 (85348871611685) true = box17503_9_gram165_right := by decide +kernel

private def box17503_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram165_left.bind (run row17503Orientation.signs 3 0x9041518353a8))).map Grid.toRows)
private def box17503_9_gram166_run0 : Option (Grid 11) := box17503_9_gram166_run0Rows.map Grid.ofRows
private theorem box17503_9_gram166_run0_eq : (box17503_9_gram165_left.bind (run row17503Orientation.signs 3 0x9041518353a8)) = box17503_9_gram166_run0 := by decide +kernel

private theorem box17503_9_gram166_run : box17503_9_gram165_left.bind (run row17503Orientation.signs 3 0x9041518353a8) = box17503_9_gram166_run0 :=
  box17503_9_gram166_run0_eq

private def box17503_9_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram166_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram166_left : Option (Grid 11) := box17503_9_gram166_leftRows.map Grid.ofRows
private theorem box17503_9_gram166_left_eq : splitChild? row17503Orientation.signs box17503_9_gram166_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram166_left := by decide +kernel

private def box17503_9_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram166_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram166_right : Option (Grid 11) := box17503_9_gram166_rightRows.map Grid.ofRows
private theorem box17503_9_gram166_right_eq : splitChild? row17503Orientation.signs box17503_9_gram166_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram166_right := by decide +kernel

private def box17503_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram166_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a18271a980218082a59184a25184a051a887a1a081))).map Grid.toRows)
private def box17503_9_gram167_run0 : Option (Grid 11) := box17503_9_gram167_run0Rows.map Grid.ofRows
private theorem box17503_9_gram167_run0_eq : (box17503_9_gram166_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a18271a980218082a59184a25184a051a887a1a081)) = box17503_9_gram167_run0 := by decide +kernel

private def box17503_9_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram167_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a18271a980))).map Grid.toRows)
private def box17503_9_gram167_run8 : Option (Grid 11) := box17503_9_gram167_run8Rows.map Grid.ofRows
private theorem box17503_9_gram167_run8_eq : (box17503_9_gram167_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a18271a980)) = box17503_9_gram167_run8 := by decide +kernel

private def box17503_9_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram167_run8.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_9_gram167_run16 : Option (Grid 11) := box17503_9_gram167_run16Rows.map Grid.ofRows
private theorem box17503_9_gram167_run16_eq : (box17503_9_gram167_run8.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_9_gram167_run16 := by decide +kernel

private theorem box17503_9_gram167_run : box17503_9_gram166_left.bind (run row17503Orientation.signs 18 0x21a72187729682a5a28597a192a182a18271a980218082a59184a25184a051a887a1a081) = box17503_9_gram167_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a72187729682a5a28597a192a182a18271a980218082a59184a25184a051a887a1a081 box17503_9_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a72187729682a5a28597a192a182a18271a980 box17503_9_gram167_run8_eq (box17503_9_gram167_run16_eq))

def box17503_9_gram167 : Tree 11 := .close 18 0x21a72187729682a5a28597a192a182a18271a980218082a59184a25184a051a887a1a081
private theorem box17503_9_gram167_checked : box17503_9_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram166_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram167_run (by decide +kernel)

private def box17503_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram166_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a891849084718350a287a184a140a1a081))).map Grid.toRows)
private def box17503_9_gram168_run0 : Option (Grid 11) := box17503_9_gram168_run0Rows.map Grid.ofRows
private theorem box17503_9_gram168_run0_eq : (box17503_9_gram166_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a891849084718350a287a184a140a1a081)) = box17503_9_gram168_run0 := by decide +kernel

private def box17503_9_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram168_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a8))).map Grid.toRows)
private def box17503_9_gram168_run8 : Option (Grid 11) := box17503_9_gram168_run8Rows.map Grid.ofRows
private theorem box17503_9_gram168_run8_eq : (box17503_9_gram168_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a8)) = box17503_9_gram168_run8 := by decide +kernel

private def box17503_9_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram168_run8.bind (run row17503Orientation.signs 7 0x21a72187729682a5a28597a192a1))).map Grid.toRows)
private def box17503_9_gram168_run16 : Option (Grid 11) := box17503_9_gram168_run16Rows.map Grid.ofRows
private theorem box17503_9_gram168_run16_eq : (box17503_9_gram168_run8.bind (run row17503Orientation.signs 7 0x21a72187729682a5a28597a192a1)) = box17503_9_gram168_run16 := by decide +kernel

private theorem box17503_9_gram168_run : box17503_9_gram166_right.bind (run row17503Orientation.signs 23 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a891849084718350a287a184a140a1a081) = box17503_9_gram168_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a891849084718350a287a184a140a1a081 box17503_9_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a8 box17503_9_gram168_run8_eq (box17503_9_gram168_run16_eq))

def box17503_9_gram168 : Tree 11 := .close 23 0x21a72187729682a5a28597a192a1a2818271a251a9802180215051a850a891849084718350a287a184a140a1a081
private theorem box17503_9_gram168_checked : box17503_9_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram166_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram168_run (by decide +kernel)

def box17503_9_gram166 : Tree 11 := .split 3 0x9041518353a8 8 10 (-160793880264100) box17503_9_gram167 box17503_9_gram168
private theorem box17503_9_gram166_checked : box17503_9_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram165_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram166_run box17503_9_gram166_left_eq box17503_9_gram166_right_eq box17503_9_gram167_checked box17503_9_gram168_checked

private def box17503_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram165_right.bind (run row17503Orientation.signs 4 0x5183904153a891a4))).map Grid.toRows)
private def box17503_9_gram169_run0 : Option (Grid 11) := box17503_9_gram169_run0Rows.map Grid.ofRows
private theorem box17503_9_gram169_run0_eq : (box17503_9_gram165_right.bind (run row17503Orientation.signs 4 0x5183904153a891a4)) = box17503_9_gram169_run0 := by decide +kernel

private theorem box17503_9_gram169_run : box17503_9_gram165_right.bind (run row17503Orientation.signs 4 0x5183904153a891a4) = box17503_9_gram169_run0 :=
  box17503_9_gram169_run0_eq

private def box17503_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram169_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram169_left : Option (Grid 11) := box17503_9_gram169_leftRows.map Grid.ofRows
private theorem box17503_9_gram169_left_eq : splitChild? row17503Orientation.signs box17503_9_gram169_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram169_left := by decide +kernel

private def box17503_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram169_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram169_right : Option (Grid 11) := box17503_9_gram169_rightRows.map Grid.ofRows
private theorem box17503_9_gram169_right_eq : splitChild? row17503Orientation.signs box17503_9_gram169_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram169_right := by decide +kernel

private def box17503_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram169_left.bind (run row17503Orientation.signs 8 0x97a1a98075a190a1a98051a85187918487a184a1a081))).map Grid.toRows)
private def box17503_9_gram170_run0 : Option (Grid 11) := box17503_9_gram170_run0Rows.map Grid.ofRows
private theorem box17503_9_gram170_run0_eq : (box17503_9_gram169_left.bind (run row17503Orientation.signs 8 0x97a1a98075a190a1a98051a85187918487a184a1a081)) = box17503_9_gram170_run0 := by decide +kernel

private def box17503_9_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram170_run0.bind (run row17503Orientation.signs 3 0x97a1a98075a1))).map Grid.toRows)
private def box17503_9_gram170_run8 : Option (Grid 11) := box17503_9_gram170_run8Rows.map Grid.ofRows
private theorem box17503_9_gram170_run8_eq : (box17503_9_gram170_run0.bind (run row17503Orientation.signs 3 0x97a1a98075a1)) = box17503_9_gram170_run8 := by decide +kernel

private theorem box17503_9_gram170_run : box17503_9_gram169_left.bind (run row17503Orientation.signs 11 0x97a1a98075a190a1a98051a85187918487a184a1a081) = box17503_9_gram170_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x97a1a98075a190a1a98051a85187918487a184a1a081 box17503_9_gram170_run0_eq (box17503_9_gram170_run8_eq)

private def box17503_9_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram170_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram170_left : Option (Grid 11) := box17503_9_gram170_leftRows.map Grid.ofRows
private theorem box17503_9_gram170_left_eq : splitChild? row17503Orientation.signs box17503_9_gram170_run8 0 0 1 8 (113152862739230) false = box17503_9_gram170_left := by decide +kernel

private def box17503_9_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram170_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram170_right : Option (Grid 11) := box17503_9_gram170_rightRows.map Grid.ofRows
private theorem box17503_9_gram170_right_eq : splitChild? row17503Orientation.signs box17503_9_gram170_run8 0 0 1 8 (113152862739230) true = box17503_9_gram170_right := by decide +kernel

private def box17503_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram170_left.bind (run row17503Orientation.signs 8 0x32a832a7729682a572a5a28592a182a1a381a2512180))).map Grid.toRows)
private def box17503_9_gram171_run0 : Option (Grid 11) := box17503_9_gram171_run0Rows.map Grid.ofRows
private theorem box17503_9_gram171_run0_eq : (box17503_9_gram170_left.bind (run row17503Orientation.signs 8 0x32a832a7729682a572a5a28592a182a1a381a2512180)) = box17503_9_gram171_run0 := by decide +kernel

private def box17503_9_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram171_run0.bind (run row17503Orientation.signs 3 0x32a832a77296))).map Grid.toRows)
private def box17503_9_gram171_run8 : Option (Grid 11) := box17503_9_gram171_run8Rows.map Grid.ofRows
private theorem box17503_9_gram171_run8_eq : (box17503_9_gram171_run0.bind (run row17503Orientation.signs 3 0x32a832a77296)) = box17503_9_gram171_run8 := by decide +kernel

private theorem box17503_9_gram171_run : box17503_9_gram170_left.bind (run row17503Orientation.signs 11 0x32a832a7729682a572a5a28592a182a1a381a2512180) = box17503_9_gram171_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x32a832a7729682a572a5a28592a182a1a381a2512180 box17503_9_gram171_run0_eq (box17503_9_gram171_run8_eq)

def box17503_9_gram171 : Tree 11 := .close 11 0x32a832a7729682a572a5a28592a182a1a381a2512180
private theorem box17503_9_gram171_checked : box17503_9_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram170_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram171_run (by decide +kernel)

private def box17503_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram170_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a172a1a25182a0a980218051a8918487a184a1a08190818031))).map Grid.toRows)
private def box17503_9_gram172_run0 : Option (Grid 11) := box17503_9_gram172_run0Rows.map Grid.ofRows
private theorem box17503_9_gram172_run0_eq : (box17503_9_gram170_right.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a172a1a25182a0a980218051a8918487a184a1a08190818031)) = box17503_9_gram172_run0 := by decide +kernel

private def box17503_9_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram172_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a172a1a25182a0a980))).map Grid.toRows)
private def box17503_9_gram172_run8 : Option (Grid 11) := box17503_9_gram172_run8Rows.map Grid.ofRows
private theorem box17503_9_gram172_run8_eq : (box17503_9_gram172_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a28592a172a1a25182a0a980)) = box17503_9_gram172_run8 := by decide +kernel

private def box17503_9_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram172_run8.bind (run row17503Orientation.signs 4 0x219882a721a77296))).map Grid.toRows)
private def box17503_9_gram172_run16 : Option (Grid 11) := box17503_9_gram172_run16Rows.map Grid.ofRows
private theorem box17503_9_gram172_run16_eq : (box17503_9_gram172_run8.bind (run row17503Orientation.signs 4 0x219882a721a77296)) = box17503_9_gram172_run16 := by decide +kernel

private theorem box17503_9_gram172_run : box17503_9_gram170_right.bind (run row17503Orientation.signs 20 0x219882a721a77296927682a5a28592a172a1a25182a0a980218051a8918487a184a1a08190818031) = box17503_9_gram172_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x219882a721a77296927682a5a28592a172a1a25182a0a980218051a8918487a184a1a08190818031 box17503_9_gram172_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x219882a721a77296927682a5a28592a172a1a25182a0a980 box17503_9_gram172_run8_eq (box17503_9_gram172_run16_eq))

def box17503_9_gram172 : Tree 11 := .close 20 0x219882a721a77296927682a5a28592a172a1a25182a0a980218051a8918487a184a1a08190818031
private theorem box17503_9_gram172_checked : box17503_9_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram170_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram172_run (by decide +kernel)

def box17503_9_gram170 : Tree 11 := .split 11 0x97a1a98075a190a1a98051a85187918487a184a1a081 1 8 (113152862739230) box17503_9_gram171 box17503_9_gram172
private theorem box17503_9_gram170_checked : box17503_9_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram169_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram170_run box17503_9_gram170_left_eq box17503_9_gram170_right_eq box17503_9_gram171_checked box17503_9_gram172_checked

private def box17503_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram169_right.bind (run row17503Orientation.signs 8 0x97a1a980918484a051a8518787a140a1a081))).map Grid.toRows)
private def box17503_9_gram173_run0 : Option (Grid 11) := box17503_9_gram173_run0Rows.map Grid.ofRows
private theorem box17503_9_gram173_run0_eq : (box17503_9_gram169_right.bind (run row17503Orientation.signs 8 0x97a1a980918484a051a8518787a140a1a081)) = box17503_9_gram173_run0 := by decide +kernel

private def box17503_9_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram173_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_9_gram173_run8 : Option (Grid 11) := box17503_9_gram173_run8Rows.map Grid.ofRows
private theorem box17503_9_gram173_run8_eq : (box17503_9_gram173_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_9_gram173_run8 := by decide +kernel

private theorem box17503_9_gram173_run : box17503_9_gram169_right.bind (run row17503Orientation.signs 9 0x97a1a980918484a051a8518787a140a1a081) = box17503_9_gram173_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a1a980918484a051a8518787a140a1a081 box17503_9_gram173_run0_eq (box17503_9_gram173_run8_eq)

private def box17503_9_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram173_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram173_left : Option (Grid 11) := box17503_9_gram173_leftRows.map Grid.ofRows
private theorem box17503_9_gram173_left_eq : splitChild? row17503Orientation.signs box17503_9_gram173_run8 0 0 1 8 (113152862739230) false = box17503_9_gram173_left := by decide +kernel

private def box17503_9_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram173_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram173_right : Option (Grid 11) := box17503_9_gram173_rightRows.map Grid.ofRows
private theorem box17503_9_gram173_right_eq : splitChild? row17503Orientation.signs box17503_9_gram173_run8 0 0 1 8 (113152862739230) true = box17503_9_gram173_right := by decide +kernel

private def box17503_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram173_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2818271a2512180))).map Grid.toRows)
private def box17503_9_gram174_run0 : Option (Grid 11) := box17503_9_gram174_run0Rows.map Grid.ofRows
private theorem box17503_9_gram174_run0_eq : (box17503_9_gram173_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a1a2818271a2512180)) = box17503_9_gram174_run0 := by decide +kernel

private def box17503_9_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram174_run0.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_9_gram174_run8 : Option (Grid 11) := box17503_9_gram174_run8Rows.map Grid.ofRows
private theorem box17503_9_gram174_run8_eq : (box17503_9_gram174_run0.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_9_gram174_run8 := by decide +kernel

private theorem box17503_9_gram174_run : box17503_9_gram173_left.bind (run row17503Orientation.signs 9 0x21a77296a28592a182a1a2818271a2512180) = box17503_9_gram174_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a182a1a2818271a2512180 box17503_9_gram174_run0_eq (box17503_9_gram174_run8_eq)

def box17503_9_gram174 : Tree 11 := .close 9 0x21a77296a28592a182a1a2818271a2512180
private theorem box17503_9_gram174_checked : box17503_9_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram174_run (by decide +kernel)

private def box17503_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram173_right.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a980218051a8918484a190a1a0818031))).map Grid.toRows)
private def box17503_9_gram175_run0 : Option (Grid 11) := box17503_9_gram175_run0Rows.map Grid.ofRows
private theorem box17503_9_gram175_run0_eq : (box17503_9_gram173_right.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a980218051a8918484a190a1a0818031)) = box17503_9_gram175_run0 := by decide +kernel

private def box17503_9_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram175_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0))).map Grid.toRows)
private def box17503_9_gram175_run8 : Option (Grid 11) := box17503_9_gram175_run8Rows.map Grid.ofRows
private theorem box17503_9_gram175_run8_eq : (box17503_9_gram175_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0)) = box17503_9_gram175_run8 := by decide +kernel

private theorem box17503_9_gram175_run : box17503_9_gram173_right.bind (run row17503Orientation.signs 16 0x927672a5a28597a175a192a1a25182a0a980218051a8918484a190a1a0818031) = box17503_9_gram175_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927672a5a28597a175a192a1a25182a0a980218051a8918484a190a1a0818031 box17503_9_gram175_run0_eq (box17503_9_gram175_run8_eq)

def box17503_9_gram175 : Tree 11 := .close 16 0x927672a5a28597a175a192a1a25182a0a980218051a8918484a190a1a0818031
private theorem box17503_9_gram175_checked : box17503_9_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram173_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram175_run (by decide +kernel)

def box17503_9_gram173 : Tree 11 := .split 9 0x97a1a980918484a051a8518787a140a1a081 1 8 (113152862739230) box17503_9_gram174 box17503_9_gram175
private theorem box17503_9_gram173_checked : box17503_9_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram169_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram173_run box17503_9_gram173_left_eq box17503_9_gram173_right_eq box17503_9_gram174_checked box17503_9_gram175_checked

def box17503_9_gram169 : Tree 11 := .split 4 0x5183904153a891a4 8 10 (-160793880264100) box17503_9_gram170 box17503_9_gram173
private theorem box17503_9_gram169_checked : box17503_9_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram169_run box17503_9_gram169_left_eq box17503_9_gram169_right_eq box17503_9_gram170_checked box17503_9_gram173_checked

def box17503_9_gram165 : Tree 11 := .split 5 0xa04175a8408187318031 1 10 (85348871611685) box17503_9_gram166 box17503_9_gram169
private theorem box17503_9_gram165_checked : box17503_9_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram164_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram165_run box17503_9_gram165_left_eq box17503_9_gram165_right_eq box17503_9_gram166_checked box17503_9_gram169_checked

private def box17503_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram164_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram176_run0 : Option (Grid 11) := box17503_9_gram176_run0Rows.map Grid.ofRows
private theorem box17503_9_gram176_run0_eq : (box17503_9_gram164_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram176_run0 := by decide +kernel

private theorem box17503_9_gram176_run : box17503_9_gram164_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram176_run0 :=
  box17503_9_gram176_run0_eq

private def box17503_9_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram176_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram176_left : Option (Grid 11) := box17503_9_gram176_leftRows.map Grid.ofRows
private theorem box17503_9_gram176_left_eq : splitChild? row17503Orientation.signs box17503_9_gram176_run0 0 0 1 10 (85348871611685) false = box17503_9_gram176_left := by decide +kernel

private def box17503_9_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram176_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram176_right : Option (Grid 11) := box17503_9_gram176_rightRows.map Grid.ofRows
private theorem box17503_9_gram176_right_eq : splitChild? row17503Orientation.signs box17503_9_gram176_run0 0 0 1 10 (85348871611685) true = box17503_9_gram176_right := by decide +kernel

private def box17503_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram176_left.bind (run row17503Orientation.signs 3 0xa38590839381))).map Grid.toRows)
private def box17503_9_gram177_run0 : Option (Grid 11) := box17503_9_gram177_run0Rows.map Grid.ofRows
private theorem box17503_9_gram177_run0_eq : (box17503_9_gram176_left.bind (run row17503Orientation.signs 3 0xa38590839381)) = box17503_9_gram177_run0 := by decide +kernel

private theorem box17503_9_gram177_run : box17503_9_gram176_left.bind (run row17503Orientation.signs 3 0xa38590839381) = box17503_9_gram177_run0 :=
  box17503_9_gram177_run0_eq

private def box17503_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram177_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram177_left : Option (Grid 11) := box17503_9_gram177_leftRows.map Grid.ofRows
private theorem box17503_9_gram177_left_eq : splitChild? row17503Orientation.signs box17503_9_gram177_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram177_left := by decide +kernel

private def box17503_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram177_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram177_right : Option (Grid 11) := box17503_9_gram177_rightRows.map Grid.ofRows
private theorem box17503_9_gram177_right_eq : splitChild? row17503Orientation.signs box17503_9_gram177_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram177_right := by decide +kernel

private def box17503_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram177_left.bind (run row17503Orientation.signs 8 0xa04140314381a94175a853a891a884a1))).map Grid.toRows)
private def box17503_9_gram178_run0 : Option (Grid 11) := box17503_9_gram178_run0Rows.map Grid.ofRows
private theorem box17503_9_gram178_run0_eq : (box17503_9_gram177_left.bind (run row17503Orientation.signs 8 0xa04140314381a94175a853a891a884a1)) = box17503_9_gram178_run0 := by decide +kernel

private theorem box17503_9_gram178_run : box17503_9_gram177_left.bind (run row17503Orientation.signs 8 0xa04140314381a94175a853a891a884a1) = box17503_9_gram178_run0 :=
  box17503_9_gram178_run0_eq

private def box17503_9_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram178_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram178_left : Option (Grid 11) := box17503_9_gram178_leftRows.map Grid.ofRows
private theorem box17503_9_gram178_left_eq : splitChild? row17503Orientation.signs box17503_9_gram178_run0 0 0 1 8 (137542440410966) false = box17503_9_gram178_left := by decide +kernel

private def box17503_9_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram178_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram178_right : Option (Grid 11) := box17503_9_gram178_rightRows.map Grid.ofRows
private theorem box17503_9_gram178_right_eq : splitChild? row17503Orientation.signs box17503_9_gram178_run0 0 0 1 8 (137542440410966) true = box17503_9_gram178_right := by decide +kernel

private def box17503_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram178_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a851879184518387a184a1a0818031))).map Grid.toRows)
private def box17503_9_gram179_run0 : Option (Grid 11) := box17503_9_gram179_run0Rows.map Grid.ofRows
private theorem box17503_9_gram179_run0_eq : (box17503_9_gram178_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a851879184518387a184a1a0818031)) = box17503_9_gram179_run0 := by decide +kernel

private def box17503_9_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram179_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a8))).map Grid.toRows)
private def box17503_9_gram179_run8 : Option (Grid 11) := box17503_9_gram179_run8Rows.map Grid.ofRows
private theorem box17503_9_gram179_run8_eq : (box17503_9_gram179_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a8)) = box17503_9_gram179_run8 := by decide +kernel

private def box17503_9_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram179_run8.bind (run row17503Orientation.signs 4 0x21a772969276a285))).map Grid.toRows)
private def box17503_9_gram179_run16 : Option (Grid 11) := box17503_9_gram179_run16Rows.map Grid.ofRows
private theorem box17503_9_gram179_run16_eq : (box17503_9_gram179_run8.bind (run row17503Orientation.signs 4 0x21a772969276a285)) = box17503_9_gram179_run16 := by decide +kernel

private theorem box17503_9_gram179_run : box17503_9_gram178_left.bind (run row17503Orientation.signs 20 0x21a772969276a28597a192a182a172a1a2512180215051a850a851879184518387a184a1a0818031) = box17503_9_gram179_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a772969276a28597a192a182a172a1a2512180215051a850a851879184518387a184a1a0818031 box17503_9_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772969276a28597a192a182a172a1a2512180215051a8 box17503_9_gram179_run8_eq (box17503_9_gram179_run16_eq))

def box17503_9_gram179 : Tree 11 := .close 20 0x21a772969276a28597a192a182a172a1a2512180215051a850a851879184518387a184a1a0818031
private theorem box17503_9_gram179_checked : box17503_9_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram179_run (by decide +kernel)

private def box17503_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram178_right.bind (run row17503Orientation.signs 8 0x715275a1218051a8729697a192a1a25121a0a980512051a850a89184718387a190a1a0818031))).map Grid.toRows)
private def box17503_9_gram180_run0 : Option (Grid 11) := box17503_9_gram180_run0Rows.map Grid.ofRows
private theorem box17503_9_gram180_run0_eq : (box17503_9_gram178_right.bind (run row17503Orientation.signs 8 0x715275a1218051a8729697a192a1a25121a0a980512051a850a89184718387a190a1a0818031)) = box17503_9_gram180_run0 := by decide +kernel

private def box17503_9_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram180_run0.bind (run row17503Orientation.signs 8 0x715275a1218051a8729697a192a1a25121a0a9805120))).map Grid.toRows)
private def box17503_9_gram180_run8 : Option (Grid 11) := box17503_9_gram180_run8Rows.map Grid.ofRows
private theorem box17503_9_gram180_run8_eq : (box17503_9_gram180_run0.bind (run row17503Orientation.signs 8 0x715275a1218051a8729697a192a1a25121a0a9805120)) = box17503_9_gram180_run8 := by decide +kernel

private def box17503_9_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram180_run8.bind (run row17503Orientation.signs 3 0x715275a12180))).map Grid.toRows)
private def box17503_9_gram180_run16 : Option (Grid 11) := box17503_9_gram180_run16Rows.map Grid.ofRows
private theorem box17503_9_gram180_run16_eq : (box17503_9_gram180_run8.bind (run row17503Orientation.signs 3 0x715275a12180)) = box17503_9_gram180_run16 := by decide +kernel

private theorem box17503_9_gram180_run : box17503_9_gram178_right.bind (run row17503Orientation.signs 19 0x715275a1218051a8729697a192a1a25121a0a980512051a850a89184718387a190a1a0818031) = box17503_9_gram180_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x715275a1218051a8729697a192a1a25121a0a980512051a850a89184718387a190a1a0818031 box17503_9_gram180_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x715275a1218051a8729697a192a1a25121a0a9805120 box17503_9_gram180_run8_eq (box17503_9_gram180_run16_eq))

def box17503_9_gram180 : Tree 11 := .close 19 0x715275a1218051a8729697a192a1a25121a0a980512051a850a89184718387a190a1a0818031
private theorem box17503_9_gram180_checked : box17503_9_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram178_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram180_run (by decide +kernel)

def box17503_9_gram178 : Tree 11 := .split 8 0xa04140314381a94175a853a891a884a1 1 8 (137542440410966) box17503_9_gram179 box17503_9_gram180
private theorem box17503_9_gram178_checked : box17503_9_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram177_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram178_run box17503_9_gram178_left_eq box17503_9_gram178_right_eq box17503_9_gram179_checked box17503_9_gram180_checked

private def box17503_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram177_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a980512050a890839381a081a031918484a1a381))).map Grid.toRows)
private def box17503_9_gram181_run0 : Option (Grid 11) := box17503_9_gram181_run0Rows.map Grid.ofRows
private theorem box17503_9_gram181_run0_eq : (box17503_9_gram177_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a980512050a890839381a081a031918484a1a381)) = box17503_9_gram181_run0 := by decide +kernel

private def box17503_9_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram181_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a9805120))).map Grid.toRows)
private def box17503_9_gram181_run8 : Option (Grid 11) := box17503_9_gram181_run8Rows.map Grid.ofRows
private theorem box17503_9_gram181_run8_eq : (box17503_9_gram181_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a9805120)) = box17503_9_gram181_run8 := by decide +kernel

private def box17503_9_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram181_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a251))).map Grid.toRows)
private def box17503_9_gram181_run16 : Option (Grid 11) := box17503_9_gram181_run16Rows.map Grid.ofRows
private theorem box17503_9_gram181_run16_eq : (box17503_9_gram181_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a251)) = box17503_9_gram181_run16 := by decide +kernel

private def box17503_9_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram181_run16.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592a172a1))).map Grid.toRows)
private def box17503_9_gram181_run24 : Option (Grid 11) := box17503_9_gram181_run24Rows.map Grid.ofRows
private theorem box17503_9_gram181_run24_eq : (box17503_9_gram181_run16.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592a172a1)) = box17503_9_gram181_run24 := by decide +kernel

private theorem box17503_9_gram181_run : box17503_9_gram177_right.bind (run row17503Orientation.signs 31 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a980512050a890839381a081a031918484a1a381) = box17503_9_gram181_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a980512050a890839381a081a031918484a1a381 box17503_9_gram181_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a9805120 box17503_9_gram181_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a251 box17503_9_gram181_run16_eq (box17503_9_gram181_run24_eq)))

def box17503_9_gram181 : Tree 11 := .close 31 0x21a921a772969276a28592a172a182a02130321032a882a5a28582a0a25121a0a25121a0a25151a897a1a980512050a890839381a081a031918484a1a381
private theorem box17503_9_gram181_checked : box17503_9_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram181_run (by decide +kernel)

def box17503_9_gram177 : Tree 11 := .split 3 0xa38590839381 8 10 (-160793880264100) box17503_9_gram178 box17503_9_gram181
private theorem box17503_9_gram177_checked : box17503_9_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram176_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram177_run box17503_9_gram177_left_eq box17503_9_gram177_right_eq box17503_9_gram178_checked box17503_9_gram181_checked

private def box17503_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram176_right.bind (run row17503Orientation.signs 4 0x9083938191a891a4))).map Grid.toRows)
private def box17503_9_gram182_run0 : Option (Grid 11) := box17503_9_gram182_run0Rows.map Grid.ofRows
private theorem box17503_9_gram182_run0_eq : (box17503_9_gram176_right.bind (run row17503Orientation.signs 4 0x9083938191a891a4)) = box17503_9_gram182_run0 := by decide +kernel

private theorem box17503_9_gram182_run : box17503_9_gram176_right.bind (run row17503Orientation.signs 4 0x9083938191a891a4) = box17503_9_gram182_run0 :=
  box17503_9_gram182_run0_eq

private def box17503_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram182_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram182_left : Option (Grid 11) := box17503_9_gram182_leftRows.map Grid.ofRows
private theorem box17503_9_gram182_left_eq : splitChild? row17503Orientation.signs box17503_9_gram182_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram182_left := by decide +kernel

private def box17503_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram182_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram182_right : Option (Grid 11) := box17503_9_gram182_rightRows.map Grid.ofRows
private theorem box17503_9_gram182_right_eq : splitChild? row17503Orientation.signs box17503_9_gram182_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram182_right := by decide +kernel

private def box17503_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram182_left.bind (run row17503Orientation.signs 8 0xa0414031a38590a14381a94153a891a884a1a081))).map Grid.toRows)
private def box17503_9_gram183_run0 : Option (Grid 11) := box17503_9_gram183_run0Rows.map Grid.ofRows
private theorem box17503_9_gram183_run0_eq : (box17503_9_gram182_left.bind (run row17503Orientation.signs 8 0xa0414031a38590a14381a94153a891a884a1a081)) = box17503_9_gram183_run0 := by decide +kernel

private def box17503_9_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram183_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_9_gram183_run8 : Option (Grid 11) := box17503_9_gram183_run8Rows.map Grid.ofRows
private theorem box17503_9_gram183_run8_eq : (box17503_9_gram183_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_9_gram183_run8 := by decide +kernel

private theorem box17503_9_gram183_run : box17503_9_gram182_left.bind (run row17503Orientation.signs 10 0xa0414031a38590a14381a94153a891a884a1a081) = box17503_9_gram183_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0414031a38590a14381a94153a891a884a1a081 box17503_9_gram183_run0_eq (box17503_9_gram183_run8_eq)

private def box17503_9_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram183_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram183_left : Option (Grid 11) := box17503_9_gram183_leftRows.map Grid.ofRows
private theorem box17503_9_gram183_left_eq : splitChild? row17503Orientation.signs box17503_9_gram183_run8 0 0 1 8 (137542440410966) false = box17503_9_gram183_left := by decide +kernel

private def box17503_9_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram183_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram183_right : Option (Grid 11) := box17503_9_gram183_rightRows.map Grid.ofRows
private theorem box17503_9_gram183_right_eq : splitChild? row17503Orientation.signs box17503_9_gram183_run8 0 0 1 8 (137542440410966) true = box17503_9_gram183_right := by decide +kernel

private def box17503_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram183_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251218051a8518397a121a053a8718387a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram184_run0 : Option (Grid 11) := box17503_9_gram184_run0Rows.map Grid.ofRows
private theorem box17503_9_gram184_run0_eq : (box17503_9_gram183_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251218051a8518397a121a053a8718387a1a381a0818031)) = box17503_9_gram184_run0 := by decide +kernel

private def box17503_9_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram184_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251218051a85183))).map Grid.toRows)
private def box17503_9_gram184_run8 : Option (Grid 11) := box17503_9_gram184_run8Rows.map Grid.ofRows
private theorem box17503_9_gram184_run8_eq : (box17503_9_gram184_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a172a1a251218051a85183)) = box17503_9_gram184_run8 := by decide +kernel

private def box17503_9_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram184_run8.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_9_gram184_run16 : Option (Grid 11) := box17503_9_gram184_run16Rows.map Grid.ofRows
private theorem box17503_9_gram184_run16_eq : (box17503_9_gram184_run8.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_9_gram184_run16 := by decide +kernel

private theorem box17503_9_gram184_run : box17503_9_gram183_left.bind (run row17503Orientation.signs 18 0x21a921a77296927692a172a1a251218051a8518397a121a053a8718387a1a381a0818031) = box17503_9_gram184_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a921a77296927692a172a1a251218051a8518397a121a053a8718387a1a381a0818031 box17503_9_gram184_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a77296927692a172a1a251218051a85183 box17503_9_gram184_run8_eq (box17503_9_gram184_run16_eq))

def box17503_9_gram184 : Tree 11 := .close 18 0x21a921a77296927692a172a1a251218051a8518397a121a053a8718387a1a381a0818031
private theorem box17503_9_gram184_checked : box17503_9_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram183_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram184_run (by decide +kernel)

private def box17503_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram183_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031))).map Grid.toRows)
private def box17503_9_gram185_run0 : Option (Grid 11) := box17503_9_gram185_run0Rows.map Grid.ofRows
private theorem box17503_9_gram185_run0_eq : (box17503_9_gram183_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031)) = box17503_9_gram185_run0 := by decide +kernel

private def box17503_9_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram185_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a1))).map Grid.toRows)
private def box17503_9_gram185_run8 : Option (Grid 11) := box17503_9_gram185_run8Rows.map Grid.ofRows
private theorem box17503_9_gram185_run8_eq : (box17503_9_gram185_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271823121803210729697a1)) = box17503_9_gram185_run8 := by decide +kernel

private def box17503_9_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram185_run8.bind (run row17503Orientation.signs 4 0x21a72187729682a5))).map Grid.toRows)
private def box17503_9_gram185_run16 : Option (Grid 11) := box17503_9_gram185_run16Rows.map Grid.ofRows
private theorem box17503_9_gram185_run16_eq : (box17503_9_gram185_run8.bind (run row17503Orientation.signs 4 0x21a72187729682a5)) = box17503_9_gram185_run16 := by decide +kernel

private theorem box17503_9_gram185_run : box17503_9_gram183_right.bind (run row17503Orientation.signs 20 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031) = box17503_9_gram185_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031 box17503_9_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72187729682a5a28592a1a271823121803210729697a1 box17503_9_gram185_run8_eq (box17503_9_gram185_run16_eq))

def box17503_9_gram185 : Tree 11 := .close 20 0x21a72187729682a5a28592a1a271823121803210729697a192a121a0a980718387a1a08190818031
private theorem box17503_9_gram185_checked : box17503_9_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram185_run (by decide +kernel)

def box17503_9_gram183 : Tree 11 := .split 10 0xa0414031a38590a14381a94153a891a884a1a081 1 8 (137542440410966) box17503_9_gram184 box17503_9_gram185
private theorem box17503_9_gram183_checked : box17503_9_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram182_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram183_run box17503_9_gram183_left_eq box17503_9_gram183_right_eq box17503_9_gram184_checked box17503_9_gram185_checked

private def box17503_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram182_right.bind (run row17503Orientation.signs 8 0xa385a285a041403153a8438182a584a1a381))).map Grid.toRows)
private def box17503_9_gram186_run0 : Option (Grid 11) := box17503_9_gram186_run0Rows.map Grid.ofRows
private theorem box17503_9_gram186_run0_eq : (box17503_9_gram182_right.bind (run row17503Orientation.signs 8 0xa385a285a041403153a8438182a584a1a381)) = box17503_9_gram186_run0 := by decide +kernel

private def box17503_9_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram186_run0.bind (run row17503Orientation.signs 1 0xa385))).map Grid.toRows)
private def box17503_9_gram186_run8 : Option (Grid 11) := box17503_9_gram186_run8Rows.map Grid.ofRows
private theorem box17503_9_gram186_run8_eq : (box17503_9_gram186_run0.bind (run row17503Orientation.signs 1 0xa385)) = box17503_9_gram186_run8 := by decide +kernel

private theorem box17503_9_gram186_run : box17503_9_gram182_right.bind (run row17503Orientation.signs 9 0xa385a285a041403153a8438182a584a1a381) = box17503_9_gram186_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa385a285a041403153a8438182a584a1a381 box17503_9_gram186_run0_eq (box17503_9_gram186_run8_eq)

private def box17503_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram186_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram186_left : Option (Grid 11) := box17503_9_gram186_leftRows.map Grid.ofRows
private theorem box17503_9_gram186_left_eq : splitChild? row17503Orientation.signs box17503_9_gram186_run8 0 0 1 8 (137542440410966) false = box17503_9_gram186_left := by decide +kernel

private def box17503_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram186_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram186_right : Option (Grid 11) := box17503_9_gram186_rightRows.map Grid.ofRows
private theorem box17503_9_gram186_right_eq : splitChild? row17503Orientation.signs box17503_9_gram186_run8 0 0 1 8 (137542440410966) true = box17503_9_gram186_right := by decide +kernel

private def box17503_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram186_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031))).map Grid.toRows)
private def box17503_9_gram187_run0 : Option (Grid 11) := box17503_9_gram187_run0Rows.map Grid.ofRows
private theorem box17503_9_gram187_run0_eq : (box17503_9_gram186_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031)) = box17503_9_gram187_run0 := by decide +kernel

private def box17503_9_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram187_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a8))).map Grid.toRows)
private def box17503_9_gram187_run8 : Option (Grid 11) := box17503_9_gram187_run8Rows.map Grid.ofRows
private theorem box17503_9_gram187_run8_eq : (box17503_9_gram187_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a8)) = box17503_9_gram187_run8 := by decide +kernel

private def box17503_9_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram187_run8.bind (run row17503Orientation.signs 6 0x21a921a772969276a28597a1))).map Grid.toRows)
private def box17503_9_gram187_run16 : Option (Grid 11) := box17503_9_gram187_run16Rows.map Grid.ofRows
private theorem box17503_9_gram187_run16_eq : (box17503_9_gram187_run8.bind (run row17503Orientation.signs 6 0x21a921a772969276a28597a1)) = box17503_9_gram187_run16 := by decide +kernel

private theorem box17503_9_gram187_run : box17503_9_gram186_left.bind (run row17503Orientation.signs 22 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031) = box17503_9_gram187_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031 box17503_9_gram187_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a8 box17503_9_gram187_run8_eq (box17503_9_gram187_run16_eq))

def box17503_9_gram187 : Tree 11 := .close 22 0x21a921a772969276a28597a192a172a1a25182a0a9802180215051a850a89184518384a190a1a981a0818031
private theorem box17503_9_gram187_checked : box17503_9_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram186_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram187_run (by decide +kernel)

private def box17503_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram186_right.bind (run row17503Orientation.signs 8 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1a08191847183a08387a1a981a3818031))).map Grid.toRows)
private def box17503_9_gram188_run0 : Option (Grid 11) := box17503_9_gram188_run0Rows.map Grid.ofRows
private theorem box17503_9_gram188_run0_eq : (box17503_9_gram186_right.bind (run row17503Orientation.signs 8 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1a08191847183a08387a1a981a3818031)) = box17503_9_gram188_run0 := by decide +kernel

private def box17503_9_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram188_run0.bind (run row17503Orientation.signs 8 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1))).map Grid.toRows)
private def box17503_9_gram188_run8 : Option (Grid 11) := box17503_9_gram188_run8Rows.map Grid.ofRows
private theorem box17503_9_gram188_run8_eq : (box17503_9_gram188_run0.bind (run row17503Orientation.signs 8 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1)) = box17503_9_gram188_run8 := by decide +kernel

private def box17503_9_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram188_run8.bind (run row17503Orientation.signs 8 0x21a77296a2857183875375a192a182312130321032a8))).map Grid.toRows)
private def box17503_9_gram188_run16 : Option (Grid 11) := box17503_9_gram188_run16Rows.map Grid.ofRows
private theorem box17503_9_gram188_run16_eq : (box17503_9_gram188_run8.bind (run row17503Orientation.signs 8 0x21a77296a2857183875375a192a182312130321032a8)) = box17503_9_gram188_run16 := by decide +kernel

private def box17503_9_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram188_run16.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_9_gram188_run24 : Option (Grid 11) := box17503_9_gram188_run24Rows.map Grid.ofRows
private theorem box17503_9_gram188_run24_eq : (box17503_9_gram188_run16.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_9_gram188_run24 := by decide +kernel

private theorem box17503_9_gram188_run : box17503_9_gram186_right.bind (run row17503Orientation.signs 27 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1a08191847183a08387a1a981a3818031) = box17503_9_gram188_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1a08191847183a08387a1a981a3818031 box17503_9_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1 box17503_9_gram188_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a2857183875375a192a182312130321032a8 box17503_9_gram188_run16_eq (box17503_9_gram188_run24_eq)))

def box17503_9_gram188 : Tree 11 := .close 27 0x21a77296a2857183875375a192a182312130321032a851a882a5a28582a021a0512050a897a1a08191847183a08387a1a981a3818031
private theorem box17503_9_gram188_checked : box17503_9_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram186_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram188_run (by decide +kernel)

def box17503_9_gram186 : Tree 11 := .split 9 0xa385a285a041403153a8438182a584a1a381 1 8 (137542440410966) box17503_9_gram187 box17503_9_gram188
private theorem box17503_9_gram186_checked : box17503_9_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram182_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram186_run box17503_9_gram186_left_eq box17503_9_gram186_right_eq box17503_9_gram187_checked box17503_9_gram188_checked

def box17503_9_gram182 : Tree 11 := .split 4 0x9083938191a891a4 8 10 (-160793880264100) box17503_9_gram183 box17503_9_gram186
private theorem box17503_9_gram182_checked : box17503_9_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram176_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram182_run box17503_9_gram182_left_eq box17503_9_gram182_right_eq box17503_9_gram183_checked box17503_9_gram186_checked

def box17503_9_gram176 : Tree 11 := .split 1 0x8031 1 10 (85348871611685) box17503_9_gram177 box17503_9_gram182
private theorem box17503_9_gram176_checked : box17503_9_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram176_run box17503_9_gram176_left_eq box17503_9_gram176_right_eq box17503_9_gram177_checked box17503_9_gram182_checked

def box17503_9_gram164 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram165 box17503_9_gram176
private theorem box17503_9_gram164_checked : box17503_9_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram146_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram164_run box17503_9_gram164_left_eq box17503_9_gram164_right_eq box17503_9_gram165_checked box17503_9_gram176_checked

def box17503_9_gram146 : Tree 11 := .split 0 0x0 8 10 (-173368048372835) box17503_9_gram147 box17503_9_gram164
theorem box17503_9_gram146_checked : box17503_9_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram146_run box17503_9_gram146_left_eq box17503_9_gram146_right_eq box17503_9_gram147_checked box17503_9_gram164_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
