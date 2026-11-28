module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram145_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_28_gram146_run0 : Option (Grid 12) := box30328_28_gram146_run0Rows.map Grid.ofRows
private theorem box30328_28_gram146_run0_eq : (box30328_28_gram145_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_28_gram146_run0 := by decide +kernel

private theorem box30328_28_gram146_run : box30328_28_gram145_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_28_gram146_run0 :=
  box30328_28_gram146_run0_eq

private def box30328_28_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram146_run0 0 0 0 5 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram146_left : Option (Grid 12) := box30328_28_gram146_leftRows.map Grid.ofRows
private theorem box30328_28_gram146_left_eq : splitChild? row30328Orientation.signs box30328_28_gram146_run0 0 0 0 5 (96415740332583) false = box30328_28_gram146_left := by decide +kernel

private def box30328_28_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram146_run0 0 0 0 5 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram146_right : Option (Grid 12) := box30328_28_gram146_rightRows.map Grid.ofRows
private theorem box30328_28_gram146_right_eq : splitChild? row30328Orientation.signs box30328_28_gram146_run0 0 0 0 5 (96415740332583) true = box30328_28_gram146_right := by decide +kernel

private def box30328_28_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram146_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram147_run0 : Option (Grid 12) := box30328_28_gram147_run0Rows.map Grid.ofRows
private theorem box30328_28_gram147_run0_eq : (box30328_28_gram146_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram147_run0 := by decide +kernel

private theorem box30328_28_gram147_run : box30328_28_gram146_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram147_run0 :=
  box30328_28_gram147_run0_eq

private def box30328_28_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram147_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram147_left : Option (Grid 12) := box30328_28_gram147_leftRows.map Grid.ofRows
private theorem box30328_28_gram147_left_eq : splitChild? row30328Orientation.signs box30328_28_gram147_run0 0 0 0 7 (141507325715165) false = box30328_28_gram147_left := by decide +kernel

private def box30328_28_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram147_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram147_right : Option (Grid 12) := box30328_28_gram147_rightRows.map Grid.ofRows
private theorem box30328_28_gram147_right_eq : splitChild? row30328Orientation.signs box30328_28_gram147_run0 0 0 0 7 (141507325715165) true = box30328_28_gram147_right := by decide +kernel

private def box30328_28_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram147_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_28_gram148_run0 : Option (Grid 12) := box30328_28_gram148_run0Rows.map Grid.ofRows
private theorem box30328_28_gram148_run0_eq : (box30328_28_gram147_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_28_gram148_run0 := by decide +kernel

private theorem box30328_28_gram148_run : box30328_28_gram147_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_28_gram148_run0 :=
  box30328_28_gram148_run0_eq

private def box30328_28_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram148_run0 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram148_left : Option (Grid 12) := box30328_28_gram148_leftRows.map Grid.ofRows
private theorem box30328_28_gram148_left_eq : splitChild? row30328Orientation.signs box30328_28_gram148_run0 0 0 5 7 (-189036698875532) false = box30328_28_gram148_left := by decide +kernel

private def box30328_28_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram148_run0 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram148_right : Option (Grid 12) := box30328_28_gram148_rightRows.map Grid.ofRows
private theorem box30328_28_gram148_right_eq : splitChild? row30328Orientation.signs box30328_28_gram148_run0 0 0 5 7 (-189036698875532) true = box30328_28_gram148_right := by decide +kernel

private def box30328_28_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram148_left.bind (run row30328Orientation.signs 32 0x60736072706272607630632060736072762063206073637232a063b8a372a07286b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram149_run0 : Option (Grid 12) := box30328_28_gram149_run0Rows.map Grid.ofRows
private theorem box30328_28_gram149_run0_eq : (box30328_28_gram148_left.bind (run row30328Orientation.signs 32 0x60736072706272607630632060736072762063206073637232a063b8a372a07286b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75)) = box30328_28_gram149_run0 := by decide +kernel

private def box30328_28_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram149_run0.bind (run row30328Orientation.signs 13 0x60736072706272607630632060736072762063206073637232a0))).map Grid.toRows)
private def box30328_28_gram149_run32 : Option (Grid 12) := box30328_28_gram149_run32Rows.map Grid.ofRows
private theorem box30328_28_gram149_run32_eq : (box30328_28_gram149_run0.bind (run row30328Orientation.signs 13 0x60736072706272607630632060736072762063206073637232a0)) = box30328_28_gram149_run32 := by decide +kernel

private theorem box30328_28_gram149_run : box30328_28_gram148_left.bind (run row30328Orientation.signs 45 0x60736072706272607630632060736072762063206073637232a063b8a372a07286b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75) = box30328_28_gram149_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x60736072706272607630632060736072762063206073637232a063b8a372a07286b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75 box30328_28_gram149_run0_eq (box30328_28_gram149_run32_eq)

def box30328_28_gram149 : Tree 12 := .close 45 0x60736072706272607630632060736072762063206073637232a063b8a372a07286b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75
private theorem box30328_28_gram149_checked : box30328_28_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram149_run (by decide +kernel)

private def box30328_28_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram148_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75))).map Grid.toRows)
private def box30328_28_gram150_run0 : Option (Grid 12) := box30328_28_gram150_run0Rows.map Grid.ofRows
private theorem box30328_28_gram150_run0_eq : (box30328_28_gram148_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75)) = box30328_28_gram150_run0 := by decide +kernel

private theorem box30328_28_gram150_run : box30328_28_gram148_right.bind (run row30328Orientation.signs 5 0xb3a7a372b2a7b2a5ba75) = box30328_28_gram150_run0 :=
  box30328_28_gram150_run0_eq

private def box30328_28_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram150_run0 0 0 0 5 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram150_left : Option (Grid 12) := box30328_28_gram150_leftRows.map Grid.ofRows
private theorem box30328_28_gram150_left_eq : splitChild? row30328Orientation.signs box30328_28_gram150_run0 0 0 0 5 (85142843986937) false = box30328_28_gram150_left := by decide +kernel

private def box30328_28_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram150_run0 0 0 0 5 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram150_right : Option (Grid 12) := box30328_28_gram150_rightRows.map Grid.ofRows
private theorem box30328_28_gram150_right_eq : splitChild? row30328Orientation.signs box30328_28_gram150_run0 0 0 0 5 (85142843986937) true = box30328_28_gram150_right := by decide +kernel

private def box30328_28_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram150_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram151_run0 : Option (Grid 12) := box30328_28_gram151_run0Rows.map Grid.ofRows
private theorem box30328_28_gram151_run0_eq : (box30328_28_gram150_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram151_run0 := by decide +kernel

private theorem box30328_28_gram151_run : box30328_28_gram150_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram151_run0 :=
  box30328_28_gram151_run0_eq

private def box30328_28_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram151_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram151_left : Option (Grid 12) := box30328_28_gram151_leftRows.map Grid.ofRows
private theorem box30328_28_gram151_left_eq : splitChild? row30328Orientation.signs box30328_28_gram151_run0 0 0 0 7 (130234429369519) false = box30328_28_gram151_left := by decide +kernel

private def box30328_28_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram151_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram151_right : Option (Grid 12) := box30328_28_gram151_rightRows.map Grid.ofRows
private theorem box30328_28_gram151_right_eq : splitChild? row30328Orientation.signs box30328_28_gram151_run0 0 0 0 7 (130234429369519) true = box30328_28_gram151_right := by decide +kernel

private def box30328_28_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram151_left.bind (run row30328Orientation.signs 8 0xb075b073b3a0b0a5a075b073a0727250))).map Grid.toRows)
private def box30328_28_gram152_run0 : Option (Grid 12) := box30328_28_gram152_run0Rows.map Grid.ofRows
private theorem box30328_28_gram152_run0_eq : (box30328_28_gram151_left.bind (run row30328Orientation.signs 8 0xb075b073b3a0b0a5a075b073a0727250)) = box30328_28_gram152_run0 := by decide +kernel

private theorem box30328_28_gram152_run : box30328_28_gram151_left.bind (run row30328Orientation.signs 8 0xb075b073b3a0b0a5a075b073a0727250) = box30328_28_gram152_run0 :=
  box30328_28_gram152_run0_eq

def box30328_28_gram152 : Tree 12 := .close 8 0xb075b073b3a0b0a5a075b073a0727250
private theorem box30328_28_gram152_checked : box30328_28_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram152_run (by decide +kernel)

private def box30328_28_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram151_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07272507230))).map Grid.toRows)
private def box30328_28_gram153_run0 : Option (Grid 12) := box30328_28_gram153_run0Rows.map Grid.ofRows
private theorem box30328_28_gram153_run0_eq : (box30328_28_gram151_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07272507230)) = box30328_28_gram153_run0 := by decide +kernel

private theorem box30328_28_gram153_run : box30328_28_gram151_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07272507230) = box30328_28_gram153_run0 :=
  box30328_28_gram153_run0_eq

def box30328_28_gram153 : Tree 12 := .close 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07272507230
private theorem box30328_28_gram153_checked : box30328_28_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram153_run (by decide +kernel)

def box30328_28_gram151 : Tree 12 := .split 1 0x2150 0 7 (130234429369519) box30328_28_gram152 box30328_28_gram153
private theorem box30328_28_gram151_checked : box30328_28_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram151_run box30328_28_gram151_left_eq box30328_28_gram151_right_eq box30328_28_gram152_checked box30328_28_gram153_checked

private def box30328_28_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram150_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_28_gram154_run0 : Option (Grid 12) := box30328_28_gram154_run0Rows.map Grid.ofRows
private theorem box30328_28_gram154_run0_eq : (box30328_28_gram150_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_28_gram154_run0 := by decide +kernel

private theorem box30328_28_gram154_run : box30328_28_gram150_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_28_gram154_run0 :=
  box30328_28_gram154_run0_eq

private def box30328_28_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram154_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram154_left : Option (Grid 12) := box30328_28_gram154_leftRows.map Grid.ofRows
private theorem box30328_28_gram154_left_eq : splitChild? row30328Orientation.signs box30328_28_gram154_run0 0 0 0 7 (130234429369519) false = box30328_28_gram154_left := by decide +kernel

private def box30328_28_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram154_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram154_right : Option (Grid 12) := box30328_28_gram154_rightRows.map Grid.ofRows
private theorem box30328_28_gram154_right_eq : splitChild? row30328Orientation.signs box30328_28_gram154_run0 0 0 0 7 (130234429369519) true = box30328_28_gram154_right := by decide +kernel

private def box30328_28_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram154_left.bind (run row30328Orientation.signs 32 0x87628732863276328230321063b8827672b587658053873286b06370b2503150873053203120b310321053b731b782b680b6b073865380536072b052605265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a032a08650a12071203120b0736572a372a072607232707250))).map Grid.toRows)
private def box30328_28_gram155_run0 : Option (Grid 12) := box30328_28_gram155_run0Rows.map Grid.ofRows
private theorem box30328_28_gram155_run0_eq : (box30328_28_gram154_left.bind (run row30328Orientation.signs 32 0x87628732863276328230321063b8827672b587658053873286b06370b2503150873053203120b310321053b731b782b680b6b073865380536072b052605265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a032a08650a12071203120b0736572a372a072607232707250)) = box30328_28_gram155_run0 := by decide +kernel

private def box30328_28_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram155_run0.bind (run row30328Orientation.signs 30 0x87628732863276328230321063b8827672b587658053873286b06370b2503150873053203120b310321053b731b782b680b6b073865380536072b052))).map Grid.toRows)
private def box30328_28_gram155_run32 : Option (Grid 12) := box30328_28_gram155_run32Rows.map Grid.ofRows
private theorem box30328_28_gram155_run32_eq : (box30328_28_gram155_run0.bind (run row30328Orientation.signs 30 0x87628732863276328230321063b8827672b587658053873286b06370b2503150873053203120b310321053b731b782b680b6b073865380536072b052)) = box30328_28_gram155_run32 := by decide +kernel

private theorem box30328_28_gram155_run : box30328_28_gram154_left.bind (run row30328Orientation.signs 62 0x87628732863276328230321063b8827672b587658053873286b06370b2503150873053203120b310321053b731b782b680b6b073865380536072b052605265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a032a08650a12071203120b0736572a372a072607232707250) = box30328_28_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x87628732863276328230321063b8827672b587658053873286b06370b2503150873053203120b310321053b731b782b680b6b073865380536072b052605265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a032a08650a12071203120b0736572a372a072607232707250 box30328_28_gram155_run0_eq (box30328_28_gram155_run32_eq)

def box30328_28_gram155 : Tree 12 := .close 62 0x87628732863276328230321063b8827672b587658053873286b06370b2503150873053203120b310321053b731b782b680b6b073865380536072b052605265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a032a08650a12071203120b0736572a372a072607232707250
private theorem box30328_28_gram155_checked : box30328_28_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram155_run (by decide +kernel)

private def box30328_28_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram154_right.bind (run row30328Orientation.signs 32 0x762060b880b68653805365726072b052605265b072a08650b2505320b210321053b731b771a5b073b3a0a12071203120b2a7b073a073b3a2a372a0726072327072507230))).map Grid.toRows)
private def box30328_28_gram156_run0 : Option (Grid 12) := box30328_28_gram156_run0Rows.map Grid.ofRows
private theorem box30328_28_gram156_run0_eq : (box30328_28_gram154_right.bind (run row30328Orientation.signs 32 0x762060b880b68653805365726072b052605265b072a08650b2505320b210321053b731b771a5b073b3a0a12071203120b2a7b073a073b3a2a372a0726072327072507230)) = box30328_28_gram156_run0 := by decide +kernel

private def box30328_28_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram156_run0.bind (run row30328Orientation.signs 2 0x762060b8))).map Grid.toRows)
private def box30328_28_gram156_run32 : Option (Grid 12) := box30328_28_gram156_run32Rows.map Grid.ofRows
private theorem box30328_28_gram156_run32_eq : (box30328_28_gram156_run0.bind (run row30328Orientation.signs 2 0x762060b8)) = box30328_28_gram156_run32 := by decide +kernel

private theorem box30328_28_gram156_run : box30328_28_gram154_right.bind (run row30328Orientation.signs 34 0x762060b880b68653805365726072b052605265b072a08650b2505320b210321053b731b771a5b073b3a0a12071203120b2a7b073a073b3a2a372a0726072327072507230) = box30328_28_gram156_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x762060b880b68653805365726072b052605265b072a08650b2505320b210321053b731b771a5b073b3a0a12071203120b2a7b073a073b3a2a372a0726072327072507230 box30328_28_gram156_run0_eq (box30328_28_gram156_run32_eq)

def box30328_28_gram156 : Tree 12 := .close 34 0x762060b880b68653805365726072b052605265b072a08650b2505320b210321053b731b771a5b073b3a0a12071203120b2a7b073a073b3a2a372a0726072327072507230
private theorem box30328_28_gram156_checked : box30328_28_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram156_run (by decide +kernel)

def box30328_28_gram154 : Tree 12 := .split 2 0xb0522150 0 7 (130234429369519) box30328_28_gram155 box30328_28_gram156
private theorem box30328_28_gram154_checked : box30328_28_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram154_run box30328_28_gram154_left_eq box30328_28_gram154_right_eq box30328_28_gram155_checked box30328_28_gram156_checked

def box30328_28_gram150 : Tree 12 := .split 5 0xb3a7a372b2a7b2a5ba75 0 5 (85142843986937) box30328_28_gram151 box30328_28_gram154
private theorem box30328_28_gram150_checked : box30328_28_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram148_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram150_run box30328_28_gram150_left_eq box30328_28_gram150_right_eq box30328_28_gram151_checked box30328_28_gram154_checked

def box30328_28_gram148 : Tree 12 := .split 2 0x63723270 5 7 (-189036698875532) box30328_28_gram149 box30328_28_gram150
private theorem box30328_28_gram148_checked : box30328_28_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram147_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram148_run box30328_28_gram148_left_eq box30328_28_gram148_right_eq box30328_28_gram149_checked box30328_28_gram150_checked

private def box30328_28_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram147_right.bind (run row30328Orientation.signs 32 0x63203276607363707260762063b86073b3a086506520632080b66073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a0738073ba726572a372a07232707230))).map Grid.toRows)
private def box30328_28_gram157_run0 : Option (Grid 12) := box30328_28_gram157_run0Rows.map Grid.ofRows
private theorem box30328_28_gram157_run0_eq : (box30328_28_gram147_right.bind (run row30328Orientation.signs 32 0x63203276607363707260762063b86073b3a086506520632080b66073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a0738073ba726572a372a07232707230)) = box30328_28_gram157_run0 := by decide +kernel

private def box30328_28_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram157_run0.bind (run row30328Orientation.signs 2 0x63203276))).map Grid.toRows)
private def box30328_28_gram157_run32 : Option (Grid 12) := box30328_28_gram157_run32Rows.map Grid.ofRows
private theorem box30328_28_gram157_run32_eq : (box30328_28_gram157_run0.bind (run row30328Orientation.signs 2 0x63203276)) = box30328_28_gram157_run32 := by decide +kernel

private theorem box30328_28_gram157_run : box30328_28_gram147_right.bind (run row30328Orientation.signs 34 0x63203276607363707260762063b86073b3a086506520632080b66073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a0738073ba726572a372a07232707230) = box30328_28_gram157_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63203276607363707260762063b86073b3a086506520632080b66073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a0738073ba726572a372a07232707230 box30328_28_gram157_run0_eq (box30328_28_gram157_run32_eq)

def box30328_28_gram157 : Tree 12 := .close 34 0x63203276607363707260762063b86073b3a086506520632080b66073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a0738073ba726572a372a07232707230
private theorem box30328_28_gram157_checked : box30328_28_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram157_run (by decide +kernel)

def box30328_28_gram147 : Tree 12 := .split 1 0x2150 0 7 (141507325715165) box30328_28_gram148 box30328_28_gram157
private theorem box30328_28_gram147_checked : box30328_28_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram146_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram147_run box30328_28_gram147_left_eq box30328_28_gram147_right_eq box30328_28_gram148_checked box30328_28_gram157_checked

private def box30328_28_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram146_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram158_run0 : Option (Grid 12) := box30328_28_gram158_run0Rows.map Grid.ofRows
private theorem box30328_28_gram158_run0_eq : (box30328_28_gram146_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram158_run0 := by decide +kernel

private theorem box30328_28_gram158_run : box30328_28_gram146_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram158_run0 :=
  box30328_28_gram158_run0_eq

private def box30328_28_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram158_run0 0 0 0 7 (141507325715165) false).map Grid.toRows)
private def box30328_28_gram158_left : Option (Grid 12) := box30328_28_gram158_leftRows.map Grid.ofRows
private theorem box30328_28_gram158_left_eq : splitChild? row30328Orientation.signs box30328_28_gram158_run0 0 0 0 7 (141507325715165) false = box30328_28_gram158_left := by decide +kernel

private def box30328_28_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram158_run0 0 0 0 7 (141507325715165) true).map Grid.toRows)
private def box30328_28_gram158_right : Option (Grid 12) := box30328_28_gram158_rightRows.map Grid.ofRows
private theorem box30328_28_gram158_right_eq : splitChild? row30328Orientation.signs box30328_28_gram158_run0 0 0 0 7 (141507325715165) true = box30328_28_gram158_right := by decide +kernel

private theorem box30328_28_gram159_run : box30328_28_gram158_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram158_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram158_left

private def box30328_28_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram158_left 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram159_left : Option (Grid 12) := box30328_28_gram159_leftRows.map Grid.ofRows
private theorem box30328_28_gram159_left_eq : splitChild? row30328Orientation.signs box30328_28_gram158_left 0 0 5 7 (-189036698875532) false = box30328_28_gram159_left := by decide +kernel

private def box30328_28_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram158_left 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram159_right : Option (Grid 12) := box30328_28_gram159_rightRows.map Grid.ofRows
private theorem box30328_28_gram159_right_eq : splitChild? row30328Orientation.signs box30328_28_gram158_left 0 0 5 7 (-189036698875532) true = box30328_28_gram159_right := by decide +kernel

private def box30328_28_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram159_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b8607386535372637032707630652063b86073865363b872b5865365b0b21063b853b7b0735372b3a032a063708650b073a3726372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250))).map Grid.toRows)
private def box30328_28_gram160_run0 : Option (Grid 12) := box30328_28_gram160_run0Rows.map Grid.ofRows
private theorem box30328_28_gram160_run0_eq : (box30328_28_gram159_left.bind (run row30328Orientation.signs 32 0x207672b5b265607370637630652063b8607386535372637032707630652063b86073865363b872b5865365b0b21063b853b7b0735372b3a032a063708650b073a3726372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250)) = box30328_28_gram160_run0 := by decide +kernel

private def box30328_28_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram160_run0.bind (run row30328Orientation.signs 15 0x207672b5b265607370637630652063b86073865353726370327076306520))).map Grid.toRows)
private def box30328_28_gram160_run32 : Option (Grid 12) := box30328_28_gram160_run32Rows.map Grid.ofRows
private theorem box30328_28_gram160_run32_eq : (box30328_28_gram160_run0.bind (run row30328Orientation.signs 15 0x207672b5b265607370637630652063b86073865353726370327076306520)) = box30328_28_gram160_run32 := by decide +kernel

private theorem box30328_28_gram160_run : box30328_28_gram159_left.bind (run row30328Orientation.signs 47 0x207672b5b265607370637630652063b8607386535372637032707630652063b86073865363b872b5865365b0b21063b853b7b0735372b3a032a063708650b073a3726372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250) = box30328_28_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x207672b5b265607370637630652063b8607386535372637032707630652063b86073865363b872b5865365b0b21063b853b7b0735372b3a032a063708650b073a3726372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250 box30328_28_gram160_run0_eq (box30328_28_gram160_run32_eq)

def box30328_28_gram160 : Tree 12 := .close 47 0x207672b5b265607370637630652063b8607386535372637032707630652063b86073865363b872b5865365b0b21063b853b7b0735372b3a032a063708650b073a3726372a072b05260523270b3a7b2a772b5b2a5ba756572a37232707250
private theorem box30328_28_gram160_checked : box30328_28_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram159_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram160_run (by decide +kernel)

private def box30328_28_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram159_right.bind (run row30328Orientation.signs 8 0xa372a0723270b2a772b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram161_run0 : Option (Grid 12) := box30328_28_gram161_run0Rows.map Grid.ofRows
private theorem box30328_28_gram161_run0_eq : (box30328_28_gram159_right.bind (run row30328Orientation.signs 8 0xa372a0723270b2a772b5b2a5b0a5ba75)) = box30328_28_gram161_run0 := by decide +kernel

private theorem box30328_28_gram161_run : box30328_28_gram159_right.bind (run row30328Orientation.signs 8 0xa372a0723270b2a772b5b2a5b0a5ba75) = box30328_28_gram161_run0 :=
  box30328_28_gram161_run0_eq

private def box30328_28_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram161_run0 0 0 0 5 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram161_left : Option (Grid 12) := box30328_28_gram161_leftRows.map Grid.ofRows
private theorem box30328_28_gram161_left_eq : splitChild? row30328Orientation.signs box30328_28_gram161_run0 0 0 0 5 (107688636678228) false = box30328_28_gram161_left := by decide +kernel

private def box30328_28_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram161_run0 0 0 0 5 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram161_right : Option (Grid 12) := box30328_28_gram161_rightRows.map Grid.ofRows
private theorem box30328_28_gram161_right_eq : splitChild? row30328Orientation.signs box30328_28_gram161_run0 0 0 0 5 (107688636678228) true = box30328_28_gram161_right := by decide +kernel

private def box30328_28_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram161_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150))).map Grid.toRows)
private def box30328_28_gram162_run0 : Option (Grid 12) := box30328_28_gram162_run0Rows.map Grid.ofRows
private theorem box30328_28_gram162_run0_eq : (box30328_28_gram161_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150)) = box30328_28_gram162_run0 := by decide +kernel

private theorem box30328_28_gram162_run : box30328_28_gram161_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150) = box30328_28_gram162_run0 :=
  box30328_28_gram162_run0_eq

private def box30328_28_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram162_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram162_left : Option (Grid 12) := box30328_28_gram162_leftRows.map Grid.ofRows
private theorem box30328_28_gram162_left_eq : splitChild? row30328Orientation.signs box30328_28_gram162_run0 0 0 0 7 (130234429369519) false = box30328_28_gram162_left := by decide +kernel

private def box30328_28_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram162_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram162_right : Option (Grid 12) := box30328_28_gram162_rightRows.map Grid.ofRows
private theorem box30328_28_gram162_right_eq : splitChild? row30328Orientation.signs box30328_28_gram162_run0 0 0 0 7 (130234429369519) true = box30328_28_gram162_right := by decide +kernel

private def box30328_28_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram162_left.bind (run row30328Orientation.signs 32 0x82638253637276325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b0736572a372a0726072b052b3a072a0a12071203120b210b073a372a07232707250))).map Grid.toRows)
private def box30328_28_gram163_run0 : Option (Grid 12) := box30328_28_gram163_run0Rows.map Grid.ofRows
private theorem box30328_28_gram163_run0_eq : (box30328_28_gram162_left.bind (run row30328Orientation.signs 32 0x82638253637276325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b0736572a372a0726072b052b3a072a0a12071203120b210b073a372a07232707250)) = box30328_28_gram163_run0 := by decide +kernel

private def box30328_28_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram163_run0.bind (run row30328Orientation.signs 13 0x82638253637276325320321063b853b782b672b586b0b3708650))).map Grid.toRows)
private def box30328_28_gram163_run32 : Option (Grid 12) := box30328_28_gram163_run32Rows.map Grid.ofRows
private theorem box30328_28_gram163_run32_eq : (box30328_28_gram163_run0.bind (run row30328Orientation.signs 13 0x82638253637276325320321063b853b782b672b586b0b3708650)) = box30328_28_gram163_run32 := by decide +kernel

private theorem box30328_28_gram163_run : box30328_28_gram162_left.bind (run row30328Orientation.signs 45 0x82638253637276325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b0736572a372a0726072b052b3a072a0a12071203120b210b073a372a07232707250) = box30328_28_gram163_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x82638253637276325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b0736572a372a0726072b052b3a072a0a12071203120b210b073a372a07232707250 box30328_28_gram163_run0_eq (box30328_28_gram163_run32_eq)

def box30328_28_gram163 : Tree 12 := .close 45 0x82638253637276325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b0736572a372a0726072b052b3a072a0a12071203120b210b073a372a07232707250
private theorem box30328_28_gram163_checked : box30328_28_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram162_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram163_run (by decide +kernel)

private def box30328_28_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram162_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b0736572b0526052b3a072a08650a12071203120b2a7a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_28_gram164_run0 : Option (Grid 12) := box30328_28_gram164_run0Rows.map Grid.ofRows
private theorem box30328_28_gram164_run0_eq : (box30328_28_gram162_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b0736572b0526052b3a072a08650a12071203120b2a7a07380736572a372a0726072327072507230)) = box30328_28_gram164_run0 := by decide +kernel

private def box30328_28_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram164_run0.bind (run row30328Orientation.signs 5 0x763063b860b880b68653))).map Grid.toRows)
private def box30328_28_gram164_run32 : Option (Grid 12) := box30328_28_gram164_run32Rows.map Grid.ofRows
private theorem box30328_28_gram164_run32_eq : (box30328_28_gram164_run0.bind (run row30328Orientation.signs 5 0x763063b860b880b68653)) = box30328_28_gram164_run32 := by decide +kernel

private theorem box30328_28_gram164_run : box30328_28_gram162_right.bind (run row30328Orientation.signs 37 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b0736572b0526052b3a072a08650a12071203120b2a7a07380736572a372a0726072327072507230) = box30328_28_gram164_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b0736572b0526052b3a072a08650a12071203120b2a7a07380736572a372a0726072327072507230 box30328_28_gram164_run0_eq (box30328_28_gram164_run32_eq)

def box30328_28_gram164 : Tree 12 := .close 37 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b0736572b0526052b3a072a08650a12071203120b2a7a07380736572a372a0726072327072507230
private theorem box30328_28_gram164_checked : box30328_28_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram162_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram164_run (by decide +kernel)

def box30328_28_gram162 : Tree 12 := .split 5 0xb3a0b073b3a0b0522150 0 7 (130234429369519) box30328_28_gram163 box30328_28_gram164
private theorem box30328_28_gram162_checked : box30328_28_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram161_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram162_run box30328_28_gram162_left_eq box30328_28_gram162_right_eq box30328_28_gram163_checked box30328_28_gram164_checked

private def box30328_28_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram161_right.bind (run row30328Orientation.signs 9 0xb073b3a03120a372a072b052327072502150))).map Grid.toRows)
private def box30328_28_gram165_run0 : Option (Grid 12) := box30328_28_gram165_run0Rows.map Grid.ofRows
private theorem box30328_28_gram165_run0_eq : (box30328_28_gram161_right.bind (run row30328Orientation.signs 9 0xb073b3a03120a372a072b052327072502150)) = box30328_28_gram165_run0 := by decide +kernel

private theorem box30328_28_gram165_run : box30328_28_gram161_right.bind (run row30328Orientation.signs 9 0xb073b3a03120a372a072b052327072502150) = box30328_28_gram165_run0 :=
  box30328_28_gram165_run0_eq

private def box30328_28_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram165_run0 0 0 0 7 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram165_left : Option (Grid 12) := box30328_28_gram165_leftRows.map Grid.ofRows
private theorem box30328_28_gram165_left_eq : splitChild? row30328Orientation.signs box30328_28_gram165_run0 0 0 0 7 (130234429369519) false = box30328_28_gram165_left := by decide +kernel

private def box30328_28_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram165_run0 0 0 0 7 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram165_right : Option (Grid 12) := box30328_28_gram165_rightRows.map Grid.ofRows
private theorem box30328_28_gram165_right_eq : splitChild? row30328Orientation.signs box30328_28_gram165_run0 0 0 0 7 (130234429369519) true = box30328_28_gram165_right := by decide +kernel

private def box30328_28_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram165_left.bind (run row30328Orientation.signs 32 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0b370b250a1505320321053b731b772b5b0736072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072a132b3a0327072507120))).map Grid.toRows)
private def box30328_28_gram166_run0 : Option (Grid 12) := box30328_28_gram166_run0Rows.map Grid.ofRows
private theorem box30328_28_gram166_run0_eq : (box30328_28_gram165_left.bind (run row30328Orientation.signs 32 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0b370b250a1505320321053b731b772b5b0736072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072a132b3a0327072507120)) = box30328_28_gram166_run0 := by decide +kernel

private def box30328_28_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram166_run0.bind (run row30328Orientation.signs 32 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0))).map Grid.toRows)
private def box30328_28_gram166_run32 : Option (Grid 12) := box30328_28_gram166_run32Rows.map Grid.ofRows
private theorem box30328_28_gram166_run32_eq : (box30328_28_gram166_run0.bind (run row30328Orientation.signs 32 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0)) = box30328_28_gram166_run32 := by decide +kernel

private def box30328_28_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram166_run32.bind (run row30328Orientation.signs 7 0x8653538263727632853272607620))).map Grid.toRows)
private def box30328_28_gram166_run64 : Option (Grid 12) := box30328_28_gram166_run64Rows.map Grid.ofRows
private theorem box30328_28_gram166_run64_eq : (box30328_28_gram166_run32.bind (run row30328Orientation.signs 7 0x8653538263727632853272607620)) = box30328_28_gram166_run64 := by decide +kernel

private theorem box30328_28_gram166_run : box30328_28_gram165_left.bind (run row30328Orientation.signs 71 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0b370b250a1505320321053b731b772b5b0736072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072a132b3a0327072507120) = box30328_28_gram166_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0b370b250a1505320321053b731b772b5b0736072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072a132b3a0327072507120 box30328_28_gram166_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0 box30328_28_gram166_run32_eq (box30328_28_gram166_run64_eq))

def box30328_28_gram166 : Tree 12 := .close 71 0x86535382637276328532726076206520321063b88276607372638653873231505320321063b882b631a586538253a3726372607265b0865082305320321072b531a5807387536572a372607265b0b370b250a1505320321053b731b772b5b0736072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072a132b3a0327072507120
private theorem box30328_28_gram166_checked : box30328_28_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram165_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram166_run (by decide +kernel)

private def box30328_28_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram165_right.bind (run row30328Orientation.signs 21 0x763063b88653605265b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230))).map Grid.toRows)
private def box30328_28_gram167_run0 : Option (Grid 12) := box30328_28_gram167_run0Rows.map Grid.ofRows
private theorem box30328_28_gram167_run0_eq : (box30328_28_gram165_right.bind (run row30328Orientation.signs 21 0x763063b88653605265b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230)) = box30328_28_gram167_run0 := by decide +kernel

private theorem box30328_28_gram167_run : box30328_28_gram165_right.bind (run row30328Orientation.signs 21 0x763063b88653605265b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230) = box30328_28_gram167_run0 :=
  box30328_28_gram167_run0_eq

def box30328_28_gram167 : Tree 12 := .close 21 0x763063b88653605265b0637063b853b7b0736052b3a086506572a37263725372a0726072327072507230
private theorem box30328_28_gram167_checked : box30328_28_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram165_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram167_run (by decide +kernel)

def box30328_28_gram165 : Tree 12 := .split 9 0xb073b3a03120a372a072b052327072502150 0 7 (130234429369519) box30328_28_gram166 box30328_28_gram167
private theorem box30328_28_gram165_checked : box30328_28_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram161_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram165_run box30328_28_gram165_left_eq box30328_28_gram165_right_eq box30328_28_gram166_checked box30328_28_gram167_checked

def box30328_28_gram161 : Tree 12 := .split 8 0xa372a0723270b2a772b5b2a5b0a5ba75 0 5 (107688636678228) box30328_28_gram162 box30328_28_gram165
private theorem box30328_28_gram161_checked : box30328_28_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram161_run box30328_28_gram161_left_eq box30328_28_gram161_right_eq box30328_28_gram162_checked box30328_28_gram165_checked

def box30328_28_gram159 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram160 box30328_28_gram161
private theorem box30328_28_gram159_checked : box30328_28_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram159_run box30328_28_gram159_left_eq box30328_28_gram159_right_eq box30328_28_gram160_checked box30328_28_gram161_checked

private def box30328_28_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram158_right.bind (run row30328Orientation.signs 23 0x76206073706363b8b3a08650b07360a2b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072507230))).map Grid.toRows)
private def box30328_28_gram168_run0 : Option (Grid 12) := box30328_28_gram168_run0Rows.map Grid.ofRows
private theorem box30328_28_gram168_run0_eq : (box30328_28_gram158_right.bind (run row30328Orientation.signs 23 0x76206073706363b8b3a08650b07360a2b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072507230)) = box30328_28_gram168_run0 := by decide +kernel

private theorem box30328_28_gram168_run : box30328_28_gram158_right.bind (run row30328Orientation.signs 23 0x76206073706363b8b3a08650b07360a2b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072507230) = box30328_28_gram168_run0 :=
  box30328_28_gram168_run0_eq

def box30328_28_gram168 : Tree 12 := .close 23 0x76206073706363b8b3a08650b07360a2b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a072327072507230
private theorem box30328_28_gram168_checked : box30328_28_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram168_run (by decide +kernel)

def box30328_28_gram158 : Tree 12 := .split 1 0x2150 0 7 (141507325715165) box30328_28_gram159 box30328_28_gram168
private theorem box30328_28_gram158_checked : box30328_28_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram158_run box30328_28_gram158_left_eq box30328_28_gram158_right_eq box30328_28_gram159_checked box30328_28_gram168_checked

def box30328_28_gram146 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (96415740332583) box30328_28_gram147 box30328_28_gram158
theorem box30328_28_gram146_checked : box30328_28_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram145_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram146_run box30328_28_gram146_left_eq box30328_28_gram146_right_eq box30328_28_gram147_checked box30328_28_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
