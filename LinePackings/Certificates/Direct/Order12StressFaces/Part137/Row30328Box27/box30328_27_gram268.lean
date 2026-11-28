module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram242_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram268_run0 : Option (Grid 12) := box30328_27_gram268_run0Rows.map Grid.ofRows
private theorem box30328_27_gram268_run0_eq : (box30328_27_gram242_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_27_gram268_run0 := by decide +kernel

private theorem box30328_27_gram268_run : box30328_27_gram242_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_27_gram268_run0 :=
  box30328_27_gram268_run0_eq

private def box30328_27_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram268_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram268_left : Option (Grid 12) := box30328_27_gram268_leftRows.map Grid.ofRows
private theorem box30328_27_gram268_left_eq : splitChild? row30328Orientation.signs box30328_27_gram268_run0 0 0 0 5 (129890654105473) false = box30328_27_gram268_left := by decide +kernel

private def box30328_27_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram268_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram268_right : Option (Grid 12) := box30328_27_gram268_rightRows.map Grid.ofRows
private theorem box30328_27_gram268_right_eq : splitChild? row30328Orientation.signs box30328_27_gram268_run0 0 0 0 5 (129890654105473) true = box30328_27_gram268_right := by decide +kernel

private def box30328_27_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram268_left.bind (run row30328Orientation.signs 32 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210a8b7876565b0317053b731b76072b071b3a07120721072b571a5a372a172a072b052b271b071a05132707210b0a772b571a5a672a172b271a051712072102150))).map Grid.toRows)
private def box30328_27_gram269_run0 : Option (Grid 12) := box30328_27_gram269_run0Rows.map Grid.ofRows
private theorem box30328_27_gram269_run0_eq : (box30328_27_gram268_left.bind (run row30328Orientation.signs 32 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210a8b7876565b0317053b731b76072b071b3a07120721072b571a5a372a172a072b052b271b071a05132707210b0a772b571a5a672a172b271a051712072102150)) = box30328_27_gram269_run0 := by decide +kernel

private def box30328_27_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram269_run0.bind (run row30328Orientation.signs 32 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210))).map Grid.toRows)
private def box30328_27_gram269_run32 : Option (Grid 12) := box30328_27_gram269_run32Rows.map Grid.ofRows
private theorem box30328_27_gram269_run32_eq : (box30328_27_gram269_run0.bind (run row30328Orientation.signs 32 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210)) = box30328_27_gram269_run32 := by decide +kernel

private def box30328_27_gram269_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram269_run32.bind (run row30328Orientation.signs 5 0x87535382876276328532))).map Grid.toRows)
private def box30328_27_gram269_run64 : Option (Grid 12) := box30328_27_gram269_run64Rows.map Grid.ofRows
private theorem box30328_27_gram269_run64_eq : (box30328_27_gram269_run32.bind (run row30328Orientation.signs 5 0x87535382876276328532)) = box30328_27_gram269_run64 := by decide +kernel

private theorem box30328_27_gram269_run : box30328_27_gram268_left.bind (run row30328Orientation.signs 69 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210a8b7876565b0317053b731b76072b071b3a07120721072b571a5a372a172a072b052b271b071a05132707210b0a772b571a5a672a172b271a051712072102150) = box30328_27_gram269_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210a8b7876565b0317053b731b76072b071b3a07120721072b571a5a372a172a072b052b271b071a05132707210b0a772b571a5a672a172b271a051712072102150 box30328_27_gram269_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210 box30328_27_gram269_run32_eq (box30328_27_gram269_run64_eq))

def box30328_27_gram269 : Tree 12 := .close 69 0x875353828762763285327286537682767685638572858653825353826372873276328532653263b86587827686728762873282b68653825386ba63b886738273a853a372637253203210a8b7876565b0317053b731b76072b071b3a07120721072b571a5a372a172a072b052b271b071a05132707210b0a772b571a5a672a172b271a051712072102150
private theorem box30328_27_gram269_checked : box30328_27_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram268_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram269_run (by decide +kernel)

private def box30328_27_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram268_right.bind (run row30328Orientation.signs 31 0x31b7b07171b0b3a0ba70a372a072b071a051721072b571a5a172b052b271327071203120721072b571a5a172b27171b072a07120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram270_run0 : Option (Grid 12) := box30328_27_gram270_run0Rows.map Grid.ofRows
private theorem box30328_27_gram270_run0_eq : (box30328_27_gram268_right.bind (run row30328Orientation.signs 31 0x31b7b07171b0b3a0ba70a372a072b071a051721072b571a5a172b052b271327071203120721072b571a5a172b27171b072a07120a0b5b0a5b052a0512150)) = box30328_27_gram270_run0 := by decide +kernel

private theorem box30328_27_gram270_run : box30328_27_gram268_right.bind (run row30328Orientation.signs 31 0x31b7b07171b0b3a0ba70a372a072b071a051721072b571a5a172b052b271327071203120721072b571a5a172b27171b072a07120a0b5b0a5b052a0512150) = box30328_27_gram270_run0 :=
  box30328_27_gram270_run0_eq

private def box30328_27_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram270_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram270_left : Option (Grid 12) := box30328_27_gram270_leftRows.map Grid.ofRows
private theorem box30328_27_gram270_left_eq : splitChild? row30328Orientation.signs box30328_27_gram270_run0 0 0 0 7 (84708178831131) false = box30328_27_gram270_left := by decide +kernel

private def box30328_27_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram270_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram270_right : Option (Grid 12) := box30328_27_gram270_rightRows.map Grid.ofRows
private theorem box30328_27_gram270_right_eq : splitChild? row30328Orientation.signs box30328_27_gram270_run0 0 0 0 7 (84708178831131) true = box30328_27_gram270_right := by decide +kernel

private def box30328_27_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram270_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172873276b0813082b680b697a692a68653a253a672a372637260726052a6b076b065b0a1b071b0b2a072a053103210a0726072b071ba70a270b170317071207210))).map Grid.toRows)
private def box30328_27_gram271_run0 : Option (Grid 12) := box30328_27_gram271_run0Rows.map Grid.ofRows
private theorem box30328_27_gram271_run0_eq : (box30328_27_gram270_left.bind (run row30328Orientation.signs 32 0x61a99184987291726172873276b0813082b680b697a692a68653a253a672a372637260726052a6b076b065b0a1b071b0b2a072a053103210a0726072b071ba70a270b170317071207210)) = box30328_27_gram271_run0 := by decide +kernel

private def box30328_27_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram271_run0.bind (run row30328Orientation.signs 5 0x61a99184987291726172))).map Grid.toRows)
private def box30328_27_gram271_run32 : Option (Grid 12) := box30328_27_gram271_run32Rows.map Grid.ofRows
private theorem box30328_27_gram271_run32_eq : (box30328_27_gram271_run0.bind (run row30328Orientation.signs 5 0x61a99184987291726172)) = box30328_27_gram271_run32 := by decide +kernel

private theorem box30328_27_gram271_run : box30328_27_gram270_left.bind (run row30328Orientation.signs 37 0x61a99184987291726172873276b0813082b680b697a692a68653a253a672a372637260726052a6b076b065b0a1b071b0b2a072a053103210a0726072b071ba70a270b170317071207210) = box30328_27_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x61a99184987291726172873276b0813082b680b697a692a68653a253a672a372637260726052a6b076b065b0a1b071b0b2a072a053103210a0726072b071ba70a270b170317071207210 box30328_27_gram271_run0_eq (box30328_27_gram271_run32_eq)

def box30328_27_gram271 : Tree 12 := .close 37 0x61a99184987291726172873276b0813082b680b697a692a68653a253a672a372637260726052a6b076b065b0a1b071b0b2a072a053103210a0726072b071ba70a270b170317071207210
private theorem box30328_27_gram271_checked : box30328_27_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram270_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram271_run (by decide +kernel)

private def box30328_27_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram270_right.bind (run row30328Orientation.signs 32 0x83208276327676856385728580738653538263728052873276328532653263b86587827687658653825353828732653263b882b68672873282b686738762873263b882b686a072a060728052a253825382a3a853a672a37272a0a8b782738753a253a372637253103210b3703170))).map Grid.toRows)
private def box30328_27_gram272_run0 : Option (Grid 12) := box30328_27_gram272_run0Rows.map Grid.ofRows
private theorem box30328_27_gram272_run0_eq : (box30328_27_gram270_right.bind (run row30328Orientation.signs 32 0x83208276327676856385728580738653538263728052873276328532653263b86587827687658653825353828732653263b882b68672873282b686738762873263b882b686a072a060728052a253825382a3a853a672a37272a0a8b782738753a253a372637253103210b3703170)) = box30328_27_gram272_run0 := by decide +kernel

private def box30328_27_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram272_run0.bind (run row30328Orientation.signs 23 0x83208276327676856385728580738653538263728052873276328532653263b86587827687658653825353828732))).map Grid.toRows)
private def box30328_27_gram272_run32 : Option (Grid 12) := box30328_27_gram272_run32Rows.map Grid.ofRows
private theorem box30328_27_gram272_run32_eq : (box30328_27_gram272_run0.bind (run row30328Orientation.signs 23 0x83208276327676856385728580738653538263728052873276328532653263b86587827687658653825353828732)) = box30328_27_gram272_run32 := by decide +kernel

private theorem box30328_27_gram272_run : box30328_27_gram270_right.bind (run row30328Orientation.signs 55 0x83208276327676856385728580738653538263728052873276328532653263b86587827687658653825353828732653263b882b68672873282b686738762873263b882b686a072a060728052a253825382a3a853a672a37272a0a8b782738753a253a372637253103210b3703170) = box30328_27_gram272_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x83208276327676856385728580738653538263728052873276328532653263b86587827687658653825353828732653263b882b68672873282b686738762873263b882b686a072a060728052a253825382a3a853a672a37272a0a8b782738753a253a372637253103210b3703170 box30328_27_gram272_run0_eq (box30328_27_gram272_run32_eq)

def box30328_27_gram272 : Tree 12 := .close 55 0x83208276327676856385728580738653538263728052873276328532653263b86587827687658653825353828732653263b882b68672873282b686738762873263b882b686a072a060728052a253825382a3a853a672a37272a0a8b782738753a253a372637253103210b3703170
private theorem box30328_27_gram272_checked : box30328_27_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram270_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram272_run (by decide +kernel)

def box30328_27_gram270 : Tree 12 := .split 31 0x31b7b07171b0b3a0ba70a372a072b071a051721072b571a5a172b052b271327071203120721072b571a5a172b27171b072a07120a0b5b0a5b052a0512150 0 7 (84708178831131) box30328_27_gram271 box30328_27_gram272
private theorem box30328_27_gram270_checked : box30328_27_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram270_run box30328_27_gram270_left_eq box30328_27_gram270_right_eq box30328_27_gram271_checked box30328_27_gram272_checked

def box30328_27_gram268 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (129890654105473) box30328_27_gram269 box30328_27_gram270
theorem box30328_27_gram268_checked : box30328_27_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram242_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram268_run box30328_27_gram268_left_eq box30328_27_gram268_right_eq box30328_27_gram269_checked box30328_27_gram270_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
