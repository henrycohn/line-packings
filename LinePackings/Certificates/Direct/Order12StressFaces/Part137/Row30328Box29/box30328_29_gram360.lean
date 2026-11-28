module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram359_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_29_gram360_run0 : Option (Grid 12) := box30328_29_gram360_run0Rows.map Grid.ofRows
private theorem box30328_29_gram360_run0_eq : (box30328_29_gram359_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_29_gram360_run0 := by decide +kernel

private theorem box30328_29_gram360_run : box30328_29_gram359_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_29_gram360_run0 :=
  box30328_29_gram360_run0_eq

private def box30328_29_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram360_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram360_left : Option (Grid 12) := box30328_29_gram360_leftRows.map Grid.ofRows
private theorem box30328_29_gram360_left_eq : splitChild? row30328Orientation.signs box30328_29_gram360_run0 0 0 0 5 (130578416770589) false = box30328_29_gram360_left := by decide +kernel

private def box30328_29_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram360_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram360_right : Option (Grid 12) := box30328_29_gram360_rightRows.map Grid.ofRows
private theorem box30328_29_gram360_right_eq : splitChild? row30328Orientation.signs box30328_29_gram360_run0 0 0 0 5 (130578416770589) true = box30328_29_gram360_right := by decide +kernel

private def box30328_29_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram360_left.bind (run row30328Orientation.signs 16 0xa05171a5a172a07272a0a072a0513120721071a5a17272a0a072a05171202150))).map Grid.toRows)
private def box30328_29_gram361_run0 : Option (Grid 12) := box30328_29_gram361_run0Rows.map Grid.ofRows
private theorem box30328_29_gram361_run0_eq : (box30328_29_gram360_left.bind (run row30328Orientation.signs 16 0xa05171a5a172a07272a0a072a0513120721071a5a17272a0a072a05171202150)) = box30328_29_gram361_run0 := by decide +kernel

private theorem box30328_29_gram361_run : box30328_29_gram360_left.bind (run row30328Orientation.signs 16 0xa05171a5a172a07272a0a072a0513120721071a5a17272a0a072a05171202150) = box30328_29_gram361_run0 :=
  box30328_29_gram361_run0_eq

private def box30328_29_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram361_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram361_left : Option (Grid 12) := box30328_29_gram361_leftRows.map Grid.ofRows
private theorem box30328_29_gram361_left_eq : splitChild? row30328Orientation.signs box30328_29_gram361_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram361_left := by decide +kernel

private def box30328_29_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram361_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram361_right : Option (Grid 12) := box30328_29_gram361_rightRows.map Grid.ofRows
private theorem box30328_29_gram361_right_eq : splitChild? row30328Orientation.signs box30328_29_gram361_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram361_right := by decide +kernel

private def box30328_29_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram361_left.bind (run row30328Orientation.signs 23 0x53b731b7b3a0b073b3a0a372a072a05132707120721072b571a5a172b052b2717210a8b571a5b0a5ba75a17272a0))).map Grid.toRows)
private def box30328_29_gram362_run0 : Option (Grid 12) := box30328_29_gram362_run0Rows.map Grid.ofRows
private theorem box30328_29_gram362_run0_eq : (box30328_29_gram361_left.bind (run row30328Orientation.signs 23 0x53b731b7b3a0b073b3a0a372a072a05132707120721072b571a5a172b052b2717210a8b571a5b0a5ba75a17272a0)) = box30328_29_gram362_run0 := by decide +kernel

private theorem box30328_29_gram362_run : box30328_29_gram361_left.bind (run row30328Orientation.signs 23 0x53b731b7b3a0b073b3a0a372a072a05132707120721072b571a5a172b052b2717210a8b571a5b0a5ba75a17272a0) = box30328_29_gram362_run0 :=
  box30328_29_gram362_run0_eq

private def box30328_29_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram362_run0 0 0 0 7 (102453057852047) false).map Grid.toRows)
private def box30328_29_gram362_left : Option (Grid 12) := box30328_29_gram362_leftRows.map Grid.ofRows
private theorem box30328_29_gram362_left_eq : splitChild? row30328Orientation.signs box30328_29_gram362_run0 0 0 0 7 (102453057852047) false = box30328_29_gram362_left := by decide +kernel

private def box30328_29_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram362_run0 0 0 0 7 (102453057852047) true).map Grid.toRows)
private def box30328_29_gram362_right : Option (Grid 12) := box30328_29_gram362_rightRows.map Grid.ofRows
private theorem box30328_29_gram362_right_eq : splitChild? row30328Orientation.signs box30328_29_gram362_run0 0 0 0 7 (102453057852047) true = box30328_29_gram362_right := by decide +kernel

private def box30328_29_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram362_left.bind (run row30328Orientation.signs 32 0x80767685608587656583807386535382876260528732763285326532637063b860b8658780b6728682766052873286b060b882b680b665838073865365a2876286a063b882b686738073a8538753a2538253a3726372b071823071305320321053b780738753a67265726072b370317071207210))).map Grid.toRows)
private def box30328_29_gram363_run0 : Option (Grid 12) := box30328_29_gram363_run0Rows.map Grid.ofRows
private theorem box30328_29_gram363_run0_eq : (box30328_29_gram362_left.bind (run row30328Orientation.signs 32 0x80767685608587656583807386535382876260528732763285326532637063b860b8658780b6728682766052873286b060b882b680b665838073865365a2876286a063b882b686738073a8538753a2538253a3726372b071823071305320321053b780738753a67265726072b370317071207210)) = box30328_29_gram363_run0 := by decide +kernel

private def box30328_29_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram363_run0.bind (run row30328Orientation.signs 26 0x80767685608587656583807386535382876260528732763285326532637063b860b8658780b6728682766052873286b060b882b6))).map Grid.toRows)
private def box30328_29_gram363_run32 : Option (Grid 12) := box30328_29_gram363_run32Rows.map Grid.ofRows
private theorem box30328_29_gram363_run32_eq : (box30328_29_gram363_run0.bind (run row30328Orientation.signs 26 0x80767685608587656583807386535382876260528732763285326532637063b860b8658780b6728682766052873286b060b882b6)) = box30328_29_gram363_run32 := by decide +kernel

private theorem box30328_29_gram363_run : box30328_29_gram362_left.bind (run row30328Orientation.signs 58 0x80767685608587656583807386535382876260528732763285326532637063b860b8658780b6728682766052873286b060b882b680b665838073865365a2876286a063b882b686738073a8538753a2538253a3726372b071823071305320321053b780738753a67265726072b370317071207210) = box30328_29_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x80767685608587656583807386535382876260528732763285326532637063b860b8658780b6728682766052873286b060b882b680b665838073865365a2876286a063b882b686738073a8538753a2538253a3726372b071823071305320321053b780738753a67265726072b370317071207210 box30328_29_gram363_run0_eq (box30328_29_gram363_run32_eq)

def box30328_29_gram363 : Tree 12 := .close 58 0x80767685608587656583807386535382876260528732763285326532637063b860b8658780b6728682766052873286b060b882b680b665838073865365a2876286a063b882b686738073a8538753a2538253a3726372b071823071305320321053b780738753a67265726072b370317071207210
private theorem box30328_29_gram363_checked : box30328_29_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram363_run (by decide +kernel)

private def box30328_29_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram362_right.bind (run row30328Orientation.signs 32 0x807387628052763276808670873063b860b882b680b68073867287626052873272a082b66583a2538253a372637286a08230532032108073a853875331707120a3b753b731b7b073a672a0726072b3707230))).map Grid.toRows)
private def box30328_29_gram364_run0 : Option (Grid 12) := box30328_29_gram364_run0Rows.map Grid.ofRows
private theorem box30328_29_gram364_run0_eq : (box30328_29_gram362_right.bind (run row30328Orientation.signs 32 0x807387628052763276808670873063b860b882b680b68073867287626052873272a082b66583a2538253a372637286a08230532032108073a853875331707120a3b753b731b7b073a672a0726072b3707230)) = box30328_29_gram364_run0 := by decide +kernel

private def box30328_29_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram364_run0.bind (run row30328Orientation.signs 9 0x807387628052763276808670873063b860b8))).map Grid.toRows)
private def box30328_29_gram364_run32 : Option (Grid 12) := box30328_29_gram364_run32Rows.map Grid.ofRows
private theorem box30328_29_gram364_run32_eq : (box30328_29_gram364_run0.bind (run row30328Orientation.signs 9 0x807387628052763276808670873063b860b8)) = box30328_29_gram364_run32 := by decide +kernel

private theorem box30328_29_gram364_run : box30328_29_gram362_right.bind (run row30328Orientation.signs 41 0x807387628052763276808670873063b860b882b680b68073867287626052873272a082b66583a2538253a372637286a08230532032108073a853875331707120a3b753b731b7b073a672a0726072b3707230) = box30328_29_gram364_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x807387628052763276808670873063b860b882b680b68073867287626052873272a082b66583a2538253a372637286a08230532032108073a853875331707120a3b753b731b7b073a672a0726072b3707230 box30328_29_gram364_run0_eq (box30328_29_gram364_run32_eq)

def box30328_29_gram364 : Tree 12 := .close 41 0x807387628052763276808670873063b860b882b680b68073867287626052873272a082b66583a2538253a372637286a08230532032108073a853875331707120a3b753b731b7b073a672a0726072b3707230
private theorem box30328_29_gram364_checked : box30328_29_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram364_run (by decide +kernel)

def box30328_29_gram362 : Tree 12 := .split 23 0x53b731b7b3a0b073b3a0a372a072a05132707120721072b571a5a172b052b2717210a8b571a5b0a5ba75a17272a0 0 7 (102453057852047) box30328_29_gram363 box30328_29_gram364
private theorem box30328_29_gram362_checked : box30328_29_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram361_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram362_run box30328_29_gram362_left_eq box30328_29_gram362_right_eq box30328_29_gram363_checked box30328_29_gram364_checked

private def box30328_29_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram361_right.bind (run row30328Orientation.signs 32 0x6580856086508520652060b882b680b665838673807387628732b07186ba63b882b687a38673a8538753825363a2a3726372823071305320321053b7807387536072b3a031707120721053b7a2b572b571a5b275a372a1723172a072b052b271a051b3a0a37032707210a0b7b0a772b571a5ba75a172b052b27172a0))).map Grid.toRows)
private def box30328_29_gram365_run0 : Option (Grid 12) := box30328_29_gram365_run0Rows.map Grid.ofRows
private theorem box30328_29_gram365_run0_eq : (box30328_29_gram361_right.bind (run row30328Orientation.signs 32 0x6580856086508520652060b882b680b665838673807387628732b07186ba63b882b687a38673a8538753825363a2a3726372823071305320321053b7807387536072b3a031707120721053b7a2b572b571a5b275a372a1723172a072b052b271a051b3a0a37032707210a0b7b0a772b571a5ba75a172b052b27172a0)) = box30328_29_gram365_run0 := by decide +kernel

private def box30328_29_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram365_run0.bind (run row30328Orientation.signs 30 0x6580856086508520652060b882b680b665838673807387628732b07186ba63b882b687a38673a8538753825363a2a3726372823071305320321053b7))).map Grid.toRows)
private def box30328_29_gram365_run32 : Option (Grid 12) := box30328_29_gram365_run32Rows.map Grid.ofRows
private theorem box30328_29_gram365_run32_eq : (box30328_29_gram365_run0.bind (run row30328Orientation.signs 30 0x6580856086508520652060b882b680b665838673807387628732b07186ba63b882b687a38673a8538753825363a2a3726372823071305320321053b7)) = box30328_29_gram365_run32 := by decide +kernel

private theorem box30328_29_gram365_run : box30328_29_gram361_right.bind (run row30328Orientation.signs 62 0x6580856086508520652060b882b680b665838673807387628732b07186ba63b882b687a38673a8538753825363a2a3726372823071305320321053b7807387536072b3a031707120721053b7a2b572b571a5b275a372a1723172a072b052b271a051b3a0a37032707210a0b7b0a772b571a5ba75a172b052b27172a0) = box30328_29_gram365_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x6580856086508520652060b882b680b665838673807387628732b07186ba63b882b687a38673a8538753825363a2a3726372823071305320321053b7807387536072b3a031707120721053b7a2b572b571a5b275a372a1723172a072b052b271a051b3a0a37032707210a0b7b0a772b571a5ba75a172b052b27172a0 box30328_29_gram365_run0_eq (box30328_29_gram365_run32_eq)

def box30328_29_gram365 : Tree 12 := .close 62 0x6580856086508520652060b882b680b665838673807387628732b07186ba63b882b687a38673a8538753825363a2a3726372823071305320321053b7807387536072b3a031707120721053b7a2b572b571a5b275a372a1723172a072b052b271a051b3a0a37032707210a0b7b0a772b571a5ba75a172b052b27172a0
private theorem box30328_29_gram365_checked : box30328_29_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram361_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram365_run (by decide +kernel)

def box30328_29_gram361 : Tree 12 := .split 16 0xa05171a5a172a07272a0a072a0513120721071a5a17272a0a072a05171202150 5 7 (-179373169228637) box30328_29_gram362 box30328_29_gram365
private theorem box30328_29_gram361_checked : box30328_29_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram360_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram361_run box30328_29_gram361_left_eq box30328_29_gram361_right_eq box30328_29_gram362_checked box30328_29_gram365_checked

private def box30328_29_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram360_right.bind (run row30328Orientation.signs 32 0xb052b271a05171b071a5b0a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram366_run0 : Option (Grid 12) := box30328_29_gram366_run0Rows.map Grid.ofRows
private theorem box30328_29_gram366_run0_eq : (box30328_29_gram360_right.bind (run row30328Orientation.signs 32 0xb052b271a05171b071a5b0a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_29_gram366_run0 := by decide +kernel

private def box30328_29_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram366_run0.bind (run row30328Orientation.signs 30 0xb052b271a05171b071a5b0a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052))).map Grid.toRows)
private def box30328_29_gram366_run32 : Option (Grid 12) := box30328_29_gram366_run32Rows.map Grid.ofRows
private theorem box30328_29_gram366_run32_eq : (box30328_29_gram366_run0.bind (run row30328Orientation.signs 30 0xb052b271a05171b071a5b0a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052)) = box30328_29_gram366_run32 := by decide +kernel

private theorem box30328_29_gram366_run : box30328_29_gram360_right.bind (run row30328Orientation.signs 62 0xb052b271a05171b071a5b0a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_29_gram366_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0xb052b271a05171b071a5b0a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_29_gram366_run0_eq (box30328_29_gram366_run32_eq)

private def box30328_29_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram366_run32 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram366_left : Option (Grid 12) := box30328_29_gram366_leftRows.map Grid.ofRows
private theorem box30328_29_gram366_left_eq : splitChild? row30328Orientation.signs box30328_29_gram366_run32 0 0 5 7 (-179373169228637) false = box30328_29_gram366_left := by decide +kernel

private def box30328_29_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram366_run32 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram366_right : Option (Grid 12) := box30328_29_gram366_rightRows.map Grid.ofRows
private theorem box30328_29_gram366_right_eq : splitChild? row30328Orientation.signs box30328_29_gram366_run32 0 0 5 7 (-179373169228637) true = box30328_29_gram366_right := by decide +kernel

private def box30328_29_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram366_left.bind (run row30328Orientation.signs 11 0xa3b753b7b370b3a0a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram367_run0 : Option (Grid 12) := box30328_29_gram367_run0Rows.map Grid.ofRows
private theorem box30328_29_gram367_run0_eq : (box30328_29_gram366_left.bind (run row30328Orientation.signs 11 0xa3b753b7b370b3a0a370a8b572b5a0b571a5b0a5ba75)) = box30328_29_gram367_run0 := by decide +kernel

private theorem box30328_29_gram367_run : box30328_29_gram366_left.bind (run row30328Orientation.signs 11 0xa3b753b7b370b3a0a370a8b572b5a0b571a5b0a5ba75) = box30328_29_gram367_run0 :=
  box30328_29_gram367_run0_eq

private def box30328_29_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram367_run0 0 0 0 5 (136203488554297) false).map Grid.toRows)
private def box30328_29_gram367_left : Option (Grid 12) := box30328_29_gram367_leftRows.map Grid.ofRows
private theorem box30328_29_gram367_left_eq : splitChild? row30328Orientation.signs box30328_29_gram367_run0 0 0 0 5 (136203488554297) false = box30328_29_gram367_left := by decide +kernel

private def box30328_29_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram367_run0 0 0 0 5 (136203488554297) true).map Grid.toRows)
private def box30328_29_gram367_right : Option (Grid 12) := box30328_29_gram367_rightRows.map Grid.ofRows
private theorem box30328_29_gram367_right_eq : splitChild? row30328Orientation.signs box30328_29_gram367_run0 0 0 0 5 (136203488554297) true = box30328_29_gram367_right := by decide +kernel

private def box30328_29_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram367_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a6726072a3b753b7b370312031b772b571a5b0a5b052a051b250a1502150))).map Grid.toRows)
private def box30328_29_gram368_run0 : Option (Grid 12) := box30328_29_gram368_run0Rows.map Grid.ofRows
private theorem box30328_29_gram368_run0_eq : (box30328_29_gram367_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a6726072a3b753b7b370312031b772b571a5b0a5b052a051b250a1502150)) = box30328_29_gram368_run0 := by decide +kernel

private theorem box30328_29_gram368_run : box30328_29_gram367_left.bind (run row30328Orientation.signs 20 0x63b886a08073a8538753a6726072a3b753b7b370312031b772b571a5b0a5b052a051b250a1502150) = box30328_29_gram368_run0 :=
  box30328_29_gram368_run0_eq

private def box30328_29_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram368_run0 0 0 0 7 (102453057852047) false).map Grid.toRows)
private def box30328_29_gram368_left : Option (Grid 12) := box30328_29_gram368_leftRows.map Grid.ofRows
private theorem box30328_29_gram368_left_eq : splitChild? row30328Orientation.signs box30328_29_gram368_run0 0 0 0 7 (102453057852047) false = box30328_29_gram368_left := by decide +kernel

private def box30328_29_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram368_run0 0 0 0 7 (102453057852047) true).map Grid.toRows)
private def box30328_29_gram368_right : Option (Grid 12) := box30328_29_gram368_rightRows.map Grid.ofRows
private theorem box30328_29_gram368_right_eq : splitChild? row30328Orientation.signs box30328_29_gram368_run0 0 0 0 7 (102453057852047) true = box30328_29_gram368_right := by decide +kernel

private def box30328_29_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram368_left.bind (run row30328Orientation.signs 30 0x80b6b08680736073865353828762805260528532653272a063b882b665838653a2538253637265b065a082305310321053b76072b370317071207210))).map Grid.toRows)
private def box30328_29_gram369_run0 : Option (Grid 12) := box30328_29_gram369_run0Rows.map Grid.ofRows
private theorem box30328_29_gram369_run0_eq : (box30328_29_gram368_left.bind (run row30328Orientation.signs 30 0x80b6b08680736073865353828762805260528532653272a063b882b665838653a2538253637265b065a082305310321053b76072b370317071207210)) = box30328_29_gram369_run0 := by decide +kernel

private theorem box30328_29_gram369_run : box30328_29_gram368_left.bind (run row30328Orientation.signs 30 0x80b6b08680736073865353828762805260528532653272a063b882b665838653a2538253637265b065a082305310321053b76072b370317071207210) = box30328_29_gram369_run0 :=
  box30328_29_gram369_run0_eq

def box30328_29_gram369 : Tree 12 := .close 30 0x80b6b08680736073865353828762805260528532653272a063b882b665838653a2538253637265b065a082305310321053b76072b370317071207210
private theorem box30328_29_gram369_checked : box30328_29_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram368_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram369_run (by decide +kernel)

private def box30328_29_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram368_right.bind (run row30328Orientation.signs 31 0x50b6b0866583807360738653538263728762805260527632653263b882b6658386538253637265b065a082305310321053b76072b3703170725071507230))).map Grid.toRows)
private def box30328_29_gram370_run0 : Option (Grid 12) := box30328_29_gram370_run0Rows.map Grid.ofRows
private theorem box30328_29_gram370_run0_eq : (box30328_29_gram368_right.bind (run row30328Orientation.signs 31 0x50b6b0866583807360738653538263728762805260527632653263b882b6658386538253637265b065a082305310321053b76072b3703170725071507230)) = box30328_29_gram370_run0 := by decide +kernel

private theorem box30328_29_gram370_run : box30328_29_gram368_right.bind (run row30328Orientation.signs 31 0x50b6b0866583807360738653538263728762805260527632653263b882b6658386538253637265b065a082305310321053b76072b3703170725071507230) = box30328_29_gram370_run0 :=
  box30328_29_gram370_run0_eq

def box30328_29_gram370 : Tree 12 := .close 31 0x50b6b0866583807360738653538263728762805260527632653263b882b6658386538253637265b065a082305310321053b76072b3703170725071507230
private theorem box30328_29_gram370_checked : box30328_29_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram368_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram370_run (by decide +kernel)

def box30328_29_gram368 : Tree 12 := .split 20 0x63b886a08073a8538753a6726072a3b753b7b370312031b772b571a5b0a5b052a051b250a1502150 0 7 (102453057852047) box30328_29_gram369 box30328_29_gram370
private theorem box30328_29_gram368_checked : box30328_29_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram367_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram368_run box30328_29_gram368_left_eq box30328_29_gram368_right_eq box30328_29_gram369_checked box30328_29_gram370_checked

private def box30328_29_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram367_right.bind (run row30328Orientation.signs 32 0x607360527632637065876385876553828672605287328532653263b865878276865382536372873265325310321063b882b686538253317063b853b7317265b086a065a082a032a0b370637082303120a0b5b0a58073a8538753a6726072b052a0515370725071502150))).map Grid.toRows)
private def box30328_29_gram371_run0 : Option (Grid 12) := box30328_29_gram371_run0Rows.map Grid.ofRows
private theorem box30328_29_gram371_run0_eq : (box30328_29_gram367_right.bind (run row30328Orientation.signs 32 0x607360527632637065876385876553828672605287328532653263b865878276865382536372873265325310321063b882b686538253317063b853b7317265b086a065a082a032a0b370637082303120a0b5b0a58073a8538753a6726072b052a0515370725071502150)) = box30328_29_gram371_run0 := by decide +kernel

private def box30328_29_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram371_run0.bind (run row30328Orientation.signs 21 0x607360527632637065876385876553828672605287328532653263b86587827686538253637287326532))).map Grid.toRows)
private def box30328_29_gram371_run32 : Option (Grid 12) := box30328_29_gram371_run32Rows.map Grid.ofRows
private theorem box30328_29_gram371_run32_eq : (box30328_29_gram371_run0.bind (run row30328Orientation.signs 21 0x607360527632637065876385876553828672605287328532653263b86587827686538253637287326532)) = box30328_29_gram371_run32 := by decide +kernel

private theorem box30328_29_gram371_run : box30328_29_gram367_right.bind (run row30328Orientation.signs 53 0x607360527632637065876385876553828672605287328532653263b865878276865382536372873265325310321063b882b686538253317063b853b7317265b086a065a082a032a0b370637082303120a0b5b0a58073a8538753a6726072b052a0515370725071502150) = box30328_29_gram371_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x607360527632637065876385876553828672605287328532653263b865878276865382536372873265325310321063b882b686538253317063b853b7317265b086a065a082a032a0b370637082303120a0b5b0a58073a8538753a6726072b052a0515370725071502150 box30328_29_gram371_run0_eq (box30328_29_gram371_run32_eq)

def box30328_29_gram371 : Tree 12 := .close 53 0x607360527632637065876385876553828672605287328532653263b865878276865382536372873265325310321063b882b686538253317063b853b7317265b086a065a082a032a0b370637082303120a0b5b0a58073a8538753a6726072b052a0515370725071502150
private theorem box30328_29_gram371_checked : box30328_29_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram367_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram371_run (by decide +kernel)

def box30328_29_gram367 : Tree 12 := .split 11 0xa3b753b7b370b3a0a370a8b572b5a0b571a5b0a5ba75 0 5 (136203488554297) box30328_29_gram368 box30328_29_gram371
private theorem box30328_29_gram367_checked : box30328_29_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram366_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram367_run box30328_29_gram367_left_eq box30328_29_gram367_right_eq box30328_29_gram368_checked box30328_29_gram371_checked

private def box30328_29_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram366_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786758765658353828732653263b882b68653825363726532637082305310321063b886a031708073a8538753a6723172a072607272a032a0a3b753b7b370b07171b0b3a0a3723270a8b572b5a0b571a5b0a5ba753120))).map Grid.toRows)
private def box30328_29_gram372_run0 : Option (Grid 12) := box30328_29_gram372_run0Rows.map Grid.ofRows
private theorem box30328_29_gram372_run0_eq : (box30328_29_gram366_right.bind (run row30328Orientation.signs 32 0x7063605263b8658786758765658353828732653263b882b68653825363726532637082305310321063b886a031708073a8538753a6723172a072607272a032a0a3b753b7b370b07171b0b3a0a3723270a8b572b5a0b571a5b0a5ba753120)) = box30328_29_gram372_run0 := by decide +kernel

private def box30328_29_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram372_run0.bind (run row30328Orientation.signs 15 0x7063605263b8658786758765658353828732653263b882b6865382536372))).map Grid.toRows)
private def box30328_29_gram372_run32 : Option (Grid 12) := box30328_29_gram372_run32Rows.map Grid.ofRows
private theorem box30328_29_gram372_run32_eq : (box30328_29_gram372_run0.bind (run row30328Orientation.signs 15 0x7063605263b8658786758765658353828732653263b882b6865382536372)) = box30328_29_gram372_run32 := by decide +kernel

private theorem box30328_29_gram372_run : box30328_29_gram366_right.bind (run row30328Orientation.signs 47 0x7063605263b8658786758765658353828732653263b882b68653825363726532637082305310321063b886a031708073a8538753a6723172a072607272a032a0a3b753b7b370b07171b0b3a0a3723270a8b572b5a0b571a5b0a5ba753120) = box30328_29_gram372_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x7063605263b8658786758765658353828732653263b882b68653825363726532637082305310321063b886a031708073a8538753a6723172a072607272a032a0a3b753b7b370b07171b0b3a0a3723270a8b572b5a0b571a5b0a5ba753120 box30328_29_gram372_run0_eq (box30328_29_gram372_run32_eq)

def box30328_29_gram372 : Tree 12 := .close 47 0x7063605263b8658786758765658353828732653263b882b68653825363726532637082305310321063b886a031708073a8538753a6723172a072607272a032a0a3b753b7b370b07171b0b3a0a3723270a8b572b5a0b571a5b0a5ba753120
private theorem box30328_29_gram372_checked : box30328_29_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram366_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram372_run (by decide +kernel)

def box30328_29_gram366 : Tree 12 := .split 62 0xb052b271a05171b071a5b0a5a172b052b27171b072a0b052b271a05171b072a0a0b571a5b0a5a172b052a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 5 7 (-179373169228637) box30328_29_gram367 box30328_29_gram372
private theorem box30328_29_gram366_checked : box30328_29_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram360_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram366_run box30328_29_gram366_left_eq box30328_29_gram366_right_eq box30328_29_gram367_checked box30328_29_gram372_checked

def box30328_29_gram360 : Tree 12 := .split 2 0x63723270 0 5 (130578416770589) box30328_29_gram361 box30328_29_gram366
theorem box30328_29_gram360_checked : box30328_29_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram359_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram360_run box30328_29_gram360_left_eq box30328_29_gram360_right_eq box30328_29_gram361_checked box30328_29_gram366_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
