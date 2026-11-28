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
private def box30328_29_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram359_right.bind (run row30328Orientation.signs 3 0x637232707230))).map Grid.toRows)
private def box30328_29_gram373_run0 : Option (Grid 12) := box30328_29_gram373_run0Rows.map Grid.ofRows
private theorem box30328_29_gram373_run0_eq : (box30328_29_gram359_right.bind (run row30328Orientation.signs 3 0x637232707230)) = box30328_29_gram373_run0 := by decide +kernel

private theorem box30328_29_gram373_run : box30328_29_gram359_right.bind (run row30328Orientation.signs 3 0x637232707230) = box30328_29_gram373_run0 :=
  box30328_29_gram373_run0_eq

private def box30328_29_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram373_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram373_left : Option (Grid 12) := box30328_29_gram373_leftRows.map Grid.ofRows
private theorem box30328_29_gram373_left_eq : splitChild? row30328Orientation.signs box30328_29_gram373_run0 0 0 0 5 (130578416770589) false = box30328_29_gram373_left := by decide +kernel

private def box30328_29_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram373_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram373_right : Option (Grid 12) := box30328_29_gram373_rightRows.map Grid.ofRows
private theorem box30328_29_gram373_right_eq : splitChild? row30328Orientation.signs box30328_29_gram373_run0 0 0 0 5 (130578416770589) true = box30328_29_gram373_right := by decide +kernel

private def box30328_29_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram373_left.bind (run row30328Orientation.signs 32 0xa372a172a072b05272a032a0b210b073b3a0b073a372a072b052a051b3a072a032a0a172a051b2a072a0b073a372a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_29_gram374_run0 : Option (Grid 12) := box30328_29_gram374_run0Rows.map Grid.ofRows
private theorem box30328_29_gram374_run0_eq : (box30328_29_gram373_left.bind (run row30328Orientation.signs 32 0xa372a172a072b05272a032a0b210b073b3a0b073a372a072b052a051b3a072a032a0a172a051b2a072a0b073a372a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150)) = box30328_29_gram374_run0 := by decide +kernel

private def box30328_29_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram374_run0.bind (run row30328Orientation.signs 7 0xa372a172a072b05272a032a0b210))).map Grid.toRows)
private def box30328_29_gram374_run32 : Option (Grid 12) := box30328_29_gram374_run32Rows.map Grid.ofRows
private theorem box30328_29_gram374_run32_eq : (box30328_29_gram374_run0.bind (run row30328Orientation.signs 7 0xa372a172a072b05272a032a0b210)) = box30328_29_gram374_run32 := by decide +kernel

private theorem box30328_29_gram374_run : box30328_29_gram373_left.bind (run row30328Orientation.signs 39 0xa372a172a072b05272a032a0b210b073b3a0b073a372a072b052a051b3a072a032a0a172a051b2a072a0b073a372a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150) = box30328_29_gram374_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa372a172a072b05272a032a0b210b073b3a0b073a372a072b052a051b3a072a032a0a172a051b2a072a0b073a372a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150 box30328_29_gram374_run0_eq (box30328_29_gram374_run32_eq)

private def box30328_29_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram374_run32 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram374_left : Option (Grid 12) := box30328_29_gram374_leftRows.map Grid.ofRows
private theorem box30328_29_gram374_left_eq : splitChild? row30328Orientation.signs box30328_29_gram374_run32 0 0 5 7 (-179373169228637) false = box30328_29_gram374_left := by decide +kernel

private def box30328_29_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram374_run32 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram374_right : Option (Grid 12) := box30328_29_gram374_rightRows.map Grid.ofRows
private theorem box30328_29_gram374_right_eq : splitChild? row30328Orientation.signs box30328_29_gram374_run32 0 0 5 7 (-179373169228637) true = box30328_29_gram374_right := by decide +kernel

private def box30328_29_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram374_left.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372a07286a032a053b772b58073a8538753a372a072605232a0b370b25053b772b5b0736572a372b3a032a0b250a8b5ba75b073a672a372a072b3a0537032707250))).map Grid.toRows)
private def box30328_29_gram375_run0 : Option (Grid 12) := box30328_29_gram375_run0Rows.map Grid.ofRows
private theorem box30328_29_gram375_run0_eq : (box30328_29_gram374_left.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372a07286a032a053b772b58073a8538753a372a072605232a0b370b25053b772b5b0736572a372b3a032a0b250a8b5ba75b073a672a372a072b3a0537032707250)) = box30328_29_gram375_run0 := by decide +kernel

private def box30328_29_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram375_run0.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372))).map Grid.toRows)
private def box30328_29_gram375_run32 : Option (Grid 12) := box30328_29_gram375_run32Rows.map Grid.ofRows
private theorem box30328_29_gram375_run32_eq : (box30328_29_gram375_run0.bind (run row30328Orientation.signs 32 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372)) = box30328_29_gram375_run32 := by decide +kernel

private def box30328_29_gram375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram375_run32.bind (run row30328Orientation.signs 11 0x706360526370763063b86587b3878765607386536572))).map Grid.toRows)
private def box30328_29_gram375_run64 : Option (Grid 12) := box30328_29_gram375_run64Rows.map Grid.ofRows
private theorem box30328_29_gram375_run64_eq : (box30328_29_gram375_run32.bind (run row30328Orientation.signs 11 0x706360526370763063b86587b3878765607386536572)) = box30328_29_gram375_run64 := by decide +kernel

private theorem box30328_29_gram375_run : box30328_29_gram374_left.bind (run row30328Orientation.signs 75 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372a07286a032a053b772b58073a8538753a372a072605232a0b370b25053b772b5b0736572a372b3a032a0b250a8b5ba75b073a672a372a072b3a0537032707250) = box30328_29_gram375_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372a07286a032a053b772b58073a8538753a372a072605232a0b370b25053b772b5b0736572a372b3a032a0b250a8b5ba75b073a672a372a072b3a0537032707250 box30328_29_gram375_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372 box30328_29_gram375_run32_eq (box30328_29_gram375_run64_eq))

def box30328_29_gram375 : Tree 12 := .close 75 0x706360526370763063b86587b3878765607386536572637072608730652063b860738653805263b882b68653825332a06370652063b860738653a37232a063b88653a372605232a06370823063b8807387536572a372a07286a032a053b772b58073a8538753a372a072605232a0b370b25053b772b5b0736572a372b3a032a0b250a8b5ba75b073a672a372a072b3a0537032707250
private theorem box30328_29_gram375_checked : box30328_29_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram374_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram375_run (by decide +kernel)

private def box30328_29_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram374_right.bind (run row30328Orientation.signs 32 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b880738753825386a032a082508230a3b753b78073a853875332a0b370a3b753b7b073b3706370b073a6726172a0726072b3a0721065a7a8b571a5ba75b073b3a0))).map Grid.toRows)
private def box30328_29_gram376_run0 : Option (Grid 12) := box30328_29_gram376_run0Rows.map Grid.ofRows
private theorem box30328_29_gram376_run0_eq : (box30328_29_gram374_right.bind (run row30328Orientation.signs 32 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b880738753825386a032a082508230a3b753b78073a853875332a0b370a3b753b7b073b3706370b073a6726172a0726072b3a0721065a7a8b571a5ba75b073b3a0)) = box30328_29_gram376_run0 := by decide +kernel

private def box30328_29_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram376_run0.bind (run row30328Orientation.signs 32 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b8))).map Grid.toRows)
private def box30328_29_gram376_run32 : Option (Grid 12) := box30328_29_gram376_run32Rows.map Grid.ofRows
private theorem box30328_29_gram376_run32_eq : (box30328_29_gram376_run0.bind (run row30328Orientation.signs 32 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b8)) = box30328_29_gram376_run32 := by decide +kernel

private def box30328_29_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram376_run32.bind (run row30328Orientation.signs 5 0x70636372605276327260))).map Grid.toRows)
private def box30328_29_gram376_run64 : Option (Grid 12) := box30328_29_gram376_run64Rows.map Grid.ofRows
private theorem box30328_29_gram376_run64_eq : (box30328_29_gram376_run32.bind (run row30328Orientation.signs 5 0x70636372605276327260)) = box30328_29_gram376_run64 := by decide +kernel

private theorem box30328_29_gram376_run : box30328_29_gram374_right.bind (run row30328Orientation.signs 69 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b880738753825386a032a082508230a3b753b78073a853875332a0b370a3b753b7b073b3706370b073a6726172a0726072b3a0721065a7a8b571a5ba75b073b3a0) = box30328_29_gram376_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b880738753825386a032a082508230a3b753b78073a853875332a0b370a3b753b7b073b3706370b073a6726172a0726072b3a0721065a7a8b571a5ba75b073b3a0 box30328_29_gram376_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b8 box30328_29_gram376_run32_eq (box30328_29_gram376_run64_eq))

def box30328_29_gram376 : Tree 12 := .close 69 0x70636372605276327260321063b86587b38786758765607365726072317072608730652063b831766073865380526520612063b882b6607386536370652063b86073865363b8865363b880738753825386a032a082508230a3b753b78073a853875332a0b370a3b753b7b073b3706370b073a6726172a0726072b3a0721065a7a8b571a5ba75b073b3a0
private theorem box30328_29_gram376_checked : box30328_29_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram374_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram376_run (by decide +kernel)

def box30328_29_gram374 : Tree 12 := .split 39 0xa372a172a072b05272a032a0b210b073b3a0b073a372a072b052a051b3a072a032a0a172a051b2a072a0b073a372a172a072b3a072a071a5b0a5a051a12071203120a372a072b052327072502150 5 7 (-179373169228637) box30328_29_gram375 box30328_29_gram376
private theorem box30328_29_gram374_checked : box30328_29_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram373_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram374_run box30328_29_gram374_left_eq box30328_29_gram374_right_eq box30328_29_gram375_checked box30328_29_gram376_checked

private def box30328_29_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram373_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052a051b2a0b0a5a172b0526052a051712071a56572a372a172a0723270725071502150))).map Grid.toRows)
private def box30328_29_gram377_run0 : Option (Grid 12) := box30328_29_gram377_run0Rows.map Grid.ofRows
private theorem box30328_29_gram377_run0_eq : (box30328_29_gram373_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052a051b2a0b0a5a172b0526052a051712071a56572a372a172a0723270725071502150)) = box30328_29_gram377_run0 := by decide +kernel

private def box30328_29_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram377_run0.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051))).map Grid.toRows)
private def box30328_29_gram377_run32 : Option (Grid 12) := box30328_29_gram377_run32Rows.map Grid.ofRows
private theorem box30328_29_gram377_run32_eq : (box30328_29_gram377_run0.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051)) = box30328_29_gram377_run32 := by decide +kernel

private def box30328_29_gram377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram377_run32.bind (run row30328Orientation.signs 3 0xa051a1b0a0b5))).map Grid.toRows)
private def box30328_29_gram377_run64 : Option (Grid 12) := box30328_29_gram377_run64Rows.map Grid.ofRows
private theorem box30328_29_gram377_run64_eq : (box30328_29_gram377_run32.bind (run row30328Orientation.signs 3 0xa051a1b0a0b5)) = box30328_29_gram377_run64 := by decide +kernel

private theorem box30328_29_gram377_run : box30328_29_gram373_right.bind (run row30328Orientation.signs 67 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052a051b2a0b0a5a172b0526052a051712071a56572a372a172a0723270725071502150) = box30328_29_gram377_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052a051b2a0b0a5a172b0526052a051712071a56572a372a172a0723270725071502150 box30328_29_gram377_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051 box30328_29_gram377_run32_eq (box30328_29_gram377_run64_eq))

private def box30328_29_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram377_run64 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram377_left : Option (Grid 12) := box30328_29_gram377_leftRows.map Grid.ofRows
private theorem box30328_29_gram377_left_eq : splitChild? row30328Orientation.signs box30328_29_gram377_run64 0 0 5 7 (-179373169228637) false = box30328_29_gram377_left := by decide +kernel

private def box30328_29_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram377_run64 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram377_right : Option (Grid 12) := box30328_29_gram377_rightRows.map Grid.ofRows
private theorem box30328_29_gram377_right_eq : splitChild? row30328Orientation.signs box30328_29_gram377_run64 0 0 5 7 (-179373169228637) true = box30328_29_gram377_right := by decide +kernel

private def box30328_29_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram377_left.bind (run row30328Orientation.signs 27 0x65206583607353826370321063b882b68253605286b086a031708230b0738073a8538753a6726572a3723172b3525370327072507150))).map Grid.toRows)
private def box30328_29_gram378_run0 : Option (Grid 12) := box30328_29_gram378_run0Rows.map Grid.ofRows
private theorem box30328_29_gram378_run0_eq : (box30328_29_gram377_left.bind (run row30328Orientation.signs 27 0x65206583607353826370321063b882b68253605286b086a031708230b0738073a8538753a6726572a3723172b3525370327072507150)) = box30328_29_gram378_run0 := by decide +kernel

private theorem box30328_29_gram378_run : box30328_29_gram377_left.bind (run row30328Orientation.signs 27 0x65206583607353826370321063b882b68253605286b086a031708230b0738073a8538753a6726572a3723172b3525370327072507150) = box30328_29_gram378_run0 :=
  box30328_29_gram378_run0_eq

def box30328_29_gram378 : Tree 12 := .close 27 0x65206583607353826370321063b882b68253605286b086a031708230b0738073a8538753a6726572a3723172b3525370327072507150
private theorem box30328_29_gram378_checked : box30328_29_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram377_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram378_run (by decide +kernel)

private def box30328_29_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram377_right.bind (run row30328Orientation.signs 32 0x80b6b086867580736073805260528730652063b8658782768765807360738653805287b063708730652063b882b66073865380526370652063b882b66073865363b8825386a082308073a8538753a8b032a06370a3b753b7807387536052b37053b7a6726572b3a072a065a7a8b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram379_run0 : Option (Grid 12) := box30328_29_gram379_run0Rows.map Grid.ofRows
private theorem box30328_29_gram379_run0_eq : (box30328_29_gram377_right.bind (run row30328Orientation.signs 32 0x80b6b086867580736073805260528730652063b8658782768765807360738653805287b063708730652063b882b66073865380526370652063b882b66073865363b8825386a082308073a8538753a8b032a06370a3b753b7807387536052b37053b7a6726572b3a072a065a7a8b5a0b5b0a5ba75)) = box30328_29_gram379_run0 := by decide +kernel

private def box30328_29_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram379_run0.bind (run row30328Orientation.signs 26 0x80b6b086867580736073805260528730652063b8658782768765807360738653805287b063708730652063b882b6607386538052))).map Grid.toRows)
private def box30328_29_gram379_run32 : Option (Grid 12) := box30328_29_gram379_run32Rows.map Grid.ofRows
private theorem box30328_29_gram379_run32_eq : (box30328_29_gram379_run0.bind (run row30328Orientation.signs 26 0x80b6b086867580736073805260528730652063b8658782768765807360738653805287b063708730652063b882b6607386538052)) = box30328_29_gram379_run32 := by decide +kernel

private theorem box30328_29_gram379_run : box30328_29_gram377_right.bind (run row30328Orientation.signs 58 0x80b6b086867580736073805260528730652063b8658782768765807360738653805287b063708730652063b882b66073865380526370652063b882b66073865363b8825386a082308073a8538753a8b032a06370a3b753b7807387536052b37053b7a6726572b3a072a065a7a8b5a0b5b0a5ba75) = box30328_29_gram379_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x80b6b086867580736073805260528730652063b8658782768765807360738653805287b063708730652063b882b66073865380526370652063b882b66073865363b8825386a082308073a8538753a8b032a06370a3b753b7807387536052b37053b7a6726572b3a072a065a7a8b5a0b5b0a5ba75 box30328_29_gram379_run0_eq (box30328_29_gram379_run32_eq)

def box30328_29_gram379 : Tree 12 := .close 58 0x80b6b086867580736073805260528730652063b8658782768765807360738653805287b063708730652063b882b66073865380526370652063b882b66073865363b8825386a082308073a8538753a8b032a06370a3b753b7807387536052b37053b7a6726572b3a072a065a7a8b5a0b5b0a5ba75
private theorem box30328_29_gram379_checked : box30328_29_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram377_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram379_run (by decide +kernel)

def box30328_29_gram377 : Tree 12 := .split 67 0xa051a1b0a0b5b052b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b073a372b052a051a1b0b3a0b2a032a0a0b5b0a5a372b052a051a1b0b2a032a0a0b5b0a5b052a051b2a0b0a5a172b0526052a051712071a56572a372a172a0723270725071502150 5 7 (-179373169228637) box30328_29_gram378 box30328_29_gram379
private theorem box30328_29_gram377_checked : box30328_29_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram373_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram377_run box30328_29_gram377_left_eq box30328_29_gram377_right_eq box30328_29_gram378_checked box30328_29_gram379_checked

def box30328_29_gram373 : Tree 12 := .split 3 0x637232707230 0 5 (130578416770589) box30328_29_gram374 box30328_29_gram377
theorem box30328_29_gram373_checked : box30328_29_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram359_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram373_run box30328_29_gram373_left_eq box30328_29_gram373_right_eq box30328_29_gram374_checked box30328_29_gram377_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
