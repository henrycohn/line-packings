module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram379_left.bind (run row30328Orientation.signs 4 0xba75637232707250))).map Grid.toRows)
private def box30328_30_gram380_run0 : Option (Grid 12) := box30328_30_gram380_run0Rows.map Grid.ofRows
private theorem box30328_30_gram380_run0_eq : (box30328_30_gram379_left.bind (run row30328Orientation.signs 4 0xba75637232707250)) = box30328_30_gram380_run0 := by decide +kernel

private theorem box30328_30_gram380_run : box30328_30_gram379_left.bind (run row30328Orientation.signs 4 0xba75637232707250) = box30328_30_gram380_run0 :=
  box30328_30_gram380_run0_eq

private def box30328_30_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram380_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram380_left : Option (Grid 12) := box30328_30_gram380_leftRows.map Grid.ofRows
private theorem box30328_30_gram380_left_eq : splitChild? row30328Orientation.signs box30328_30_gram380_run0 0 0 0 7 (108467895340888) false = box30328_30_gram380_left := by decide +kernel

private def box30328_30_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram380_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram380_right : Option (Grid 12) := box30328_30_gram380_rightRows.map Grid.ofRows
private theorem box30328_30_gram380_right_eq : splitChild? row30328Orientation.signs box30328_30_gram380_run0 0 0 0 7 (108467895340888) true = box30328_30_gram380_right := by decide +kernel

private theorem box30328_30_gram381_run : box30328_30_gram380_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram380_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram380_left

private def box30328_30_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram380_left 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram381_left : Option (Grid 12) := box30328_30_gram381_leftRows.map Grid.ofRows
private theorem box30328_30_gram381_left_eq : splitChild? row30328Orientation.signs box30328_30_gram380_left 0 0 0 5 (130922616308685) false = box30328_30_gram381_left := by decide +kernel

private def box30328_30_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram380_left 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram381_right : Option (Grid 12) := box30328_30_gram381_rightRows.map Grid.ofRows
private theorem box30328_30_gram381_right_eq : splitChild? row30328Orientation.signs box30328_30_gram380_left 0 0 0 5 (130922616308685) true = box30328_30_gram381_right := by decide +kernel

private def box30328_30_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram381_left.bind (run row30328Orientation.signs 17 0xb052b210b073b3a0b073b052b271a051b3a771a5a372a172a0723270725071502150))).map Grid.toRows)
private def box30328_30_gram382_run0 : Option (Grid 12) := box30328_30_gram382_run0Rows.map Grid.ofRows
private theorem box30328_30_gram382_run0_eq : (box30328_30_gram381_left.bind (run row30328Orientation.signs 17 0xb052b210b073b3a0b073b052b271a051b3a771a5a372a172a0723270725071502150)) = box30328_30_gram382_run0 := by decide +kernel

private theorem box30328_30_gram382_run : box30328_30_gram381_left.bind (run row30328Orientation.signs 17 0xb052b210b073b3a0b073b052b271a051b3a771a5a372a172a0723270725071502150) = box30328_30_gram382_run0 :=
  box30328_30_gram382_run0_eq

private def box30328_30_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram382_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram382_left : Option (Grid 12) := box30328_30_gram382_leftRows.map Grid.ofRows
private theorem box30328_30_gram382_left_eq : splitChild? row30328Orientation.signs box30328_30_gram382_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram382_left := by decide +kernel

private def box30328_30_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram382_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram382_right : Option (Grid 12) := box30328_30_gram382_rightRows.map Grid.ofRows
private theorem box30328_30_gram382_right_eq : splitChild? row30328Orientation.signs box30328_30_gram382_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram382_right := by decide +kernel

private def box30328_30_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram382_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram383_run0 : Option (Grid 12) := box30328_30_gram383_run0Rows.map Grid.ofRows
private theorem box30328_30_gram383_run0_eq : (box30328_30_gram382_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram383_run0 := by decide +kernel

private theorem box30328_30_gram383_run : box30328_30_gram382_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram383_run0 :=
  box30328_30_gram383_run0_eq

def box30328_30_gram383 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram383_checked : box30328_30_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram382_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram383_run (by decide +kernel)

private def box30328_30_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram382_right.bind (run row30328Orientation.signs 6 0x71a5b3a0a120a8b5a0b5ba75))).map Grid.toRows)
private def box30328_30_gram384_run0 : Option (Grid 12) := box30328_30_gram384_run0Rows.map Grid.ofRows
private theorem box30328_30_gram384_run0_eq : (box30328_30_gram382_right.bind (run row30328Orientation.signs 6 0x71a5b3a0a120a8b5a0b5ba75)) = box30328_30_gram384_run0 := by decide +kernel

private theorem box30328_30_gram384_run : box30328_30_gram382_right.bind (run row30328Orientation.signs 6 0x71a5b3a0a120a8b5a0b5ba75) = box30328_30_gram384_run0 :=
  box30328_30_gram384_run0_eq

private def box30328_30_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram384_run0 0 0 0 5 (125308936066736) false).map Grid.toRows)
private def box30328_30_gram384_left : Option (Grid 12) := box30328_30_gram384_leftRows.map Grid.ofRows
private theorem box30328_30_gram384_left_eq : splitChild? row30328Orientation.signs box30328_30_gram384_run0 0 0 0 5 (125308936066736) false = box30328_30_gram384_left := by decide +kernel

private def box30328_30_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram384_run0 0 0 0 5 (125308936066736) true).map Grid.toRows)
private def box30328_30_gram384_right : Option (Grid 12) := box30328_30_gram384_rightRows.map Grid.ofRows
private theorem box30328_30_gram384_right_eq : splitChild? row30328Orientation.signs box30328_30_gram384_run0 0 0 0 5 (125308936066736) true = box30328_30_gram384_right := by decide +kernel

private def box30328_30_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram384_left.bind (run row30328Orientation.signs 15 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a0512150))).map Grid.toRows)
private def box30328_30_gram385_run0 : Option (Grid 12) := box30328_30_gram385_run0Rows.map Grid.ofRows
private theorem box30328_30_gram385_run0_eq : (box30328_30_gram384_left.bind (run row30328Orientation.signs 15 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a0512150)) = box30328_30_gram385_run0 := by decide +kernel

private theorem box30328_30_gram385_run : box30328_30_gram384_left.bind (run row30328Orientation.signs 15 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a0512150) = box30328_30_gram385_run0 :=
  box30328_30_gram385_run0_eq

private def box30328_30_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram385_run0 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram385_left : Option (Grid 12) := box30328_30_gram385_leftRows.map Grid.ofRows
private theorem box30328_30_gram385_left_eq : splitChild? row30328Orientation.signs box30328_30_gram385_run0 0 0 0 7 (102854215098939) false = box30328_30_gram385_left := by decide +kernel

private def box30328_30_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram385_run0 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram385_right : Option (Grid 12) := box30328_30_gram385_rightRows.map Grid.ofRows
private theorem box30328_30_gram385_right_eq : splitChild? row30328Orientation.signs box30328_30_gram385_run0 0 0 0 7 (102854215098939) true = box30328_30_gram385_right := by decide +kernel

private def box30328_30_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram385_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b8658782767483a2538672a372873243b882b686534231b41063b843b8a2538253a372637265b086a053103210b073a853a6726572a372a0726072b3703270317072507120))).map Grid.toRows)
private def box30328_30_gram386_run0 : Option (Grid 12) := box30328_30_gram386_run0Rows.map Grid.ofRows
private theorem box30328_30_gram386_run0_eq : (box30328_30_gram385_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b8658782767483a2538672a372873243b882b686534231b41063b843b8a2538253a372637265b086a053103210b073a853a6726572a372a0726072b3703270317072507120)) = box30328_30_gram386_run0 := by decide +kernel

private def box30328_30_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram386_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b865878276))).map Grid.toRows)
private def box30328_30_gram386_run32 : Option (Grid 12) := box30328_30_gram386_run32Rows.map Grid.ofRows
private theorem box30328_30_gram386_run32_eq : (box30328_30_gram386_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b865878276)) = box30328_30_gram386_run32 := by decide +kernel

private def box30328_30_gram386_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram386_run32.bind (run row30328Orientation.signs 2 0xa64343a2))).map Grid.toRows)
private def box30328_30_gram386_run64 : Option (Grid 12) := box30328_30_gram386_run64Rows.map Grid.ofRows
private theorem box30328_30_gram386_run64_eq : (box30328_30_gram386_run32.bind (run row30328Orientation.signs 2 0xa64343a2)) = box30328_30_gram386_run64 := by decide +kernel

private theorem box30328_30_gram386_run : box30328_30_gram385_left.bind (run row30328Orientation.signs 66 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b8658782767483a2538672a372873243b882b686534231b41063b843b8a2538253a372637265b086a053103210b073a853a6726572a372a0726072b3703270317072507120) = box30328_30_gram386_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b8658782767483a2538672a372873243b882b686534231b41063b843b8a2538253a372637265b086a053103210b073a853a6726572a372a0726072b3703270317072507120 box30328_30_gram386_run0_eq (run_from_eq row30328Orientation.signs 32 2 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b865878276 box30328_30_gram386_run32_eq (box30328_30_gram386_run64_eq))

def box30328_30_gram386 : Tree 12 := .close 66 0xa64343a2a672a372a43264324271436142313150612064a963b8607372638653a253a48274825382438261726052a8328732a632763285326532a432427163b8658782767483a2538672a372873243b882b686534231b41063b843b8a2538253a372637265b086a053103210b073a853a6726572a372a0726072b3703270317072507120
private theorem box30328_30_gram386_checked : box30328_30_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram385_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram386_run (by decide +kernel)

private def box30328_30_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram385_right.bind (run row30328Orientation.signs 32 0xa28442a342838263a25343a2a48253824382a83242714231748063708730763063b880b682767483807360738672a372876260528732403163b843b882b665838653a2538253a372637265b086a03210a853a672607253703170725071507230))).map Grid.toRows)
private def box30328_30_gram387_run0 : Option (Grid 12) := box30328_30_gram387_run0Rows.map Grid.ofRows
private theorem box30328_30_gram387_run0_eq : (box30328_30_gram385_right.bind (run row30328Orientation.signs 32 0xa28442a342838263a25343a2a48253824382a83242714231748063708730763063b880b682767483807360738672a372876260528732403163b843b882b665838653a2538253a372637265b086a03210a853a672607253703170725071507230)) = box30328_30_gram387_run0 := by decide +kernel

private def box30328_30_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram387_run0.bind (run row30328Orientation.signs 16 0xa28442a342838263a25343a2a48253824382a832427142317480637087307630))).map Grid.toRows)
private def box30328_30_gram387_run32 : Option (Grid 12) := box30328_30_gram387_run32Rows.map Grid.ofRows
private theorem box30328_30_gram387_run32_eq : (box30328_30_gram387_run0.bind (run row30328Orientation.signs 16 0xa28442a342838263a25343a2a48253824382a832427142317480637087307630)) = box30328_30_gram387_run32 := by decide +kernel

private theorem box30328_30_gram387_run : box30328_30_gram385_right.bind (run row30328Orientation.signs 48 0xa28442a342838263a25343a2a48253824382a83242714231748063708730763063b880b682767483807360738672a372876260528732403163b843b882b665838653a2538253a372637265b086a03210a853a672607253703170725071507230) = box30328_30_gram387_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0xa28442a342838263a25343a2a48253824382a83242714231748063708730763063b880b682767483807360738672a372876260528732403163b843b882b665838653a2538253a372637265b086a03210a853a672607253703170725071507230 box30328_30_gram387_run0_eq (box30328_30_gram387_run32_eq)

def box30328_30_gram387 : Tree 12 := .close 48 0xa28442a342838263a25343a2a48253824382a83242714231748063708730763063b880b682767483807360738672a372876260528732403163b843b882b665838653a2538253a372637265b086a03210a853a672607253703170725071507230
private theorem box30328_30_gram387_checked : box30328_30_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram385_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram387_run (by decide +kernel)

def box30328_30_gram385 : Tree 12 := .split 15 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a0512150 0 7 (102854215098939) box30328_30_gram386 box30328_30_gram387
private theorem box30328_30_gram385_checked : box30328_30_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram384_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram385_run box30328_30_gram385_left_eq box30328_30_gram385_right_eq box30328_30_gram386_checked box30328_30_gram387_checked

private def box30328_30_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram384_right.bind (run row30328Orientation.signs 32 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8865386a063b88073a853875365b086a0637053b7605265a0b370b25031b7a0b5b0a58073a8538753a6726572a3726072b052a05153703270b250725071502150))).map Grid.toRows)
private def box30328_30_gram388_run0 : Option (Grid 12) := box30328_30_gram388_run0Rows.map Grid.ofRows
private theorem box30328_30_gram388_run0_eq : (box30328_30_gram384_right.bind (run row30328Orientation.signs 32 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8865386a063b88073a853875365b086a0637053b7605265a0b370b25031b7a0b5b0a58073a8538753a6726572a3726072b052a05153703270b250725071502150)) = box30328_30_gram388_run0 := by decide +kernel

private def box30328_30_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram388_run0.bind (run row30328Orientation.signs 32 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8))).map Grid.toRows)
private def box30328_30_gram388_run32 : Option (Grid 12) := box30328_30_gram388_run32Rows.map Grid.ofRows
private theorem box30328_30_gram388_run32_eq : (box30328_30_gram388_run0.bind (run row30328Orientation.signs 32 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8)) = box30328_30_gram388_run32 := by decide +kernel

private def box30328_30_gram388_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram388_run32.bind (run row30328Orientation.signs 11 0x80736073805287b063b8827680738653805287b06370))).map Grid.toRows)
private def box30328_30_gram388_run64 : Option (Grid 12) := box30328_30_gram388_run64Rows.map Grid.ofRows
private theorem box30328_30_gram388_run64_eq : (box30328_30_gram388_run32.bind (run row30328Orientation.signs 11 0x80736073805287b063b8827680738653805287b06370)) = box30328_30_gram388_run64 := by decide +kernel

private theorem box30328_30_gram388_run : box30328_30_gram384_right.bind (run row30328Orientation.signs 75 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8865386a063b88073a853875365b086a0637053b7605265a0b370b25031b7a0b5b0a58073a8538753a6726572a3726072b052a05153703270b250725071502150) = box30328_30_gram388_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8865386a063b88073a853875365b086a0637053b7605265a0b370b25031b7a0b5b0a58073a8538753a6726572a3726072b052a05153703270b250725071502150 box30328_30_gram388_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8 box30328_30_gram388_run32_eq (box30328_30_gram388_run64_eq))

private def box30328_30_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram388_run64 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram388_left : Option (Grid 12) := box30328_30_gram388_leftRows.map Grid.ofRows
private theorem box30328_30_gram388_left_eq : splitChild? row30328Orientation.signs box30328_30_gram388_run64 0 0 0 7 (102854215098939) false = box30328_30_gram388_left := by decide +kernel

private def box30328_30_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram388_run64 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram388_right : Option (Grid 12) := box30328_30_gram388_rightRows.map Grid.ofRows
private theorem box30328_30_gram388_right_eq : splitChild? row30328Orientation.signs box30328_30_gram388_run64 0 0 0 7 (102854215098939) true = box30328_30_gram388_right := by decide +kernel

private def box30328_30_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram388_left.bind (run row30328Orientation.signs 32 0x7063638260526370658782767685876565836073865382535382637260528732763285326532321063b865878276865382536370537032703170725087306520))).map Grid.toRows)
private def box30328_30_gram389_run0 : Option (Grid 12) := box30328_30_gram389_run0Rows.map Grid.ofRows
private theorem box30328_30_gram389_run0_eq : (box30328_30_gram388_left.bind (run row30328Orientation.signs 32 0x7063638260526370658782767685876565836073865382535382637260528732763285326532321063b865878276865382536370537032703170725087306520)) = box30328_30_gram389_run0 := by decide +kernel

private theorem box30328_30_gram389_run : box30328_30_gram388_left.bind (run row30328Orientation.signs 32 0x7063638260526370658782767685876565836073865382535382637260528732763285326532321063b865878276865382536370537032703170725087306520) = box30328_30_gram389_run0 :=
  box30328_30_gram389_run0_eq

def box30328_30_gram389 : Tree 12 := .close 32 0x7063638260526370658782767685876565836073865382535382637260528732763285326532321063b865878276865382536370537032703170725087306520
private theorem box30328_30_gram389_checked : box30328_30_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram388_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram389_run (by decide +kernel)

private def box30328_30_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram388_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram390_run0 : Option (Grid 12) := box30328_30_gram390_run0Rows.map Grid.ofRows
private theorem box30328_30_gram390_run0_eq : (box30328_30_gram388_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram390_run0 := by decide +kernel

private theorem box30328_30_gram390_run : box30328_30_gram388_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram390_run0 :=
  box30328_30_gram390_run0_eq

def box30328_30_gram390 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram390_checked : box30328_30_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram388_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram390_run (by decide +kernel)

def box30328_30_gram388 : Tree 12 := .split 75 0x80736073805287b063b8827680738653805287b063708730652082b66073865380528250652063b882b660738653805263708230652063b860738653652063b882b6607386536370652063b86073865363b8865363b8865386a063b88073a853875365b086a0637053b7605265a0b370b25031b7a0b5b0a58073a8538753a6726572a3726072b052a05153703270b250725071502150 0 7 (102854215098939) box30328_30_gram389 box30328_30_gram390
private theorem box30328_30_gram388_checked : box30328_30_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram384_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram388_run box30328_30_gram388_left_eq box30328_30_gram388_right_eq box30328_30_gram389_checked box30328_30_gram390_checked

def box30328_30_gram384 : Tree 12 := .split 6 0x71a5b3a0a120a8b5a0b5ba75 0 5 (125308936066736) box30328_30_gram385 box30328_30_gram388
private theorem box30328_30_gram384_checked : box30328_30_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram382_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram384_run box30328_30_gram384_left_eq box30328_30_gram384_right_eq box30328_30_gram385_checked box30328_30_gram388_checked

def box30328_30_gram382 : Tree 12 := .split 17 0xb052b210b073b3a0b073b052b271a051b3a771a5a372a172a0723270725071502150 5 7 (-199598293162056) box30328_30_gram383 box30328_30_gram384
private theorem box30328_30_gram382_checked : box30328_30_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram381_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram382_run box30328_30_gram382_left_eq box30328_30_gram382_right_eq box30328_30_gram383_checked box30328_30_gram384_checked

private def box30328_30_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram381_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram391_run0 : Option (Grid 12) := box30328_30_gram391_run0Rows.map Grid.ofRows
private theorem box30328_30_gram391_run0_eq : (box30328_30_gram381_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram391_run0 := by decide +kernel

private theorem box30328_30_gram391_run : box30328_30_gram381_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram391_run0 :=
  box30328_30_gram391_run0_eq

def box30328_30_gram391 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram391_checked : box30328_30_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram381_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram391_run (by decide +kernel)

def box30328_30_gram381 : Tree 12 := .split 0 0x0 0 5 (130922616308685) box30328_30_gram382 box30328_30_gram391
private theorem box30328_30_gram381_checked : box30328_30_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram380_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram381_run box30328_30_gram381_left_eq box30328_30_gram381_right_eq box30328_30_gram382_checked box30328_30_gram391_checked

private def box30328_30_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram380_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram392_run0 : Option (Grid 12) := box30328_30_gram392_run0Rows.map Grid.ofRows
private theorem box30328_30_gram392_run0_eq : (box30328_30_gram380_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram392_run0 := by decide +kernel

private theorem box30328_30_gram392_run : box30328_30_gram380_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram392_run0 :=
  box30328_30_gram392_run0_eq

def box30328_30_gram392 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram392_checked : box30328_30_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram380_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram392_run (by decide +kernel)

def box30328_30_gram380 : Tree 12 := .split 4 0xba75637232707250 0 7 (108467895340888) box30328_30_gram381 box30328_30_gram392
theorem box30328_30_gram380_checked : box30328_30_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram379_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram380_run box30328_30_gram380_left_eq box30328_30_gram380_right_eq box30328_30_gram381_checked box30328_30_gram392_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
