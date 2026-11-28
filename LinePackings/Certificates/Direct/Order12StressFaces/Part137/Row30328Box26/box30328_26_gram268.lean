module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram267_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram268_run0 : Option (Grid 12) := box30328_26_gram268_run0Rows.map Grid.ofRows
private theorem box30328_26_gram268_run0_eq : (box30328_26_gram267_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75)) = box30328_26_gram268_run0 := by decide +kernel

private theorem box30328_26_gram268_run : box30328_26_gram267_left.bind (run row30328Orientation.signs 4 0xa8b5a1b5b2a5ba75) = box30328_26_gram268_run0 :=
  box30328_26_gram268_run0_eq

private def box30328_26_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram268_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram268_left : Option (Grid 12) := box30328_26_gram268_leftRows.map Grid.ofRows
private theorem box30328_26_gram268_left_eq : splitChild? row30328Orientation.signs box30328_26_gram268_run0 0 0 0 7 (106910469005980) false = box30328_26_gram268_left := by decide +kernel

private def box30328_26_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram268_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram268_right : Option (Grid 12) := box30328_26_gram268_rightRows.map Grid.ofRows
private theorem box30328_26_gram268_right_eq : splitChild? row30328Orientation.signs box30328_26_gram268_run0 0 0 0 7 (106910469005980) true = box30328_26_gram268_right := by decide +kernel

private theorem box30328_26_gram269_run : box30328_26_gram268_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram268_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram268_left

private def box30328_26_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram268_left 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram269_left : Option (Grid 12) := box30328_26_gram269_leftRows.map Grid.ofRows
private theorem box30328_26_gram269_left_eq : splitChild? row30328Orientation.signs box30328_26_gram268_left 0 0 0 5 (129547090978453) false = box30328_26_gram269_left := by decide +kernel

private def box30328_26_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram268_left 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram269_right : Option (Grid 12) := box30328_26_gram269_rightRows.map Grid.ofRows
private theorem box30328_26_gram269_right_eq : splitChild? row30328Orientation.signs box30328_26_gram268_left 0 0 0 5 (129547090978453) true = box30328_26_gram269_right := by decide +kernel

private def box30328_26_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram269_left.bind (run row30328Orientation.signs 28 0xb370b073b3a0a372a072327072b5b250b073a051a1b0b3a0b073b052b3a0b210b073a051b3a0a120b0a5a372a072b052a051327072502150))).map Grid.toRows)
private def box30328_26_gram270_run0 : Option (Grid 12) := box30328_26_gram270_run0Rows.map Grid.ofRows
private theorem box30328_26_gram270_run0_eq : (box30328_26_gram269_left.bind (run row30328Orientation.signs 28 0xb370b073b3a0a372a072327072b5b250b073a051a1b0b3a0b073b052b3a0b210b073a051b3a0a120b0a5a372a072b052a051327072502150)) = box30328_26_gram270_run0 := by decide +kernel

private theorem box30328_26_gram270_run : box30328_26_gram269_left.bind (run row30328Orientation.signs 28 0xb370b073b3a0a372a072327072b5b250b073a051a1b0b3a0b073b052b3a0b210b073a051b3a0a120b0a5a372a072b052a051327072502150) = box30328_26_gram270_run0 :=
  box30328_26_gram270_run0_eq

private def box30328_26_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram270_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram270_left : Option (Grid 12) := box30328_26_gram270_leftRows.map Grid.ofRows
private theorem box30328_26_gram270_left_eq : splitChild? row30328Orientation.signs box30328_26_gram270_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram270_left := by decide +kernel

private def box30328_26_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram270_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram270_right : Option (Grid 12) := box30328_26_gram270_rightRows.map Grid.ofRows
private theorem box30328_26_gram270_right_eq : splitChild? row30328Orientation.signs box30328_26_gram270_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram270_right := by decide +kernel

private def box30328_26_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram270_left.bind (run row30328Orientation.signs 32 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b0637063b860738653653263b8865363b88653825365a2a6b0637063b853b7605286a0b3708230a0b5b0a5ba758073a8538753a6726572a37263726072537032707250))).map Grid.toRows)
private def box30328_26_gram271_run0 : Option (Grid 12) := box30328_26_gram271_run0Rows.map Grid.ofRows
private theorem box30328_26_gram271_run0_eq : (box30328_26_gram270_left.bind (run row30328Orientation.signs 32 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b0637063b860738653653263b8865363b88653825365a2a6b0637063b853b7605286a0b3708230a0b5b0a5ba758073a8538753a6726572a37263726072537032707250)) = box30328_26_gram271_run0 := by decide +kernel

private def box30328_26_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram271_run0.bind (run row30328Orientation.signs 32 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b06370))).map Grid.toRows)
private def box30328_26_gram271_run32 : Option (Grid 12) := box30328_26_gram271_run32Rows.map Grid.ofRows
private theorem box30328_26_gram271_run32_eq : (box30328_26_gram271_run0.bind (run row30328Orientation.signs 32 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b06370)) = box30328_26_gram271_run32 := by decide +kernel

private def box30328_26_gram271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram271_run32.bind (run row30328Orientation.signs 20 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750))).map Grid.toRows)
private def box30328_26_gram271_run64 : Option (Grid 12) := box30328_26_gram271_run64Rows.map Grid.ofRows
private theorem box30328_26_gram271_run64_eq : (box30328_26_gram271_run32.bind (run row30328Orientation.signs 20 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750)) = box30328_26_gram271_run64 := by decide +kernel

private theorem box30328_26_gram271_run : box30328_26_gram270_left.bind (run row30328Orientation.signs 84 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b0637063b860738653653263b8865363b88653825365a2a6b0637063b853b7605286a0b3708230a0b5b0a5ba758073a8538753a6726572a37263726072537032707250) = box30328_26_gram271_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b0637063b860738653653263b8865363b88653825365a2a6b0637063b853b7605286a0b3708230a0b5b0a5ba758073a8538753a6726572a37263726072537032707250 box30328_26_gram271_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b06370 box30328_26_gram271_run32_eq (box30328_26_gram271_run64_eq))

private def box30328_26_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram271_run64 0 0 0 5 (123887935485335) false).map Grid.toRows)
private def box30328_26_gram271_left : Option (Grid 12) := box30328_26_gram271_leftRows.map Grid.ofRows
private theorem box30328_26_gram271_left_eq : splitChild? row30328Orientation.signs box30328_26_gram271_run64 0 0 0 5 (123887935485335) false = box30328_26_gram271_left := by decide +kernel

private def box30328_26_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram271_run64 0 0 0 5 (123887935485335) true).map Grid.toRows)
private def box30328_26_gram271_right : Option (Grid 12) := box30328_26_gram271_rightRows.map Grid.ofRows
private theorem box30328_26_gram271_right_eq : splitChild? row30328Orientation.signs box30328_26_gram271_run64 0 0 0 5 (123887935485335) true = box30328_26_gram271_right := by decide +kernel

private def box30328_26_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram271_left.bind (run row30328Orientation.signs 8 0x70637682638286726052328082508520))).map Grid.toRows)
private def box30328_26_gram272_run0 : Option (Grid 12) := box30328_26_gram272_run0Rows.map Grid.ofRows
private theorem box30328_26_gram272_run0_eq : (box30328_26_gram271_left.bind (run row30328Orientation.signs 8 0x70637682638286726052328082508520)) = box30328_26_gram272_run0 := by decide +kernel

private theorem box30328_26_gram272_run : box30328_26_gram271_left.bind (run row30328Orientation.signs 8 0x70637682638286726052328082508520) = box30328_26_gram272_run0 :=
  box30328_26_gram272_run0_eq

def box30328_26_gram272 : Tree 12 := .close 8 0x70637682638286726052328082508520
private theorem box30328_26_gram272_checked : box30328_26_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram271_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram272_run (by decide +kernel)

private def box30328_26_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram271_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram273_run0 : Option (Grid 12) := box30328_26_gram273_run0Rows.map Grid.ofRows
private theorem box30328_26_gram273_run0_eq : (box30328_26_gram271_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram273_run0 := by decide +kernel

private theorem box30328_26_gram273_run : box30328_26_gram271_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram273_run0 :=
  box30328_26_gram273_run0_eq

def box30328_26_gram273 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram273_checked : box30328_26_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram271_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram273_run (by decide +kernel)

def box30328_26_gram271 : Tree 12 := .split 84 0x65878276807386728052875082508730827680738052875082508730827680738653805263708750873065208276807360738653805287508730652063b882b6807360738653805263708750652063b882b66073865380526370652063b882b66073865365b0637063b860738653653263b8865363b88653825365a2a6b0637063b853b7605286a0b3708230a0b5b0a5ba758073a8538753a6726572a37263726072537032707250 0 5 (123887935485335) box30328_26_gram272 box30328_26_gram273
private theorem box30328_26_gram271_checked : box30328_26_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram270_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram271_run box30328_26_gram271_left_eq box30328_26_gram271_right_eq box30328_26_gram272_checked box30328_26_gram273_checked

private def box30328_26_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram270_right.bind (run row30328Orientation.signs 6 0x8073875374b153b771a5ba75))).map Grid.toRows)
private def box30328_26_gram274_run0 : Option (Grid 12) := box30328_26_gram274_run0Rows.map Grid.ofRows
private theorem box30328_26_gram274_run0_eq : (box30328_26_gram270_right.bind (run row30328Orientation.signs 6 0x8073875374b153b771a5ba75)) = box30328_26_gram274_run0 := by decide +kernel

private theorem box30328_26_gram274_run : box30328_26_gram270_right.bind (run row30328Orientation.signs 6 0x8073875374b153b771a5ba75) = box30328_26_gram274_run0 :=
  box30328_26_gram274_run0_eq

private def box30328_26_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram274_run0 0 0 0 5 (123887935485335) false).map Grid.toRows)
private def box30328_26_gram274_left : Option (Grid 12) := box30328_26_gram274_leftRows.map Grid.ofRows
private theorem box30328_26_gram274_left_eq : splitChild? row30328Orientation.signs box30328_26_gram274_run0 0 0 0 5 (123887935485335) false = box30328_26_gram274_left := by decide +kernel

private def box30328_26_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram274_run0 0 0 0 5 (123887935485335) true).map Grid.toRows)
private def box30328_26_gram274_right : Option (Grid 12) := box30328_26_gram274_rightRows.map Grid.ofRows
private theorem box30328_26_gram274_right_eq : splitChild? row30328Orientation.signs box30328_26_gram274_run0 0 0 0 5 (123887935485335) true = box30328_26_gram274_right := by decide +kernel

private def box30328_26_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram274_left.bind (run row30328Orientation.signs 18 0x63b886a0a853a672a3726072321053b731b7b3708230712072b5a0b5b052a051b2502150))).map Grid.toRows)
private def box30328_26_gram275_run0 : Option (Grid 12) := box30328_26_gram275_run0Rows.map Grid.ofRows
private theorem box30328_26_gram275_run0_eq : (box30328_26_gram274_left.bind (run row30328Orientation.signs 18 0x63b886a0a853a672a3726072321053b731b7b3708230712072b5a0b5b052a051b2502150)) = box30328_26_gram275_run0 := by decide +kernel

private theorem box30328_26_gram275_run : box30328_26_gram274_left.bind (run row30328Orientation.signs 18 0x63b886a0a853a672a3726072321053b731b7b3708230712072b5a0b5b052a051b2502150) = box30328_26_gram275_run0 :=
  box30328_26_gram275_run0_eq

private def box30328_26_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram275_run0 0 0 0 7 (101251313512862) false).map Grid.toRows)
private def box30328_26_gram275_left : Option (Grid 12) := box30328_26_gram275_leftRows.map Grid.ofRows
private theorem box30328_26_gram275_left_eq : splitChild? row30328Orientation.signs box30328_26_gram275_run0 0 0 0 7 (101251313512862) false = box30328_26_gram275_left := by decide +kernel

private def box30328_26_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram275_run0 0 0 0 7 (101251313512862) true).map Grid.toRows)
private def box30328_26_gram275_right : Option (Grid 12) := box30328_26_gram275_rightRows.map Grid.ofRows
private theorem box30328_26_gram275_right_eq : splitChild? row30328Orientation.signs box30328_26_gram275_run0 0 0 0 7 (101251313512862) true = box30328_26_gram275_right := by decide +kernel

private def box30328_26_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram275_left.bind (run row30328Orientation.signs 25 0x876086508730763063b880b680736073865387626052653263b8658386538253637265b053203210b0736072317071207210))).map Grid.toRows)
private def box30328_26_gram276_run0 : Option (Grid 12) := box30328_26_gram276_run0Rows.map Grid.ofRows
private theorem box30328_26_gram276_run0_eq : (box30328_26_gram275_left.bind (run row30328Orientation.signs 25 0x876086508730763063b880b680736073865387626052653263b8658386538253637265b053203210b0736072317071207210)) = box30328_26_gram276_run0 := by decide +kernel

private theorem box30328_26_gram276_run : box30328_26_gram275_left.bind (run row30328Orientation.signs 25 0x876086508730763063b880b680736073865387626052653263b8658386538253637265b053203210b0736072317071207210) = box30328_26_gram276_run0 :=
  box30328_26_gram276_run0_eq

def box30328_26_gram276 : Tree 12 := .close 25 0x876086508730763063b880b680736073865387626052653263b8658386538253637265b053203210b0736072317071207210
private theorem box30328_26_gram276_checked : box30328_26_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram275_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram276_run (by decide +kernel)

private def box30328_26_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram275_right.bind (run row30328Orientation.signs 31 0x7086807676b560856583807385638653538263728762605287327632653263b882b672b5658386538253637265b0b25053203210b0736072317072507230))).map Grid.toRows)
private def box30328_26_gram277_run0 : Option (Grid 12) := box30328_26_gram277_run0Rows.map Grid.ofRows
private theorem box30328_26_gram277_run0_eq : (box30328_26_gram275_right.bind (run row30328Orientation.signs 31 0x7086807676b560856583807385638653538263728762605287327632653263b882b672b5658386538253637265b0b25053203210b0736072317072507230)) = box30328_26_gram277_run0 := by decide +kernel

private theorem box30328_26_gram277_run : box30328_26_gram275_right.bind (run row30328Orientation.signs 31 0x7086807676b560856583807385638653538263728762605287327632653263b882b672b5658386538253637265b0b25053203210b0736072317072507230) = box30328_26_gram277_run0 :=
  box30328_26_gram277_run0_eq

def box30328_26_gram277 : Tree 12 := .close 31 0x7086807676b560856583807385638653538263728762605287327632653263b882b672b5658386538253637265b0b25053203210b0736072317072507230
private theorem box30328_26_gram277_checked : box30328_26_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram275_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram277_run (by decide +kernel)

def box30328_26_gram275 : Tree 12 := .split 18 0x63b886a0a853a672a3726072321053b731b7b3708230712072b5a0b5b052a051b2502150 0 7 (101251313512862) box30328_26_gram276 box30328_26_gram277
private theorem box30328_26_gram275_checked : box30328_26_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram274_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram275_run box30328_26_gram275_left_eq box30328_26_gram275_right_eq box30328_26_gram276_checked box30328_26_gram277_checked

private def box30328_26_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram274_right.bind (run row30328Orientation.signs 32 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b865a286a0a853a2538253a3726372321080738753607242313170823043b853b731b772b571a5b370b250a1503120b410a0b5b0a5a6726572b0524251a0512150))).map Grid.toRows)
private def box30328_26_gram278_run0 : Option (Grid 12) := box30328_26_gram278_run0Rows.map Grid.ofRows
private theorem box30328_26_gram278_run0_eq : (box30328_26_gram274_right.bind (run row30328Orientation.signs 32 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b865a286a0a853a2538253a3726372321080738753607242313170823043b853b731b772b571a5b370b250a1503120b410a0b5b0a5a6726572b0524251a0512150)) = box30328_26_gram278_run0 := by decide +kernel

private def box30328_26_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram278_run0.bind (run row30328Orientation.signs 32 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b8))).map Grid.toRows)
private def box30328_26_gram278_run32 : Option (Grid 12) := box30328_26_gram278_run32Rows.map Grid.ofRows
private theorem box30328_26_gram278_run32_eq : (box30328_26_gram278_run0.bind (run row30328Orientation.signs 32 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b8)) = box30328_26_gram278_run32 := by decide +kernel

private def box30328_26_gram278_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram278_run32.bind (run row30328Orientation.signs 21 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a482))).map Grid.toRows)
private def box30328_26_gram278_run64 : Option (Grid 12) := box30328_26_gram278_run64Rows.map Grid.ofRows
private theorem box30328_26_gram278_run64_eq : (box30328_26_gram278_run32.bind (run row30328Orientation.signs 21 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a482)) = box30328_26_gram278_run64 := by decide +kernel

private theorem box30328_26_gram278_run : box30328_26_gram274_right.bind (run row30328Orientation.signs 85 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b865a286a0a853a2538253a3726372321080738753607242313170823043b853b731b772b571a5b370b250a1503120b410a0b5b0a5a6726572b0524251a0512150) = box30328_26_gram278_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b865a286a0a853a2538253a3726372321080738753607242313170823043b853b731b772b571a5b370b250a1503120b410a0b5b0a5a6726572b0524251a0512150 box30328_26_gram278_run0_eq (run_from_eq row30328Orientation.signs 32 21 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b8 box30328_26_gram278_run32_eq (box30328_26_gram278_run64_eq))

def box30328_26_gram278 : Tree 12 := .close 85 0xa372a342427174614361615031506520612064a963b86587728676857285876560738653a2538253a48274825382438263726052a8328732a632763285326532a432427163b86587827687657483a2538672a37287628732653263b882b665838653a253a37265b063b865a286a0a853a2538253a3726372321080738753607242313170823043b853b731b772b571a5b370b250a1503120b410a0b5b0a5a6726572b0524251a0512150
private theorem box30328_26_gram278_checked : box30328_26_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram274_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram278_run (by decide +kernel)

def box30328_26_gram274 : Tree 12 := .split 6 0x8073875374b153b771a5ba75 0 5 (123887935485335) box30328_26_gram275 box30328_26_gram278
private theorem box30328_26_gram274_checked : box30328_26_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram270_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram274_run box30328_26_gram274_left_eq box30328_26_gram274_right_eq box30328_26_gram275_checked box30328_26_gram278_checked

def box30328_26_gram270 : Tree 12 := .split 28 0xb370b073b3a0a372a072327072b5b250b073a051a1b0b3a0b073b052b3a0b210b073a051b3a0a120b0a5a372a072b052a051327072502150 5 7 (-198587027290023) box30328_26_gram271 box30328_26_gram274
private theorem box30328_26_gram270_checked : box30328_26_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram269_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram270_run box30328_26_gram270_left_eq box30328_26_gram270_right_eq box30328_26_gram271_checked box30328_26_gram274_checked

private def box30328_26_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram269_right.bind (run row30328Orientation.signs 18 0x53b7b370b0a5a051b3a0b0a5a672a372a172a0726072b052b271a0513270725071502150))).map Grid.toRows)
private def box30328_26_gram279_run0 : Option (Grid 12) := box30328_26_gram279_run0Rows.map Grid.ofRows
private theorem box30328_26_gram279_run0_eq : (box30328_26_gram269_right.bind (run row30328Orientation.signs 18 0x53b7b370b0a5a051b3a0b0a5a672a372a172a0726072b052b271a0513270725071502150)) = box30328_26_gram279_run0 := by decide +kernel

private theorem box30328_26_gram279_run : box30328_26_gram269_right.bind (run row30328Orientation.signs 18 0x53b7b370b0a5a051b3a0b0a5a672a372a172a0726072b052b271a0513270725071502150) = box30328_26_gram279_run0 :=
  box30328_26_gram279_run0_eq

private def box30328_26_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram279_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram279_left : Option (Grid 12) := box30328_26_gram279_leftRows.map Grid.ofRows
private theorem box30328_26_gram279_left_eq : splitChild? row30328Orientation.signs box30328_26_gram279_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram279_left := by decide +kernel

private def box30328_26_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram279_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram279_right : Option (Grid 12) := box30328_26_gram279_rightRows.map Grid.ofRows
private theorem box30328_26_gram279_right_eq : splitChild? row30328Orientation.signs box30328_26_gram279_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram279_right := by decide +kernel

private def box30328_26_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram279_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram280_run0 : Option (Grid 12) := box30328_26_gram280_run0Rows.map Grid.ofRows
private theorem box30328_26_gram280_run0_eq : (box30328_26_gram279_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram280_run0 := by decide +kernel

private theorem box30328_26_gram280_run : box30328_26_gram279_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram280_run0 :=
  box30328_26_gram280_run0_eq

def box30328_26_gram280 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram280_checked : box30328_26_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram280_run (by decide +kernel)

private def box30328_26_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram279_right.bind (run row30328Orientation.signs 32 0x807380528532827687658730652065878073607386728052873287b063b882b686728052873282b6865365a286a063b8a853a2538253a372637286a0321053b7a853a372a6b032a0b3703170823031b7a0b571a5b0a5ba758073875365725370))).map Grid.toRows)
private def box30328_26_gram281_run0 : Option (Grid 12) := box30328_26_gram281_run0Rows.map Grid.ofRows
private theorem box30328_26_gram281_run0_eq : (box30328_26_gram279_right.bind (run row30328Orientation.signs 32 0x807380528532827687658730652065878073607386728052873287b063b882b686728052873282b6865365a286a063b8a853a2538253a372637286a0321053b7a853a372a6b032a0b3703170823031b7a0b571a5b0a5ba758073875365725370)) = box30328_26_gram281_run0 := by decide +kernel

private def box30328_26_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram281_run0.bind (run row30328Orientation.signs 16 0x807380528532827687658730652065878073607386728052873287b063b882b6))).map Grid.toRows)
private def box30328_26_gram281_run32 : Option (Grid 12) := box30328_26_gram281_run32Rows.map Grid.ofRows
private theorem box30328_26_gram281_run32_eq : (box30328_26_gram281_run0.bind (run row30328Orientation.signs 16 0x807380528532827687658730652065878073607386728052873287b063b882b6)) = box30328_26_gram281_run32 := by decide +kernel

private theorem box30328_26_gram281_run : box30328_26_gram279_right.bind (run row30328Orientation.signs 48 0x807380528532827687658730652065878073607386728052873287b063b882b686728052873282b6865365a286a063b8a853a2538253a372637286a0321053b7a853a372a6b032a0b3703170823031b7a0b571a5b0a5ba758073875365725370) = box30328_26_gram281_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x807380528532827687658730652065878073607386728052873287b063b882b686728052873282b6865365a286a063b8a853a2538253a372637286a0321053b7a853a372a6b032a0b3703170823031b7a0b571a5b0a5ba758073875365725370 box30328_26_gram281_run0_eq (box30328_26_gram281_run32_eq)

def box30328_26_gram281 : Tree 12 := .close 48 0x807380528532827687658730652065878073607386728052873287b063b882b686728052873282b6865365a286a063b8a853a2538253a372637286a0321053b7a853a372a6b032a0b3703170823031b7a0b571a5b0a5ba758073875365725370
private theorem box30328_26_gram281_checked : box30328_26_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram281_run (by decide +kernel)

def box30328_26_gram279 : Tree 12 := .split 18 0x53b7b370b0a5a051b3a0b0a5a672a372a172a0726072b052b271a0513270725071502150 5 7 (-198587027290023) box30328_26_gram280 box30328_26_gram281
private theorem box30328_26_gram279_checked : box30328_26_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram269_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram279_run box30328_26_gram279_left_eq box30328_26_gram279_right_eq box30328_26_gram280_checked box30328_26_gram281_checked

def box30328_26_gram269 : Tree 12 := .split 0 0x0 0 5 (129547090978453) box30328_26_gram270 box30328_26_gram279
private theorem box30328_26_gram269_checked : box30328_26_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram269_run box30328_26_gram269_left_eq box30328_26_gram269_right_eq box30328_26_gram270_checked box30328_26_gram279_checked

private def box30328_26_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram268_right.bind (run row30328Orientation.signs 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a26572a372a072327072507230))).map Grid.toRows)
private def box30328_26_gram282_run0 : Option (Grid 12) := box30328_26_gram282_run0Rows.map Grid.ofRows
private theorem box30328_26_gram282_run0_eq : (box30328_26_gram268_right.bind (run row30328Orientation.signs 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a26572a372a072327072507230)) = box30328_26_gram282_run0 := by decide +kernel

private theorem box30328_26_gram282_run : box30328_26_gram268_right.bind (run row30328Orientation.signs 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a26572a372a072327072507230) = box30328_26_gram282_run0 :=
  box30328_26_gram282_run0_eq

private def box30328_26_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram282_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram282_left : Option (Grid 12) := box30328_26_gram282_leftRows.map Grid.ofRows
private theorem box30328_26_gram282_left_eq : splitChild? row30328Orientation.signs box30328_26_gram282_run0 0 0 0 5 (129547090978453) false = box30328_26_gram282_left := by decide +kernel

private def box30328_26_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram282_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram282_right : Option (Grid 12) := box30328_26_gram282_rightRows.map Grid.ofRows
private theorem box30328_26_gram282_right_eq : splitChild? row30328Orientation.signs box30328_26_gram282_run0 0 0 0 5 (129547090978453) true = box30328_26_gram282_right := by decide +kernel

private def box30328_26_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram282_left.bind (run row30328Orientation.signs 13 0x63706372605265b065a0b370a6726572a372a072b052a0517250))).map Grid.toRows)
private def box30328_26_gram283_run0 : Option (Grid 12) := box30328_26_gram283_run0Rows.map Grid.ofRows
private theorem box30328_26_gram283_run0_eq : (box30328_26_gram282_left.bind (run row30328Orientation.signs 13 0x63706372605265b065a0b370a6726572a372a072b052a0517250)) = box30328_26_gram283_run0 := by decide +kernel

private theorem box30328_26_gram283_run : box30328_26_gram282_left.bind (run row30328Orientation.signs 13 0x63706372605265b065a0b370a6726572a372a072b052a0517250) = box30328_26_gram283_run0 :=
  box30328_26_gram283_run0_eq

private def box30328_26_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram283_run0 0 0 5 7 (-198587027290023) false).map Grid.toRows)
private def box30328_26_gram283_left : Option (Grid 12) := box30328_26_gram283_leftRows.map Grid.ofRows
private theorem box30328_26_gram283_left_eq : splitChild? row30328Orientation.signs box30328_26_gram283_run0 0 0 5 7 (-198587027290023) false = box30328_26_gram283_left := by decide +kernel

private def box30328_26_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram283_run0 0 0 5 7 (-198587027290023) true).map Grid.toRows)
private def box30328_26_gram283_right : Option (Grid 12) := box30328_26_gram283_rightRows.map Grid.ofRows
private theorem box30328_26_gram283_right_eq : splitChild? row30328Orientation.signs box30328_26_gram283_run0 0 0 5 7 (-198587027290023) true = box30328_26_gram283_right := by decide +kernel

private def box30328_26_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram283_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram284_run0 : Option (Grid 12) := box30328_26_gram284_run0Rows.map Grid.ofRows
private theorem box30328_26_gram284_run0_eq : (box30328_26_gram283_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram284_run0 := by decide +kernel

private theorem box30328_26_gram284_run : box30328_26_gram283_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram284_run0 :=
  box30328_26_gram284_run0_eq

def box30328_26_gram284 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram284_checked : box30328_26_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram283_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram284_run (by decide +kernel)

private def box30328_26_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram283_right.bind (run row30328Orientation.signs 23 0x6073605263b8658386536370652063b86073865363b8865363a26052a6b086a053b7ba758073a853875365725370))).map Grid.toRows)
private def box30328_26_gram285_run0 : Option (Grid 12) := box30328_26_gram285_run0Rows.map Grid.ofRows
private theorem box30328_26_gram285_run0_eq : (box30328_26_gram283_right.bind (run row30328Orientation.signs 23 0x6073605263b8658386536370652063b86073865363b8865363a26052a6b086a053b7ba758073a853875365725370)) = box30328_26_gram285_run0 := by decide +kernel

private theorem box30328_26_gram285_run : box30328_26_gram283_right.bind (run row30328Orientation.signs 23 0x6073605263b8658386536370652063b86073865363b8865363a26052a6b086a053b7ba758073a853875365725370) = box30328_26_gram285_run0 :=
  box30328_26_gram285_run0_eq

def box30328_26_gram285 : Tree 12 := .close 23 0x6073605263b8658386536370652063b86073865363b8865363a26052a6b086a053b7ba758073a853875365725370
private theorem box30328_26_gram285_checked : box30328_26_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram285_run (by decide +kernel)

def box30328_26_gram283 : Tree 12 := .split 13 0x63706372605265b065a0b370a6726572a372a072b052a0517250 5 7 (-198587027290023) box30328_26_gram284 box30328_26_gram285
private theorem box30328_26_gram283_checked : box30328_26_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram282_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram283_run box30328_26_gram283_left_eq box30328_26_gram283_right_eq box30328_26_gram284_checked box30328_26_gram285_checked

private def box30328_26_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram282_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram286_run0 : Option (Grid 12) := box30328_26_gram286_run0Rows.map Grid.ofRows
private theorem box30328_26_gram286_run0_eq : (box30328_26_gram282_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram286_run0 := by decide +kernel

private theorem box30328_26_gram286_run : box30328_26_gram282_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram286_run0 :=
  box30328_26_gram286_run0_eq

def box30328_26_gram286 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram286_checked : box30328_26_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram282_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram286_run (by decide +kernel)

def box30328_26_gram282 : Tree 12 := .split 15 0xb073a1b0b3a0b2a0b073b0526052a051b3a26572a372a072327072507230 0 5 (129547090978453) box30328_26_gram283 box30328_26_gram286
private theorem box30328_26_gram282_checked : box30328_26_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram282_run box30328_26_gram282_left_eq box30328_26_gram282_right_eq box30328_26_gram283_checked box30328_26_gram286_checked

def box30328_26_gram268 : Tree 12 := .split 4 0xa8b5a1b5b2a5ba75 0 7 (106910469005980) box30328_26_gram269 box30328_26_gram282
theorem box30328_26_gram268_checked : box30328_26_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram268_run box30328_26_gram268_left_eq box30328_26_gram268_right_eq box30328_26_gram269_checked box30328_26_gram282_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
