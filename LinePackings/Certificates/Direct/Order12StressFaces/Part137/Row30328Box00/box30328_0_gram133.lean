module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram132_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_0_gram133_run0 : Option (Grid 12) := box30328_0_gram133_run0Rows.map Grid.ofRows
private theorem box30328_0_gram133_run0_eq : (box30328_0_gram132_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_0_gram133_run0 := by decide +kernel

private theorem box30328_0_gram133_run : box30328_0_gram132_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_0_gram133_run0 :=
  box30328_0_gram133_run0_eq

private def box30328_0_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram133_run0 0 0 0 5 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram133_left : Option (Grid 12) := box30328_0_gram133_leftRows.map Grid.ofRows
private theorem box30328_0_gram133_left_eq : splitChild? row30328Orientation.signs box30328_0_gram133_run0 0 0 0 5 (180177260714721) false = box30328_0_gram133_left := by decide +kernel

private def box30328_0_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram133_run0 0 0 0 5 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram133_right : Option (Grid 12) := box30328_0_gram133_rightRows.map Grid.ofRows
private theorem box30328_0_gram133_right_eq : splitChild? row30328Orientation.signs box30328_0_gram133_run0 0 0 0 5 (180177260714721) true = box30328_0_gram133_right := by decide +kernel

private def box30328_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram133_left.bind (run row30328Orientation.signs 3 0x6120b2a12150))).map Grid.toRows)
private def box30328_0_gram134_run0 : Option (Grid 12) := box30328_0_gram134_run0Rows.map Grid.ofRows
private theorem box30328_0_gram134_run0_eq : (box30328_0_gram133_left.bind (run row30328Orientation.signs 3 0x6120b2a12150)) = box30328_0_gram134_run0 := by decide +kernel

private theorem box30328_0_gram134_run : box30328_0_gram133_left.bind (run row30328Orientation.signs 3 0x6120b2a12150) = box30328_0_gram134_run0 :=
  box30328_0_gram134_run0_eq

private def box30328_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram134_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram134_left : Option (Grid 12) := box30328_0_gram134_leftRows.map Grid.ofRows
private theorem box30328_0_gram134_left_eq : splitChild? row30328Orientation.signs box30328_0_gram134_run0 0 0 0 7 (84995899205686) false = box30328_0_gram134_left := by decide +kernel

private def box30328_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram134_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram134_right : Option (Grid 12) := box30328_0_gram134_rightRows.map Grid.ofRows
private theorem box30328_0_gram134_right_eq : splitChild? row30328Orientation.signs box30328_0_gram134_run0 0 0 0 7 (84995899205686) true = box30328_0_gram134_right := by decide +kernel

private theorem box30328_0_gram135_run : box30328_0_gram134_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram134_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram134_left

private def box30328_0_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram134_left 0 0 5 7 (-180786536532919) false).map Grid.toRows)
private def box30328_0_gram135_left : Option (Grid 12) := box30328_0_gram135_leftRows.map Grid.ofRows
private theorem box30328_0_gram135_left_eq : splitChild? row30328Orientation.signs box30328_0_gram134_left 0 0 5 7 (-180786536532919) false = box30328_0_gram135_left := by decide +kernel

private def box30328_0_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram134_left 0 0 5 7 (-180786536532919) true).map Grid.toRows)
private def box30328_0_gram135_right : Option (Grid 12) := box30328_0_gram135_rightRows.map Grid.ofRows
private theorem box30328_0_gram135_right_eq : splitChild? row30328Orientation.signs box30328_0_gram134_left 0 0 5 7 (-180786536532919) true = box30328_0_gram135_right := by decide +kernel

private def box30328_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram135_left.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b071b072a032a0a37092a672b5a0b571a5b0a5a6726372b052a051a6b0a1b0b2a072a0327072b5a0b5b0a5b0a2a0726072b052b2a1a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram136_run0 : Option (Grid 12) := box30328_0_gram136_run0Rows.map Grid.ofRows
private theorem box30328_0_gram136_run0_eq : (box30328_0_gram135_left.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b071b072a032a0a37092a672b5a0b571a5b0a5a6726372b052a051a6b0a1b0b2a072a0327072b5a0b5b0a5b0a2a0726072b052b2a1a051a8b572b5a1b5b2a5ba75)) = box30328_0_gram136_run0 := by decide +kernel

private def box30328_0_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram136_run0.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b0))).map Grid.toRows)
private def box30328_0_gram136_run32 : Option (Grid 12) := box30328_0_gram136_run32Rows.map Grid.ofRows
private theorem box30328_0_gram136_run32_eq : (box30328_0_gram136_run0.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b0)) = box30328_0_gram136_run32 := by decide +kernel

private def box30328_0_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram136_run32.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2))).map Grid.toRows)
private def box30328_0_gram136_run64 : Option (Grid 12) := box30328_0_gram136_run64Rows.map Grid.ofRows
private theorem box30328_0_gram136_run64_eq : (box30328_0_gram136_run32.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2)) = box30328_0_gram136_run64 := by decide +kernel

private def box30328_0_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram136_run64.bind (run row30328Orientation.signs 17 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b2))).map Grid.toRows)
private def box30328_0_gram136_run96 : Option (Grid 12) := box30328_0_gram136_run96Rows.map Grid.ofRows
private theorem box30328_0_gram136_run96_eq : (box30328_0_gram136_run64.bind (run row30328Orientation.signs 17 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b2)) = box30328_0_gram136_run96 := by decide +kernel

private theorem box30328_0_gram136_run : box30328_0_gram135_left.bind (run row30328Orientation.signs 113 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b071b072a032a0a37092a672b5a0b571a5b0a5a6726372b052a051a6b0a1b0b2a072a0327072b5a0b5b0a5b0a2a0726072b052b2a1a051a8b572b5a1b5b2a5ba75) = box30328_0_gram136_run96 :=
  run_from_eq row30328Orientation.signs 32 81 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b071b072a032a0a37092a672b5a0b571a5b0a5a6726372b052a051a6b0a1b0b2a072a0327072b5a0b5b0a5b0a2a0726072b052b2a1a051a8b572b5a1b5b2a5ba75 box30328_0_gram136_run0_eq (run_from_eq row30328Orientation.signs 32 49 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b0 box30328_0_gram136_run32_eq (run_from_eq row30328Orientation.signs 32 17 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2 box30328_0_gram136_run64_eq (box30328_0_gram136_run96_eq)))

def box30328_0_gram136 : Tree 12 := .close 113 0x9872876287329271984172a032a0813082b680b69276917681948653a253825365b297a2a3726172a0726072b052b07171b086a0b2a063b853b7927691762176867382738073a8538753a25397a272a032a0b3706370531061a963b853b792a6b3a2a672a37291726172a0726072b05286b1a051ba21a6b0a1b071b0b2a072a032a0317031b792a697a2b3a2a3726172a0726072b052b271b071a051ba21a6b0a1b071b072a032a0a37092a672b5a0b571a5b0a5a6726372b052a051a6b0a1b0b2a072a0327072b5a0b5b0a5b0a2a0726072b052b2a1a051a8b572b5a1b5b2a5ba75
private theorem box30328_0_gram136_checked : box30328_0_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram136_run (by decide +kernel)

private def box30328_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram135_right.bind (run row30328Orientation.signs 32 0x762172a0a270716061a921769172a051a6b0a1b0b17061a997a2a672a17291726172a0726072b052b271b071a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a0712092a672b571a5b0a5a1b2a672a072b052b2a1a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram137_run0 : Option (Grid 12) := box30328_0_gram137_run0Rows.map Grid.ofRows
private theorem box30328_0_gram137_run0_eq : (box30328_0_gram135_right.bind (run row30328Orientation.signs 32 0x762172a0a270716061a921769172a051a6b0a1b0b17061a997a2a672a17291726172a0726072b052b271b071a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a0712092a672b571a5b0a5a1b2a672a072b052b2a1a05172b5a1b5b2a5ba75)) = box30328_0_gram137_run0 := by decide +kernel

private def box30328_0_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram137_run0.bind (run row30328Orientation.signs 22 0x762172a0a270716061a921769172a051a6b0a1b0b17061a997a2a672a17291726172a0726072b052b271b071))).map Grid.toRows)
private def box30328_0_gram137_run32 : Option (Grid 12) := box30328_0_gram137_run32Rows.map Grid.ofRows
private theorem box30328_0_gram137_run32_eq : (box30328_0_gram137_run0.bind (run row30328Orientation.signs 22 0x762172a0a270716061a921769172a051a6b0a1b0b17061a997a2a672a17291726172a0726072b052b271b071)) = box30328_0_gram137_run32 := by decide +kernel

private theorem box30328_0_gram137_run : box30328_0_gram135_right.bind (run row30328Orientation.signs 54 0x762172a0a270716061a921769172a051a6b0a1b0b17061a997a2a672a17291726172a0726072b052b271b071a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a0712092a672b571a5b0a5a1b2a672a072b052b2a1a05172b5a1b5b2a5ba75) = box30328_0_gram137_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x762172a0a270716061a921769172a051a6b0a1b0b17061a997a2a672a17291726172a0726072b052b271b071a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a0712092a672b571a5b0a5a1b2a672a072b052b2a1a05172b5a1b5b2a5ba75 box30328_0_gram137_run0_eq (box30328_0_gram137_run32_eq)

def box30328_0_gram137 : Tree 12 := .close 54 0x762172a0a270716061a921769172a051a6b0a1b0b17061a997a2a672a17291726172a0726072b052b271b071a051a1b071b072a0a670217072b571a597a2a0726072b052b271b071a051a1b072a0712092a672b571a5b0a5a1b2a672a072b052b2a1a05172b5a1b5b2a5ba75
private theorem box30328_0_gram137_checked : box30328_0_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram137_run (by decide +kernel)

def box30328_0_gram135 : Tree 12 := .split 0 0x0 5 7 (-180786536532919) box30328_0_gram136 box30328_0_gram137
private theorem box30328_0_gram135_checked : box30328_0_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram135_run box30328_0_gram135_left_eq box30328_0_gram135_right_eq box30328_0_gram136_checked box30328_0_gram137_checked

private def box30328_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram134_right.bind (run row30328Orientation.signs 4 0xa0b5b052b0a5a073))).map Grid.toRows)
private def box30328_0_gram138_run0 : Option (Grid 12) := box30328_0_gram138_run0Rows.map Grid.ofRows
private theorem box30328_0_gram138_run0_eq : (box30328_0_gram134_right.bind (run row30328Orientation.signs 4 0xa0b5b052b0a5a073)) = box30328_0_gram138_run0 := by decide +kernel

private theorem box30328_0_gram138_run : box30328_0_gram134_right.bind (run row30328Orientation.signs 4 0xa0b5b052b0a5a073) = box30328_0_gram138_run0 :=
  box30328_0_gram138_run0_eq

private def box30328_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram138_run0 0 0 5 7 (-180786536532919) false).map Grid.toRows)
private def box30328_0_gram138_left : Option (Grid 12) := box30328_0_gram138_leftRows.map Grid.ofRows
private theorem box30328_0_gram138_left_eq : splitChild? row30328Orientation.signs box30328_0_gram138_run0 0 0 5 7 (-180786536532919) false = box30328_0_gram138_left := by decide +kernel

private def box30328_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram138_run0 0 0 5 7 (-180786536532919) true).map Grid.toRows)
private def box30328_0_gram138_right : Option (Grid 12) := box30328_0_gram138_rightRows.map Grid.ofRows
private theorem box30328_0_gram138_right_eq : splitChild? row30328Orientation.signs box30328_0_gram138_run0 0 0 5 7 (-180786536532919) true = box30328_0_gram138_right := by decide +kernel

private def box30328_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram138_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram139_run0 : Option (Grid 12) := box30328_0_gram139_run0Rows.map Grid.ofRows
private theorem box30328_0_gram139_run0_eq : (box30328_0_gram138_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram139_run0 := by decide +kernel

private theorem box30328_0_gram139_run : box30328_0_gram138_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram139_run0 :=
  box30328_0_gram139_run0_eq

def box30328_0_gram139 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram139_checked : box30328_0_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram139_run (by decide +kernel)

private def box30328_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram138_right.bind (run row30328Orientation.signs 32 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a03270a8b572b5a0b5b2a5b0a5ba75b052b2a0))).map Grid.toRows)
private def box30328_0_gram140_run0 : Option (Grid 12) := box30328_0_gram140_run0Rows.map Grid.ofRows
private theorem box30328_0_gram140_run0_eq : (box30328_0_gram138_right.bind (run row30328Orientation.signs 32 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a03270a8b572b5a0b5b2a5b0a5ba75b052b2a0)) = box30328_0_gram140_run0 := by decide +kernel

private def box30328_0_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram140_run0.bind (run row30328Orientation.signs 32 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5))).map Grid.toRows)
private def box30328_0_gram140_run32 : Option (Grid 12) := box30328_0_gram140_run32Rows.map Grid.ofRows
private theorem box30328_0_gram140_run32_eq : (box30328_0_gram140_run0.bind (run row30328Orientation.signs 32 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5)) = box30328_0_gram140_run32 := by decide +kernel

private def box30328_0_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram140_run32.bind (run row30328Orientation.signs 13 0x852082b68673807382538762805272a032a0637063b882b68253))).map Grid.toRows)
private def box30328_0_gram140_run64 : Option (Grid 12) := box30328_0_gram140_run64Rows.map Grid.ofRows
private theorem box30328_0_gram140_run64_eq : (box30328_0_gram140_run32.bind (run row30328Orientation.signs 13 0x852082b68673807382538762805272a032a0637063b882b68253)) = box30328_0_gram140_run64 := by decide +kernel

private theorem box30328_0_gram140_run : box30328_0_gram138_right.bind (run row30328Orientation.signs 77 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a03270a8b572b5a0b5b2a5b0a5ba75b052b2a0) = box30328_0_gram140_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a03270a8b572b5a0b5b2a5b0a5ba75b052b2a0 box30328_0_gram140_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5 box30328_0_gram140_run32_eq (box30328_0_gram140_run64_eq))

def box30328_0_gram140 : Tree 12 := .close 77 0x852082b68673807382538762805272a032a0637063b882b68253b3a2a372a051a1b082a032a086708230a0b5b0a58073a8538753a37232a05310a37272a032a03170a37231726072b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a03270a8b572b5a0b5b2a5b0a5ba75b052b2a0
private theorem box30328_0_gram140_checked : box30328_0_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram140_run (by decide +kernel)

def box30328_0_gram138 : Tree 12 := .split 4 0xa0b5b052b0a5a073 5 7 (-180786536532919) box30328_0_gram139 box30328_0_gram140
private theorem box30328_0_gram138_checked : box30328_0_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram138_run box30328_0_gram138_left_eq box30328_0_gram138_right_eq box30328_0_gram139_checked box30328_0_gram140_checked

def box30328_0_gram134 : Tree 12 := .split 3 0x6120b2a12150 0 7 (84995899205686) box30328_0_gram135 box30328_0_gram138
private theorem box30328_0_gram134_checked : box30328_0_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram134_run box30328_0_gram134_left_eq box30328_0_gram134_right_eq box30328_0_gram135_checked box30328_0_gram138_checked

private def box30328_0_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram133_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_0_gram141_run0 : Option (Grid 12) := box30328_0_gram141_run0Rows.map Grid.ofRows
private theorem box30328_0_gram141_run0_eq : (box30328_0_gram133_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_0_gram141_run0 := by decide +kernel

private theorem box30328_0_gram141_run : box30328_0_gram133_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_0_gram141_run0 :=
  box30328_0_gram141_run0_eq

private def box30328_0_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram141_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram141_left : Option (Grid 12) := box30328_0_gram141_leftRows.map Grid.ofRows
private theorem box30328_0_gram141_left_eq : splitChild? row30328Orientation.signs box30328_0_gram141_run0 0 0 0 7 (84995899205686) false = box30328_0_gram141_left := by decide +kernel

private def box30328_0_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram141_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram141_right : Option (Grid 12) := box30328_0_gram141_rightRows.map Grid.ofRows
private theorem box30328_0_gram141_right_eq : splitChild? row30328Orientation.signs box30328_0_gram141_run0 0 0 0 7 (84995899205686) true = box30328_0_gram141_right := by decide +kernel

private theorem box30328_0_gram142_run : box30328_0_gram141_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram141_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram141_left

private def box30328_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram141_left 0 0 5 7 (-180786536532919) false).map Grid.toRows)
private def box30328_0_gram142_left : Option (Grid 12) := box30328_0_gram142_leftRows.map Grid.ofRows
private theorem box30328_0_gram142_left_eq : splitChild? row30328Orientation.signs box30328_0_gram141_left 0 0 5 7 (-180786536532919) false = box30328_0_gram142_left := by decide +kernel

private def box30328_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram141_left 0 0 5 7 (-180786536532919) true).map Grid.toRows)
private def box30328_0_gram142_right : Option (Grid 12) := box30328_0_gram142_rightRows.map Grid.ofRows
private theorem box30328_0_gram142_right_eq : splitChild? row30328Orientation.signs box30328_0_gram141_left 0 0 5 7 (-180786536532919) true = box30328_0_gram142_right := by decide +kernel

private def box30328_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram142_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram143_run0 : Option (Grid 12) := box30328_0_gram143_run0Rows.map Grid.ofRows
private theorem box30328_0_gram143_run0_eq : (box30328_0_gram142_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram143_run0 := by decide +kernel

private theorem box30328_0_gram143_run : box30328_0_gram142_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram143_run0 :=
  box30328_0_gram143_run0_eq

def box30328_0_gram143 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram143_checked : box30328_0_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram143_run (by decide +kernel)

private def box30328_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram142_right.bind (run row30328Orientation.signs 32 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0b2a072a0b0a2a0b1b07192a672b5a0b571a5b0a2a672a0b1a1b0b2a0a0b5b0a5b0a26372a0b1b2a1a1b03270721021ba72b5a0b571a5a1b2b052b2a1b0a5ba75))).map Grid.toRows)
private def box30328_0_gram144_run0 : Option (Grid 12) := box30328_0_gram144_run0Rows.map Grid.ofRows
private theorem box30328_0_gram144_run0_eq : (box30328_0_gram142_right.bind (run row30328Orientation.signs 32 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0b2a072a0b0a2a0b1b07192a672b5a0b571a5b0a2a672a0b1a1b0b2a0a0b5b0a5b0a26372a0b1b2a1a1b03270721021ba72b5a0b571a5a1b2b052b2a1b0a5ba75)) = box30328_0_gram144_run0 := by decide +kernel

private def box30328_0_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram144_run0.bind (run row30328Orientation.signs 32 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0))).map Grid.toRows)
private def box30328_0_gram144_run32 : Option (Grid 12) := box30328_0_gram144_run32Rows.map Grid.ofRows
private theorem box30328_0_gram144_run32_eq : (box30328_0_gram144_run0.bind (run row30328Orientation.signs 32 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0)) = box30328_0_gram144_run32 := by decide +kernel

private def box30328_0_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram144_run32.bind (run row30328Orientation.signs 32 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21))).map Grid.toRows)
private def box30328_0_gram144_run64 : Option (Grid 12) := box30328_0_gram144_run64Rows.map Grid.ofRows
private theorem box30328_0_gram144_run64_eq : (box30328_0_gram144_run32.bind (run row30328Orientation.signs 32 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21)) = box30328_0_gram144_run64 := by decide +kernel

private def box30328_0_gram144_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram144_run64.bind (run row30328Orientation.signs 30 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5))).map Grid.toRows)
private def box30328_0_gram144_run96 : Option (Grid 12) := box30328_0_gram144_run96Rows.map Grid.ofRows
private theorem box30328_0_gram144_run96_eq : (box30328_0_gram144_run64.bind (run row30328Orientation.signs 30 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5)) = box30328_0_gram144_run96 := by decide +kernel

private theorem box30328_0_gram144_run : box30328_0_gram142_right.bind (run row30328Orientation.signs 126 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0b2a072a0b0a2a0b1b07192a672b5a0b571a5b0a2a672a0b1a1b0b2a0a0b5b0a5b0a26372a0b1b2a1a1b03270721021ba72b5a0b571a5a1b2b052b2a1b0a5ba75) = box30328_0_gram144_run96 :=
  run_from_eq row30328Orientation.signs 32 94 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0b2a072a0b0a2a0b1b07192a672b5a0b571a5b0a2a672a0b1a1b0b2a0a0b5b0a5b0a26372a0b1b2a1a1b03270721021ba72b5a0b571a5a1b2b052b2a1b0a5ba75 box30328_0_gram144_run0_eq (run_from_eq row30328Orientation.signs 32 62 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0 box30328_0_gram144_run32_eq (run_from_eq row30328Orientation.signs 32 30 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21 box30328_0_gram144_run64_eq (box30328_0_gram144_run96_eq)))

def box30328_0_gram144 : Tree 12 := .close 126 0x658386736532637076306510321061a963b853b72176b3a586738753b3a2a37260726071ba21a6b0a1b0b2a072a05310321061a963b853b72176a2b5b1a586738753b0a291726172a072a0b1b071a6b0a1b0b2a072a0637031707160b310531061a963b853b7a2b5b1a586738753b0a291723172a0726072a0b1ba21a6b0a1b0b2a072a063703270b310531021ba53b797a2b3a2b0a2a3723172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a672a072a0b1b071a1b071b0b2a072a0b0a2a0b1b07192a672b5a0b571a5b0a2a672a0b1a1b0b2a0a0b5b0a5b0a26372a0b1b2a1a1b03270721021ba72b5a0b571a5a1b2b052b2a1b0a5ba75
private theorem box30328_0_gram144_checked : box30328_0_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram144_run (by decide +kernel)

def box30328_0_gram142 : Tree 12 := .split 0 0x0 5 7 (-180786536532919) box30328_0_gram143 box30328_0_gram144
private theorem box30328_0_gram142_checked : box30328_0_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram141_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram142_run box30328_0_gram142_left_eq box30328_0_gram142_right_eq box30328_0_gram143_checked box30328_0_gram144_checked

private def box30328_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram141_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_0_gram145_run0 : Option (Grid 12) := box30328_0_gram145_run0Rows.map Grid.ofRows
private theorem box30328_0_gram145_run0_eq : (box30328_0_gram141_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_0_gram145_run0 := by decide +kernel

private theorem box30328_0_gram145_run : box30328_0_gram141_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_0_gram145_run0 :=
  box30328_0_gram145_run0_eq

def box30328_0_gram145 : Tree 12 := .close 1 0x7150
private theorem box30328_0_gram145_checked : box30328_0_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram145_run (by decide +kernel)

def box30328_0_gram141 : Tree 12 := .split 2 0x61202150 0 7 (84995899205686) box30328_0_gram142 box30328_0_gram145
private theorem box30328_0_gram141_checked : box30328_0_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram141_run box30328_0_gram141_left_eq box30328_0_gram141_right_eq box30328_0_gram142_checked box30328_0_gram145_checked

def box30328_0_gram133 : Tree 12 := .split 1 0xba75 0 5 (180177260714721) box30328_0_gram134 box30328_0_gram141
theorem box30328_0_gram133_checked : box30328_0_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram133_run box30328_0_gram133_left_eq box30328_0_gram133_right_eq box30328_0_gram134_checked box30328_0_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
