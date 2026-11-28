module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram88_right.bind (run row30328Orientation.signs 8 0xa07272a0a051a120a07272a0a0727230))).map Grid.toRows)
private def box30328_31_gram94_run0 : Option (Grid 12) := box30328_31_gram94_run0Rows.map Grid.ofRows
private theorem box30328_31_gram94_run0_eq : (box30328_31_gram88_right.bind (run row30328Orientation.signs 8 0xa07272a0a051a120a07272a0a0727230)) = box30328_31_gram94_run0 := by decide +kernel

private theorem box30328_31_gram94_run : box30328_31_gram88_right.bind (run row30328Orientation.signs 8 0xa07272a0a051a120a07272a0a0727230) = box30328_31_gram94_run0 :=
  box30328_31_gram94_run0_eq

private def box30328_31_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram94_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram94_left : Option (Grid 12) := box30328_31_gram94_leftRows.map Grid.ofRows
private theorem box30328_31_gram94_left_eq : splitChild? row30328Orientation.signs box30328_31_gram94_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram94_left := by decide +kernel

private def box30328_31_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram94_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram94_right : Option (Grid 12) := box30328_31_gram94_rightRows.map Grid.ofRows
private theorem box30328_31_gram94_right_eq : splitChild? row30328Orientation.signs box30328_31_gram94_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram94_right := by decide +kernel

private def box30328_31_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram94_left.bind (run row30328Orientation.signs 6 0x74b1a8b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_31_gram95_run0 : Option (Grid 12) := box30328_31_gram95_run0Rows.map Grid.ofRows
private theorem box30328_31_gram95_run0_eq : (box30328_31_gram94_left.bind (run row30328Orientation.signs 6 0x74b1a8b5a1b5b2a571a5ba75)) = box30328_31_gram95_run0 := by decide +kernel

private theorem box30328_31_gram95_run : box30328_31_gram94_left.bind (run row30328Orientation.signs 6 0x74b1a8b5a1b5b2a571a5ba75) = box30328_31_gram95_run0 :=
  box30328_31_gram95_run0_eq

private def box30328_31_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram95_run0 0 0 0 5 (114460207341168) false).map Grid.toRows)
private def box30328_31_gram95_left : Option (Grid 12) := box30328_31_gram95_leftRows.map Grid.ofRows
private theorem box30328_31_gram95_left_eq : splitChild? row30328Orientation.signs box30328_31_gram95_run0 0 0 0 5 (114460207341168) false = box30328_31_gram95_left := by decide +kernel

private def box30328_31_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram95_run0 0 0 0 5 (114460207341168) true).map Grid.toRows)
private def box30328_31_gram95_right : Option (Grid 12) := box30328_31_gram95_rightRows.map Grid.ofRows
private theorem box30328_31_gram95_right_eq : splitChild? row30328Orientation.signs box30328_31_gram95_run0 0 0 0 5 (114460207341168) true = box30328_31_gram95_right := by decide +kernel

private def box30328_31_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram95_left.bind (run row30328Orientation.signs 10 0xb073b3a0a37072b5a0b571a5b0a5b052a0512150))).map Grid.toRows)
private def box30328_31_gram96_run0 : Option (Grid 12) := box30328_31_gram96_run0Rows.map Grid.ofRows
private theorem box30328_31_gram96_run0_eq : (box30328_31_gram95_left.bind (run row30328Orientation.signs 10 0xb073b3a0a37072b5a0b571a5b0a5b052a0512150)) = box30328_31_gram96_run0 := by decide +kernel

private theorem box30328_31_gram96_run : box30328_31_gram95_left.bind (run row30328Orientation.signs 10 0xb073b3a0a37072b5a0b571a5b0a5b052a0512150) = box30328_31_gram96_run0 :=
  box30328_31_gram96_run0_eq

private def box30328_31_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram96_run0 0 0 0 7 (92051113150987) false).map Grid.toRows)
private def box30328_31_gram96_left : Option (Grid 12) := box30328_31_gram96_leftRows.map Grid.ofRows
private theorem box30328_31_gram96_left_eq : splitChild? row30328Orientation.signs box30328_31_gram96_run0 0 0 0 7 (92051113150987) false = box30328_31_gram96_left := by decide +kernel

private def box30328_31_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram96_run0 0 0 0 7 (92051113150987) true).map Grid.toRows)
private def box30328_31_gram96_right : Option (Grid 12) := box30328_31_gram96_rightRows.map Grid.ofRows
private theorem box30328_31_gram96_right_eq : splitChild? row30328Orientation.signs box30328_31_gram96_run0 0 0 0 7 (92051113150987) true = box30328_31_gram96_right := by decide +kernel

private def box30328_31_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram96_left.bind (run row30328Orientation.signs 32 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b6825386726372617287325320721043b882b68653a2538253321086ba8273a8538753a3726372713053203120321053b765b0b370317031b76072b071b3a0a37071207210))).map Grid.toRows)
private def box30328_31_gram97_run0 : Option (Grid 12) := box30328_31_gram97_run0Rows.map Grid.ofRows
private theorem box30328_31_gram97_run0_eq : (box30328_31_gram96_left.bind (run row30328Orientation.signs 32 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b6825386726372617287325320721043b882b68653a2538253321086ba8273a8538753a3726372713053203120321053b765b0b370317031b76072b071b3a0a37071207210)) = box30328_31_gram97_run0 := by decide +kernel

private def box30328_31_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram97_run0.bind (run row30328Orientation.signs 32 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b682538672))).map Grid.toRows)
private def box30328_31_gram97_run32 : Option (Grid 12) := box30328_31_gram97_run32Rows.map Grid.ofRows
private theorem box30328_31_gram97_run32_eq : (box30328_31_gram97_run0.bind (run row30328Orientation.signs 32 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b682538672)) = box30328_31_gram97_run32 := by decide +kernel

private def box30328_31_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram97_run32.bind (run row30328Orientation.signs 25 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b6))).map Grid.toRows)
private def box30328_31_gram97_run64 : Option (Grid 12) := box30328_31_gram97_run64Rows.map Grid.ofRows
private theorem box30328_31_gram97_run64_eq : (box30328_31_gram97_run32.bind (run row30328Orientation.signs 25 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b6)) = box30328_31_gram97_run64 := by decide +kernel

private theorem box30328_31_gram97_run : box30328_31_gram96_left.bind (run row30328Orientation.signs 89 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b6825386726372617287325320721043b882b68653a2538253321086ba8273a8538753a3726372713053203120321053b765b0b370317031b76072b071b3a0a37071207210) = box30328_31_gram97_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b6825386726372617287325320721043b882b68653a2538253321086ba8273a8538753a3726372713053203120321053b765b0b370317031b76072b071b3a0a37071207210 box30328_31_gram97_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b682538672 box30328_31_gram97_run32_eq (box30328_31_gram97_run64_eq))

private def box30328_31_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram97_run64 0 0 5 7 (-204776216207058) false).map Grid.toRows)
private def box30328_31_gram97_left : Option (Grid 12) := box30328_31_gram97_leftRows.map Grid.ofRows
private theorem box30328_31_gram97_left_eq : splitChild? row30328Orientation.signs box30328_31_gram97_run64 0 0 5 7 (-204776216207058) false = box30328_31_gram97_left := by decide +kernel

private def box30328_31_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram97_run64 0 0 5 7 (-204776216207058) true).map Grid.toRows)
private def box30328_31_gram97_right : Option (Grid 12) := box30328_31_gram97_rightRows.map Grid.ofRows
private theorem box30328_31_gram97_right_eq : splitChild? row30328Orientation.signs box30328_31_gram97_run64 0 0 5 7 (-204776216207058) true = box30328_31_gram97_right := by decide +kernel

private def box30328_31_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram97_left.bind (run row30328Orientation.signs 25 0x42a34263a25343a26472a372436263426471427143617120721064a953b7427672b571a5a694617474a243a27482a4324271))).map Grid.toRows)
private def box30328_31_gram98_run0 : Option (Grid 12) := box30328_31_gram98_run0Rows.map Grid.ofRows
private theorem box30328_31_gram98_run0_eq : (box30328_31_gram97_left.bind (run row30328Orientation.signs 25 0x42a34263a25343a26472a372436263426471427143617120721064a953b7427672b571a5a694617474a243a27482a4324271)) = box30328_31_gram98_run0 := by decide +kernel

private theorem box30328_31_gram98_run : box30328_31_gram97_left.bind (run row30328Orientation.signs 25 0x42a34263a25343a26472a372436263426471427143617120721064a953b7427672b571a5a694617474a243a27482a4324271) = box30328_31_gram98_run0 :=
  box30328_31_gram98_run0_eq

def box30328_31_gram98 : Tree 12 := .close 25 0x42a34263a25343a26472a372436263426471427143617120721064a953b7427672b571a5a694617474a243a27482a4324271
private theorem box30328_31_gram98_checked : box30328_31_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram98_run (by decide +kernel)

private def box30328_31_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram97_right.bind (run row30328Orientation.signs 17 0x43a2a37243626342647142717120721064a9427672b571a5a69474a27482a4324271))).map Grid.toRows)
private def box30328_31_gram99_run0 : Option (Grid 12) := box30328_31_gram99_run0Rows.map Grid.ofRows
private theorem box30328_31_gram99_run0_eq : (box30328_31_gram97_right.bind (run row30328Orientation.signs 17 0x43a2a37243626342647142717120721064a9427672b571a5a69474a27482a4324271)) = box30328_31_gram99_run0 := by decide +kernel

private theorem box30328_31_gram99_run : box30328_31_gram97_right.bind (run row30328Orientation.signs 17 0x43a2a37243626342647142717120721064a9427672b571a5a69474a27482a4324271) = box30328_31_gram99_run0 :=
  box30328_31_gram99_run0_eq

def box30328_31_gram99 : Tree 12 := .close 17 0x43a2a37243626342647142717120721064a9427672b571a5a69474a27482a4324271
private theorem box30328_31_gram99_checked : box30328_31_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram99_run (by decide +kernel)

def box30328_31_gram97 : Tree 12 := .split 89 0x64a9427674a24382a4327432423164a9426343a24382a4326432423164a9426343a24382a43264324271423164a963b882b643a2438286728732a4327432427182b674824382867287324271423182b67483a25343828672a37287324271423182b67483a2538672a372873282b6825386726372617287325320721043b882b68653a2538253321086ba8273a8538753a3726372713053203120321053b765b0b370317031b76072b071b3a0a37071207210 5 7 (-204776216207058) box30328_31_gram98 box30328_31_gram99
private theorem box30328_31_gram97_checked : box30328_31_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram97_run box30328_31_gram97_left_eq box30328_31_gram97_right_eq box30328_31_gram98_checked box30328_31_gram99_checked

private def box30328_31_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram96_right.bind (run row30328Orientation.signs 32 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b071305320312086ba43b8a8536572a3726372617260728230b410321072b58073875340313170b25043b853b731b7b073b37071203120b073b3a0a37032707230))).map Grid.toRows)
private def box30328_31_gram100_run0 : Option (Grid 12) := box30328_31_gram100_run0Rows.map Grid.ofRows
private theorem box30328_31_gram100_run0_eq : (box30328_31_gram96_right.bind (run row30328Orientation.signs 32 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b071305320312086ba43b8a8536572a3726372617260728230b410321072b58073875340313170b25043b853b731b7b073b37071203120b073b3a0a37032707230)) = box30328_31_gram100_run0 := by decide +kernel

private def box30328_31_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram100_run0.bind (run row30328Orientation.signs 32 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b0))).map Grid.toRows)
private def box30328_31_gram100_run32 : Option (Grid 12) := box30328_31_gram100_run32Rows.map Grid.ofRows
private theorem box30328_31_gram100_run32_eq : (box30328_31_gram100_run0.bind (run row30328Orientation.signs 32 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b0)) = box30328_31_gram100_run32 := by decide +kernel

private def box30328_31_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram100_run32.bind (run row30328Orientation.signs 32 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a4324271827674824382))).map Grid.toRows)
private def box30328_31_gram100_run64 : Option (Grid 12) := box30328_31_gram100_run64Rows.map Grid.ofRows
private theorem box30328_31_gram100_run64_eq : (box30328_31_gram100_run32.bind (run row30328Orientation.signs 32 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a4324271827674824382)) = box30328_31_gram100_run64 := by decide +kernel

private def box30328_31_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram100_run64.bind (run row30328Orientation.signs 1 0x43a2))).map Grid.toRows)
private def box30328_31_gram100_run96 : Option (Grid 12) := box30328_31_gram100_run96Rows.map Grid.ofRows
private theorem box30328_31_gram100_run96_eq : (box30328_31_gram100_run64.bind (run row30328Orientation.signs 1 0x43a2)) = box30328_31_gram100_run96 := by decide +kernel

private theorem box30328_31_gram100_run : box30328_31_gram96_right.bind (run row30328Orientation.signs 97 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b071305320312086ba43b8a8536572a3726372617260728230b410321072b58073875340313170b25043b853b731b7b073b37071203120b073b3a0a37032707230) = box30328_31_gram100_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b071305320312086ba43b8a8536572a3726372617260728230b410321072b58073875340313170b25043b853b731b7b073b37071203120b073b3a0a37032707230 box30328_31_gram100_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b0 box30328_31_gram100_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a4324271827674824382 box30328_31_gram100_run64_eq (box30328_31_gram100_run96_eq)))

def box30328_31_gram100 : Tree 12 := .close 97 0x43a2a372436264a942a372634263a25353824382a372a6328532a4324271643164a963b88276a253825374a243a274825382438286728732a43242718276748243828672a372873242714231827674838653a2534382873265324271423163b843b882b6748382538672a372637287325320b410321082b68653a2538253403165b071305320312086ba43b8a8536572a3726372617260728230b410321072b58073875340313170b25043b853b731b7b073b37071203120b073b3a0a37032707230
private theorem box30328_31_gram100_checked : box30328_31_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram96_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram100_run (by decide +kernel)

def box30328_31_gram96 : Tree 12 := .split 10 0xb073b3a0a37072b5a0b571a5b0a5b052a0512150 0 7 (92051113150987) box30328_31_gram97 box30328_31_gram100
private theorem box30328_31_gram96_checked : box30328_31_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram96_run box30328_31_gram96_left_eq box30328_31_gram96_right_eq box30328_31_gram97_checked box30328_31_gram100_checked

private def box30328_31_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram95_right.bind (run row30328Orientation.signs 10 0x72b571a5b3a0a3703120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_31_gram101_run0 : Option (Grid 12) := box30328_31_gram101_run0Rows.map Grid.ofRows
private theorem box30328_31_gram101_run0_eq : (box30328_31_gram95_right.bind (run row30328Orientation.signs 10 0x72b571a5b3a0a3703120a0b5b0a5b052a0512150)) = box30328_31_gram101_run0 := by decide +kernel

private theorem box30328_31_gram101_run : box30328_31_gram95_right.bind (run row30328Orientation.signs 10 0x72b571a5b3a0a3703120a0b5b0a5b052a0512150) = box30328_31_gram101_run0 :=
  box30328_31_gram101_run0_eq

private def box30328_31_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram101_run0 0 0 0 7 (92051113150987) false).map Grid.toRows)
private def box30328_31_gram101_left : Option (Grid 12) := box30328_31_gram101_leftRows.map Grid.ofRows
private theorem box30328_31_gram101_left_eq : splitChild? row30328Orientation.signs box30328_31_gram101_run0 0 0 0 7 (92051113150987) false = box30328_31_gram101_left := by decide +kernel

private def box30328_31_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram101_run0 0 0 0 7 (92051113150987) true).map Grid.toRows)
private def box30328_31_gram101_right : Option (Grid 12) := box30328_31_gram101_rightRows.map Grid.ofRows
private theorem box30328_31_gram101_right_eq : splitChild? row30328Orientation.signs box30328_31_gram101_run0 0 0 0 7 (92051113150987) true = box30328_31_gram101_right := by decide +kernel

private def box30328_31_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram101_left.bind (run row30328Orientation.signs 9 0x3210a853317053b731b76072b370a3707120))).map Grid.toRows)
private def box30328_31_gram102_run0 : Option (Grid 12) := box30328_31_gram102_run0Rows.map Grid.ofRows
private theorem box30328_31_gram102_run0_eq : (box30328_31_gram101_left.bind (run row30328Orientation.signs 9 0x3210a853317053b731b76072b370a3707120)) = box30328_31_gram102_run0 := by decide +kernel

private theorem box30328_31_gram102_run : box30328_31_gram101_left.bind (run row30328Orientation.signs 9 0x3210a853317053b731b76072b370a3707120) = box30328_31_gram102_run0 :=
  box30328_31_gram102_run0_eq

private def box30328_31_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram102_run0 0 0 5 7 (-204776216207058) false).map Grid.toRows)
private def box30328_31_gram102_left : Option (Grid 12) := box30328_31_gram102_leftRows.map Grid.ofRows
private theorem box30328_31_gram102_left_eq : splitChild? row30328Orientation.signs box30328_31_gram102_run0 0 0 5 7 (-204776216207058) false = box30328_31_gram102_left := by decide +kernel

private def box30328_31_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram102_run0 0 0 5 7 (-204776216207058) true).map Grid.toRows)
private def box30328_31_gram102_right : Option (Grid 12) := box30328_31_gram102_rightRows.map Grid.ofRows
private theorem box30328_31_gram102_right_eq : splitChild? row30328Orientation.signs box30328_31_gram102_run0 0 0 5 7 (-204776216207058) true = box30328_31_gram102_right := by decide +kernel

private def box30328_31_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram102_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a4324271748074838073a253438280528732427142314031a6b063b843b882b686538253617260726532b4107410321063b853b782b672b571a58653a3726372403165b0b3703170b250a15086ba43b853b772b5a0b571a5b0a5ba75a67265727250))).map Grid.toRows)
private def box30328_31_gram103_run0 : Option (Grid 12) := box30328_31_gram103_run0Rows.map Grid.ofRows
private theorem box30328_31_gram103_run0_eq : (box30328_31_gram102_left.bind (run row30328Orientation.signs 32 0x42a34263436164a9a4324271748074838073a253438280528732427142314031a6b063b843b882b686538253617260726532b4107410321063b853b782b672b571a58653a3726372403165b0b3703170b250a15086ba43b853b772b5a0b571a5b0a5ba75a67265727250)) = box30328_31_gram103_run0 := by decide +kernel

private def box30328_31_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram103_run0.bind (run row30328Orientation.signs 21 0x42a34263436164a9a4324271748074838073a253438280528732427142314031a6b063b843b882b68653))).map Grid.toRows)
private def box30328_31_gram103_run32 : Option (Grid 12) := box30328_31_gram103_run32Rows.map Grid.ofRows
private theorem box30328_31_gram103_run32_eq : (box30328_31_gram103_run0.bind (run row30328Orientation.signs 21 0x42a34263436164a9a4324271748074838073a253438280528732427142314031a6b063b843b882b68653)) = box30328_31_gram103_run32 := by decide +kernel

private theorem box30328_31_gram103_run : box30328_31_gram102_left.bind (run row30328Orientation.signs 53 0x42a34263436164a9a4324271748074838073a253438280528732427142314031a6b063b843b882b686538253617260726532b4107410321063b853b782b672b571a58653a3726372403165b0b3703170b250a15086ba43b853b772b5a0b571a5b0a5ba75a67265727250) = box30328_31_gram103_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x42a34263436164a9a4324271748074838073a253438280528732427142314031a6b063b843b882b686538253617260726532b4107410321063b853b782b672b571a58653a3726372403165b0b3703170b250a15086ba43b853b772b5a0b571a5b0a5ba75a67265727250 box30328_31_gram103_run0_eq (box30328_31_gram103_run32_eq)

def box30328_31_gram103 : Tree 12 := .close 53 0x42a34263436164a9a4324271748074838073a253438280528732427142314031a6b063b843b882b686538253617260726532b4107410321063b853b782b672b571a58653a3726372403165b0b3703170b250a15086ba43b853b772b5a0b571a5b0a5ba75a67265727250
private theorem box30328_31_gram103_checked : box30328_31_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram102_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram103_run (by decide +kernel)

private def box30328_31_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram102_right.bind (run row30328Orientation.signs 32 0x42a3426343a2427143616431748064a963b874838073a48243828672a372a8328732427182767483a8538653a253825387326532a4324031a6b0321063b853b782b687b386536572a37263726172a0726072b071423165b0b3703170b2507120721086ba43b853b772b571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram104_run0 : Option (Grid 12) := box30328_31_gram104_run0Rows.map Grid.ofRows
private theorem box30328_31_gram104_run0_eq : (box30328_31_gram102_right.bind (run row30328Orientation.signs 32 0x42a3426343a2427143616431748064a963b874838073a48243828672a372a8328732427182767483a8538653a253825387326532a4324031a6b0321063b853b782b687b386536572a37263726172a0726072b071423165b0b3703170b2507120721086ba43b853b772b571a5b0a5ba75)) = box30328_31_gram104_run0 := by decide +kernel

private def box30328_31_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram104_run0.bind (run row30328Orientation.signs 24 0x42a3426343a2427143616431748064a963b874838073a48243828672a372a8328732427182767483a8538653a2538253))).map Grid.toRows)
private def box30328_31_gram104_run32 : Option (Grid 12) := box30328_31_gram104_run32Rows.map Grid.ofRows
private theorem box30328_31_gram104_run32_eq : (box30328_31_gram104_run0.bind (run row30328Orientation.signs 24 0x42a3426343a2427143616431748064a963b874838073a48243828672a372a8328732427182767483a8538653a2538253)) = box30328_31_gram104_run32 := by decide +kernel

private theorem box30328_31_gram104_run : box30328_31_gram102_right.bind (run row30328Orientation.signs 56 0x42a3426343a2427143616431748064a963b874838073a48243828672a372a8328732427182767483a8538653a253825387326532a4324031a6b0321063b853b782b687b386536572a37263726172a0726072b071423165b0b3703170b2507120721086ba43b853b772b571a5b0a5ba75) = box30328_31_gram104_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x42a3426343a2427143616431748064a963b874838073a48243828672a372a8328732427182767483a8538653a253825387326532a4324031a6b0321063b853b782b687b386536572a37263726172a0726072b071423165b0b3703170b2507120721086ba43b853b772b571a5b0a5ba75 box30328_31_gram104_run0_eq (box30328_31_gram104_run32_eq)

def box30328_31_gram104 : Tree 12 := .close 56 0x42a3426343a2427143616431748064a963b874838073a48243828672a372a8328732427182767483a8538653a253825387326532a4324031a6b0321063b853b782b687b386536572a37263726172a0726072b071423165b0b3703170b2507120721086ba43b853b772b571a5b0a5ba75
private theorem box30328_31_gram104_checked : box30328_31_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram102_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram104_run (by decide +kernel)

def box30328_31_gram102 : Tree 12 := .split 9 0x3210a853317053b731b76072b370a3707120 5 7 (-204776216207058) box30328_31_gram103 box30328_31_gram104
private theorem box30328_31_gram102_checked : box30328_31_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram102_run box30328_31_gram102_left_eq box30328_31_gram102_right_eq box30328_31_gram103_checked box30328_31_gram104_checked

private def box30328_31_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram101_right.bind (run row30328Orientation.signs 13 0x65b06370a15043b853b731b7a37263726072b370327072507230))).map Grid.toRows)
private def box30328_31_gram105_run0 : Option (Grid 12) := box30328_31_gram105_run0Rows.map Grid.ofRows
private theorem box30328_31_gram105_run0_eq : (box30328_31_gram101_right.bind (run row30328Orientation.signs 13 0x65b06370a15043b853b731b7a37263726072b370327072507230)) = box30328_31_gram105_run0 := by decide +kernel

private theorem box30328_31_gram105_run : box30328_31_gram101_right.bind (run row30328Orientation.signs 13 0x65b06370a15043b853b731b7a37263726072b370327072507230) = box30328_31_gram105_run0 :=
  box30328_31_gram105_run0_eq

private def box30328_31_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram105_run0 0 0 5 7 (-204776216207058) false).map Grid.toRows)
private def box30328_31_gram105_left : Option (Grid 12) := box30328_31_gram105_leftRows.map Grid.ofRows
private theorem box30328_31_gram105_left_eq : splitChild? row30328Orientation.signs box30328_31_gram105_run0 0 0 5 7 (-204776216207058) false = box30328_31_gram105_left := by decide +kernel

private def box30328_31_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram105_run0 0 0 5 7 (-204776216207058) true).map Grid.toRows)
private def box30328_31_gram105_right : Option (Grid 12) := box30328_31_gram105_rightRows.map Grid.ofRows
private theorem box30328_31_gram105_right_eq : splitChild? row30328Orientation.signs box30328_31_gram105_run0 0 0 5 7 (-204776216207058) true = box30328_31_gram105_right := by decide +kernel

private def box30328_31_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram105_left.bind (run row30328Orientation.signs 32 0xa43242717461436164a9a4827482438261728762a8328732a632a4324271423163b843b882b674838653a2538253a372637287326532b410321063b882b6b075865365726372b2715370317072507150))).map Grid.toRows)
private def box30328_31_gram106_run0 : Option (Grid 12) := box30328_31_gram106_run0Rows.map Grid.ofRows
private theorem box30328_31_gram106_run0_eq : (box30328_31_gram105_left.bind (run row30328Orientation.signs 32 0xa43242717461436164a9a4827482438261728762a8328732a632a4324271423163b843b882b674838653a2538253a372637287326532b410321063b882b6b075865365726372b2715370317072507150)) = box30328_31_gram106_run0 := by decide +kernel

private def box30328_31_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram106_run0.bind (run row30328Orientation.signs 8 0xa43242717461436164a9a48274824382))).map Grid.toRows)
private def box30328_31_gram106_run32 : Option (Grid 12) := box30328_31_gram106_run32Rows.map Grid.ofRows
private theorem box30328_31_gram106_run32_eq : (box30328_31_gram106_run0.bind (run row30328Orientation.signs 8 0xa43242717461436164a9a48274824382)) = box30328_31_gram106_run32 := by decide +kernel

private theorem box30328_31_gram106_run : box30328_31_gram105_left.bind (run row30328Orientation.signs 40 0xa43242717461436164a9a4827482438261728762a8328732a632a4324271423163b843b882b674838653a2538253a372637287326532b410321063b882b6b075865365726372b2715370317072507150) = box30328_31_gram106_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa43242717461436164a9a4827482438261728762a8328732a632a4324271423163b843b882b674838653a2538253a372637287326532b410321063b882b6b075865365726372b2715370317072507150 box30328_31_gram106_run0_eq (box30328_31_gram106_run32_eq)

def box30328_31_gram106 : Tree 12 := .close 40 0xa43242717461436164a9a4827482438261728762a8328732a632a4324271423163b843b882b674838653a2538253a372637287326532b410321063b882b6b075865365726372b2715370317072507150
private theorem box30328_31_gram106_checked : box30328_31_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram105_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram106_run (by decide +kernel)

private def box30328_31_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram105_right.bind (run row30328Orientation.signs 32 0x6432427174614361634164a963b87263865374a243a25382a63285326532a4324271748063b86587827674838073a25343828672a372805287324231403143b882b68653a2538253a3726372617265327130b410321063b853b782b672b5865363a274b14031a6b065b0b3703170b25086ba53b731b7a0b571a5b0a5ba75a853))).map Grid.toRows)
private def box30328_31_gram107_run0 : Option (Grid 12) := box30328_31_gram107_run0Rows.map Grid.ofRows
private theorem box30328_31_gram107_run0_eq : (box30328_31_gram105_right.bind (run row30328Orientation.signs 32 0x6432427174614361634164a963b87263865374a243a25382a63285326532a4324271748063b86587827674838073a25343828672a372805287324231403143b882b68653a2538253a3726372617265327130b410321063b853b782b672b5865363a274b14031a6b065b0b3703170b25086ba53b731b7a0b571a5b0a5ba75a853)) = box30328_31_gram107_run0 := by decide +kernel

private def box30328_31_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram107_run0.bind (run row30328Orientation.signs 32 0x6432427174614361634164a963b87263865374a243a25382a63285326532a4324271748063b86587827674838073a25343828672a372805287324231403143b8))).map Grid.toRows)
private def box30328_31_gram107_run32 : Option (Grid 12) := box30328_31_gram107_run32Rows.map Grid.ofRows
private theorem box30328_31_gram107_run32_eq : (box30328_31_gram107_run0.bind (run row30328Orientation.signs 32 0x6432427174614361634164a963b87263865374a243a25382a63285326532a4324271748063b86587827674838073a25343828672a372805287324231403143b8)) = box30328_31_gram107_run32 := by decide +kernel

private theorem box30328_31_gram107_run : box30328_31_gram105_right.bind (run row30328Orientation.signs 64 0x6432427174614361634164a963b87263865374a243a25382a63285326532a4324271748063b86587827674838073a25343828672a372805287324231403143b882b68653a2538253a3726372617265327130b410321063b853b782b672b5865363a274b14031a6b065b0b3703170b25086ba53b731b7a0b571a5b0a5ba75a853) = box30328_31_gram107_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x6432427174614361634164a963b87263865374a243a25382a63285326532a4324271748063b86587827674838073a25343828672a372805287324231403143b882b68653a2538253a3726372617265327130b410321063b853b782b672b5865363a274b14031a6b065b0b3703170b25086ba53b731b7a0b571a5b0a5ba75a853 box30328_31_gram107_run0_eq (box30328_31_gram107_run32_eq)

def box30328_31_gram107 : Tree 12 := .close 64 0x6432427174614361634164a963b87263865374a243a25382a63285326532a4324271748063b86587827674838073a25343828672a372805287324231403143b882b68653a2538253a3726372617265327130b410321063b853b782b672b5865363a274b14031a6b065b0b3703170b25086ba53b731b7a0b571a5b0a5ba75a853
private theorem box30328_31_gram107_checked : box30328_31_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram105_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram107_run (by decide +kernel)

def box30328_31_gram105 : Tree 12 := .split 13 0x65b06370a15043b853b731b7a37263726072b370327072507230 5 7 (-204776216207058) box30328_31_gram106 box30328_31_gram107
private theorem box30328_31_gram105_checked : box30328_31_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram105_run box30328_31_gram105_left_eq box30328_31_gram105_right_eq box30328_31_gram106_checked box30328_31_gram107_checked

def box30328_31_gram101 : Tree 12 := .split 10 0x72b571a5b3a0a3703120a0b5b0a5b052a0512150 0 7 (92051113150987) box30328_31_gram102 box30328_31_gram105
private theorem box30328_31_gram101_checked : box30328_31_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram101_run box30328_31_gram101_left_eq box30328_31_gram101_right_eq box30328_31_gram102_checked box30328_31_gram105_checked

def box30328_31_gram95 : Tree 12 := .split 6 0x74b1a8b5a1b5b2a571a5ba75 0 5 (114460207341168) box30328_31_gram96 box30328_31_gram101
private theorem box30328_31_gram95_checked : box30328_31_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram94_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram95_run box30328_31_gram95_left_eq box30328_31_gram95_right_eq box30328_31_gram96_checked box30328_31_gram101_checked

private def box30328_31_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram94_right.bind (run row30328Orientation.signs 32 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0317053b731b76572a372617274b1b071b3a032707120721072b571a5a372a172a0726072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_31_gram108_run0 : Option (Grid 12) := box30328_31_gram108_run0Rows.map Grid.ofRows
private theorem box30328_31_gram108_run0_eq : (box30328_31_gram94_right.bind (run row30328Orientation.signs 32 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0317053b731b76572a372617274b1b071b3a032707120721072b571a5a372a172a0726072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75a120)) = box30328_31_gram108_run0 := by decide +kernel

private def box30328_31_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram108_run0.bind (run row30328Orientation.signs 32 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0))).map Grid.toRows)
private def box30328_31_gram108_run32 : Option (Grid 12) := box30328_31_gram108_run32Rows.map Grid.ofRows
private theorem box30328_31_gram108_run32_eq : (box30328_31_gram108_run0.bind (run row30328Orientation.signs 32 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0)) = box30328_31_gram108_run32 := by decide +kernel

private def box30328_31_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram108_run32.bind (run row30328Orientation.signs 32 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b8658782768765))).map Grid.toRows)
private def box30328_31_gram108_run64 : Option (Grid 12) := box30328_31_gram108_run64Rows.map Grid.ofRows
private theorem box30328_31_gram108_run64_eq : (box30328_31_gram108_run32.bind (run row30328Orientation.signs 32 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b8658782768765)) = box30328_31_gram108_run64 := by decide +kernel

private def box30328_31_gram108_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram108_run64.bind (run row30328Orientation.signs 19 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253))).map Grid.toRows)
private def box30328_31_gram108_run96 : Option (Grid 12) := box30328_31_gram108_run96Rows.map Grid.ofRows
private theorem box30328_31_gram108_run96_eq : (box30328_31_gram108_run64.bind (run row30328Orientation.signs 19 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253)) = box30328_31_gram108_run96 := by decide +kernel

private theorem box30328_31_gram108_run : box30328_31_gram94_right.bind (run row30328Orientation.signs 115 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0317053b731b76572a372617274b1b071b3a032707120721072b571a5a372a172a0726072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75a120) = box30328_31_gram108_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0317053b731b76572a372617274b1b071b3a032707120721072b571a5a372a172a0726072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75a120 box30328_31_gram108_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0 box30328_31_gram108_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b8658782768765 box30328_31_gram108_run64_eq (box30328_31_gram108_run96_eq)))

def box30328_31_gram108 : Tree 12 := .close 115 0x726442a37263a25374a25382a37263727632427174614361712064a963b8728572638653a253825374825382438261528732a63285326532a4324271748063b865878276876580738653a253825353824382a3728052873285326532427163b86587827687657483a2538672a3728732653263b882b6a2538672a372873282b686534231403186ba43b8a853a2538253a3726372b37082305320321053b78073875365b0b3a0317053b731b76572a372617274b1b071b3a032707120721072b571a5a372a172a0726072b052b271b071a051327071207210a8b572b5a1b5b2a571a5ba75a120
private theorem box30328_31_gram108_checked : box30328_31_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram108_run (by decide +kernel)

def box30328_31_gram94 : Tree 12 := .split 8 0xa07272a0a051a120a07272a0a0727230 5 7 (-199853574764677) box30328_31_gram95 box30328_31_gram108
theorem box30328_31_gram94_checked : box30328_31_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram94_run box30328_31_gram94_left_eq box30328_31_gram94_right_eq box30328_31_gram95_checked box30328_31_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
