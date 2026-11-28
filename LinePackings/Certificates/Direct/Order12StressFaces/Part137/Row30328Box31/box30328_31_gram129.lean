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
private def box30328_31_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram113_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150))).map Grid.toRows)
private def box30328_31_gram129_run0 : Option (Grid 12) := box30328_31_gram129_run0Rows.map Grid.ofRows
private theorem box30328_31_gram129_run0_eq : (box30328_31_gram113_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150)) = box30328_31_gram129_run0 := by decide +kernel

private theorem box30328_31_gram129_run : box30328_31_gram113_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150) = box30328_31_gram129_run0 :=
  box30328_31_gram129_run0_eq

private def box30328_31_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram129_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram129_left : Option (Grid 12) := box30328_31_gram129_leftRows.map Grid.ofRows
private theorem box30328_31_gram129_left_eq : splitChild? row30328Orientation.signs box30328_31_gram129_run0 0 0 0 7 (108857933793623) false = box30328_31_gram129_left := by decide +kernel

private def box30328_31_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram129_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram129_right : Option (Grid 12) := box30328_31_gram129_rightRows.map Grid.ofRows
private theorem box30328_31_gram129_right_eq : splitChild? row30328Orientation.signs box30328_31_gram129_run0 0 0 0 7 (108857933793623) true = box30328_31_gram129_right := by decide +kernel

private def box30328_31_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram129_left.bind (run row30328Orientation.signs 32 0xb073a372a072b3a0327072b5a372a0723270b25072b5b073b3a0b250b073b3a0b073a372a072b3a0327072b5a3723270b250b21072b5b073b3a0b073b052b3a0b210b073b052b3a0b210b073a051b3a0a120a372a072327072507120))).map Grid.toRows)
private def box30328_31_gram130_run0 : Option (Grid 12) := box30328_31_gram130_run0Rows.map Grid.ofRows
private theorem box30328_31_gram130_run0_eq : (box30328_31_gram129_left.bind (run row30328Orientation.signs 32 0xb073a372a072b3a0327072b5a372a0723270b25072b5b073b3a0b250b073b3a0b073a372a072b3a0327072b5a3723270b250b21072b5b073b3a0b073b052b3a0b210b073b052b3a0b210b073a051b3a0a120a372a072327072507120)) = box30328_31_gram130_run0 := by decide +kernel

private def box30328_31_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram130_run0.bind (run row30328Orientation.signs 14 0xb073a372a072b3a0327072b5a372a0723270b25072b5b073b3a0b250))).map Grid.toRows)
private def box30328_31_gram130_run32 : Option (Grid 12) := box30328_31_gram130_run32Rows.map Grid.ofRows
private theorem box30328_31_gram130_run32_eq : (box30328_31_gram130_run0.bind (run row30328Orientation.signs 14 0xb073a372a072b3a0327072b5a372a0723270b25072b5b073b3a0b250)) = box30328_31_gram130_run32 := by decide +kernel

private theorem box30328_31_gram130_run : box30328_31_gram129_left.bind (run row30328Orientation.signs 46 0xb073a372a072b3a0327072b5a372a0723270b25072b5b073b3a0b250b073b3a0b073a372a072b3a0327072b5a3723270b250b21072b5b073b3a0b073b052b3a0b210b073b052b3a0b210b073a051b3a0a120a372a072327072507120) = box30328_31_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0xb073a372a072b3a0327072b5a372a0723270b25072b5b073b3a0b250b073b3a0b073a372a072b3a0327072b5a3723270b250b21072b5b073b3a0b073b052b3a0b210b073b052b3a0b210b073a051b3a0a120a372a072327072507120 box30328_31_gram130_run0_eq (box30328_31_gram130_run32_eq)

private def box30328_31_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram130_run32 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram130_left : Option (Grid 12) := box30328_31_gram130_leftRows.map Grid.ofRows
private theorem box30328_31_gram130_left_eq : splitChild? row30328Orientation.signs box30328_31_gram130_run32 0 0 5 7 (-199853574764677) false = box30328_31_gram130_left := by decide +kernel

private def box30328_31_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram130_run32 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram130_right : Option (Grid 12) := box30328_31_gram130_rightRows.map Grid.ofRows
private theorem box30328_31_gram130_right_eq : splitChild? row30328Orientation.signs box30328_31_gram130_run32 0 0 5 7 (-199853574764677) true = box30328_31_gram130_right := by decide +kernel

private def box30328_31_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram130_left.bind (run row30328Orientation.signs 11 0x8073875353b7b370b073b3a0a8b5ba75a372a0727250))).map Grid.toRows)
private def box30328_31_gram131_run0 : Option (Grid 12) := box30328_31_gram131_run0Rows.map Grid.ofRows
private theorem box30328_31_gram131_run0_eq : (box30328_31_gram130_left.bind (run row30328Orientation.signs 11 0x8073875353b7b370b073b3a0a8b5ba75a372a0727250)) = box30328_31_gram131_run0 := by decide +kernel

private theorem box30328_31_gram131_run : box30328_31_gram130_left.bind (run row30328Orientation.signs 11 0x8073875353b7b370b073b3a0a8b5ba75a372a0727250) = box30328_31_gram131_run0 :=
  box30328_31_gram131_run0_eq

private def box30328_31_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram131_run0 0 0 0 5 (114460207341168) false).map Grid.toRows)
private def box30328_31_gram131_left : Option (Grid 12) := box30328_31_gram131_leftRows.map Grid.ofRows
private theorem box30328_31_gram131_left_eq : splitChild? row30328Orientation.signs box30328_31_gram131_run0 0 0 0 5 (114460207341168) false = box30328_31_gram131_left := by decide +kernel

private def box30328_31_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram131_run0 0 0 0 5 (114460207341168) true).map Grid.toRows)
private def box30328_31_gram131_right : Option (Grid 12) := box30328_31_gram131_rightRows.map Grid.ofRows
private theorem box30328_31_gram131_right_eq : splitChild? row30328Orientation.signs box30328_31_gram131_run0 0 0 0 5 (114460207341168) true = box30328_31_gram131_right := by decide +kernel

private def box30328_31_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram131_left.bind (run row30328Orientation.signs 22 0x63b8865363b88653637063b8865053b772b571a56572607265b0b370b25072b56072b0524251b25072502150))).map Grid.toRows)
private def box30328_31_gram132_run0 : Option (Grid 12) := box30328_31_gram132_run0Rows.map Grid.ofRows
private theorem box30328_31_gram132_run0_eq : (box30328_31_gram131_left.bind (run row30328Orientation.signs 22 0x63b8865363b88653637063b8865053b772b571a56572607265b0b370b25072b56072b0524251b25072502150)) = box30328_31_gram132_run0 := by decide +kernel

private theorem box30328_31_gram132_run : box30328_31_gram131_left.bind (run row30328Orientation.signs 22 0x63b8865363b88653637063b8865053b772b571a56572607265b0b370b25072b56072b0524251b25072502150) = box30328_31_gram132_run0 :=
  box30328_31_gram132_run0_eq

private def box30328_31_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram132_run0 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram132_left : Option (Grid 12) := box30328_31_gram132_leftRows.map Grid.ofRows
private theorem box30328_31_gram132_left_eq : splitChild? row30328Orientation.signs box30328_31_gram132_run0 0 0 0 7 (103255660246078) false = box30328_31_gram132_left := by decide +kernel

private def box30328_31_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram132_run0 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram132_right : Option (Grid 12) := box30328_31_gram132_rightRows.map Grid.ofRows
private theorem box30328_31_gram132_right_eq : splitChild? row30328Orientation.signs box30328_31_gram132_run0 0 0 0 7 (103255660246078) true = box30328_31_gram132_right := by decide +kernel

private def box30328_31_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram132_left.bind (run row30328Orientation.signs 32 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052873242314031827686538253a37263728732653253203120321063b843b882b672b5865365b063703170b250712053b731b7b07360736072b370725071203120))).map Grid.toRows)
private def box30328_31_gram133_run0 : Option (Grid 12) := box30328_31_gram133_run0Rows.map Grid.ofRows
private theorem box30328_31_gram133_run0_eq : (box30328_31_gram132_left.bind (run row30328Orientation.signs 32 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052873242314031827686538253a37263728732653253203120321063b843b882b672b5865365b063703170b250712053b731b7b07360736072b370725071203120)) = box30328_31_gram133_run0 := by decide +kernel

private def box30328_31_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram133_run0.bind (run row30328Orientation.signs 32 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052))).map Grid.toRows)
private def box30328_31_gram133_run32 : Option (Grid 12) := box30328_31_gram133_run32Rows.map Grid.ofRows
private theorem box30328_31_gram133_run32_eq : (box30328_31_gram133_run0.bind (run row30328Orientation.signs 32 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052)) = box30328_31_gram133_run32 := by decide +kernel

private def box30328_31_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram133_run32.bind (run row30328Orientation.signs 13 0xa64343a24382a672a372a432643242714361612064a963b88276))).map Grid.toRows)
private def box30328_31_gram133_run64 : Option (Grid 12) := box30328_31_gram133_run64Rows.map Grid.ofRows
private theorem box30328_31_gram133_run64_eq : (box30328_31_gram133_run32.bind (run row30328Orientation.signs 13 0xa64343a24382a672a372a432643242714361612064a963b88276)) = box30328_31_gram133_run64 := by decide +kernel

private theorem box30328_31_gram133_run : box30328_31_gram132_left.bind (run row30328Orientation.signs 77 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052873242314031827686538253a37263728732653253203120321063b843b882b672b5865365b063703170b250712053b731b7b07360736072b370725071203120) = box30328_31_gram133_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052873242314031827686538253a37263728732653253203120321063b843b882b672b5865365b063703170b250712053b731b7b07360736072b370725071203120 box30328_31_gram133_run0_eq (run_from_eq row30328Orientation.signs 32 13 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052 box30328_31_gram133_run32_eq (box30328_31_gram133_run64_eq))

def box30328_31_gram133 : Tree 12 := .close 77 0xa64343a24382a672a372a432643242714361612064a963b8827642a360737263a25343a2538243828672a3726372617260528732a63276328532a43274324271423187b0748063b86587827674838073a2535382438286728052873242314031827686538253a37263728732653253203120321063b843b882b672b5865365b063703170b250712053b731b7b07360736072b370725071203120
private theorem box30328_31_gram133_checked : box30328_31_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram132_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram133_run (by decide +kernel)

private def box30328_31_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram132_right.bind (run row30328Orientation.signs 32 0xa43242717461436164a963b8a6538653a253a482748253824382a872a37263726172873276328532a4324271423165203120321063b8827674836073a2538672605287323170321063b843b882b6b275a8538753865382536572a372637231726532b3705370327072507150823072303120))).map Grid.toRows)
private def box30328_31_gram134_run0 : Option (Grid 12) := box30328_31_gram134_run0Rows.map Grid.ofRows
private theorem box30328_31_gram134_run0_eq : (box30328_31_gram132_right.bind (run row30328Orientation.signs 32 0xa43242717461436164a963b8a6538653a253a482748253824382a872a37263726172873276328532a4324271423165203120321063b8827674836073a2538672605287323170321063b843b882b6b275a8538753865382536572a372637231726532b3705370327072507150823072303120)) = box30328_31_gram134_run0 := by decide +kernel

private def box30328_31_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram134_run0.bind (run row30328Orientation.signs 25 0xa43242717461436164a963b8a6538653a253a482748253824382a872a37263726172873276328532a4324271423165203120))).map Grid.toRows)
private def box30328_31_gram134_run32 : Option (Grid 12) := box30328_31_gram134_run32Rows.map Grid.ofRows
private theorem box30328_31_gram134_run32_eq : (box30328_31_gram134_run0.bind (run row30328Orientation.signs 25 0xa43242717461436164a963b8a6538653a253a482748253824382a872a37263726172873276328532a4324271423165203120)) = box30328_31_gram134_run32 := by decide +kernel

private theorem box30328_31_gram134_run : box30328_31_gram132_right.bind (run row30328Orientation.signs 57 0xa43242717461436164a963b8a6538653a253a482748253824382a872a37263726172873276328532a4324271423165203120321063b8827674836073a2538672605287323170321063b843b882b6b275a8538753865382536572a372637231726532b3705370327072507150823072303120) = box30328_31_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0xa43242717461436164a963b8a6538653a253a482748253824382a872a37263726172873276328532a4324271423165203120321063b8827674836073a2538672605287323170321063b843b882b6b275a8538753865382536572a372637231726532b3705370327072507150823072303120 box30328_31_gram134_run0_eq (box30328_31_gram134_run32_eq)

def box30328_31_gram134 : Tree 12 := .close 57 0xa43242717461436164a963b8a6538653a253a482748253824382a872a37263726172873276328532a4324271423165203120321063b8827674836073a2538672605287323170321063b843b882b6b275a8538753865382536572a372637231726532b3705370327072507150823072303120
private theorem box30328_31_gram134_checked : box30328_31_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram132_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram134_run (by decide +kernel)

def box30328_31_gram132 : Tree 12 := .split 22 0x63b8865363b88653637063b8865053b772b571a56572607265b0b370b25072b56072b0524251b25072502150 0 7 (103255660246078) box30328_31_gram133 box30328_31_gram134
private theorem box30328_31_gram132_checked : box30328_31_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram131_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram132_run box30328_31_gram132_left_eq box30328_31_gram132_right_eq box30328_31_gram133_checked box30328_31_gram134_checked

private def box30328_31_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram131_right.bind (run row30328Orientation.signs 32 0x82b6607363b8865382536370652063b882b660738653652063b8607386536370652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865365b0637043b86052b370312086ba31a5b0a5a8536572a3726372b0524251a0515370327072502150))).map Grid.toRows)
private def box30328_31_gram135_run0 : Option (Grid 12) := box30328_31_gram135_run0Rows.map Grid.ofRows
private theorem box30328_31_gram135_run0_eq : (box30328_31_gram131_right.bind (run row30328Orientation.signs 32 0x82b6607363b8865382536370652063b882b660738653652063b8607386536370652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865365b0637043b86052b370312086ba31a5b0a5a8536572a3726372b0524251a0515370327072502150)) = box30328_31_gram135_run0 := by decide +kernel

private def box30328_31_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram135_run0.bind (run row30328Orientation.signs 28 0x82b6607363b8865382536370652063b882b660738653652063b8607386536370652063b8607386536370652063b860738653652063b86073))).map Grid.toRows)
private def box30328_31_gram135_run32 : Option (Grid 12) := box30328_31_gram135_run32Rows.map Grid.ofRows
private theorem box30328_31_gram135_run32_eq : (box30328_31_gram135_run0.bind (run row30328Orientation.signs 28 0x82b6607363b8865382536370652063b882b660738653652063b8607386536370652063b8607386536370652063b860738653652063b86073)) = box30328_31_gram135_run32 := by decide +kernel

private theorem box30328_31_gram135_run : box30328_31_gram131_right.bind (run row30328Orientation.signs 60 0x82b6607363b8865382536370652063b882b660738653652063b8607386536370652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865365b0637043b86052b370312086ba31a5b0a5a8536572a3726372b0524251a0515370327072502150) = box30328_31_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x82b6607363b8865382536370652063b882b660738653652063b8607386536370652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865365b0637043b86052b370312086ba31a5b0a5a8536572a3726372b0524251a0515370327072502150 box30328_31_gram135_run0_eq (box30328_31_gram135_run32_eq)

private def box30328_31_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram135_run32 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram135_left : Option (Grid 12) := box30328_31_gram135_leftRows.map Grid.ofRows
private theorem box30328_31_gram135_left_eq : splitChild? row30328Orientation.signs box30328_31_gram135_run32 0 0 0 7 (103255660246078) false = box30328_31_gram135_left := by decide +kernel

private def box30328_31_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram135_run32 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram135_right : Option (Grid 12) := box30328_31_gram135_rightRows.map Grid.ofRows
private theorem box30328_31_gram135_right_eq : splitChild? row30328Orientation.signs box30328_31_gram135_run32 0 0 0 7 (103255660246078) true = box30328_31_gram135_right := by decide +kernel

private def box30328_31_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram135_left.bind (run row30328Orientation.signs 32 0x6341315064a963b843a2a482538243828672a3726172a8328732a6327632853242714231748063b8827674838653a25382534382a3726372805287327632653242714231321063b843b882b67483807387538653825387324031b3706370537032703170725071506520))).map Grid.toRows)
private def box30328_31_gram136_run0 : Option (Grid 12) := box30328_31_gram136_run0Rows.map Grid.ofRows
private theorem box30328_31_gram136_run0_eq : (box30328_31_gram135_left.bind (run row30328Orientation.signs 32 0x6341315064a963b843a2a482538243828672a3726172a8328732a6327632853242714231748063b8827674838653a25382534382a3726372805287327632653242714231321063b843b882b67483807387538653825387324031b3706370537032703170725071506520)) = box30328_31_gram136_run0 := by decide +kernel

private def box30328_31_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram136_run0.bind (run row30328Orientation.signs 21 0x6341315064a963b843a2a482538243828672a3726172a8328732a6327632853242714231748063b88276))).map Grid.toRows)
private def box30328_31_gram136_run32 : Option (Grid 12) := box30328_31_gram136_run32Rows.map Grid.ofRows
private theorem box30328_31_gram136_run32_eq : (box30328_31_gram136_run0.bind (run row30328Orientation.signs 21 0x6341315064a963b843a2a482538243828672a3726172a8328732a6327632853242714231748063b88276)) = box30328_31_gram136_run32 := by decide +kernel

private theorem box30328_31_gram136_run : box30328_31_gram135_left.bind (run row30328Orientation.signs 53 0x6341315064a963b843a2a482538243828672a3726172a8328732a6327632853242714231748063b8827674838653a25382534382a3726372805287327632653242714231321063b843b882b67483807387538653825387324031b3706370537032703170725071506520) = box30328_31_gram136_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x6341315064a963b843a2a482538243828672a3726172a8328732a6327632853242714231748063b8827674838653a25382534382a3726372805287327632653242714231321063b843b882b67483807387538653825387324031b3706370537032703170725071506520 box30328_31_gram136_run0_eq (box30328_31_gram136_run32_eq)

def box30328_31_gram136 : Tree 12 := .close 53 0x6341315064a963b843a2a482538243828672a3726172a8328732a6327632853242714231748063b8827674838653a25382534382a3726372805287327632653242714231321063b843b882b67483807387538653825387324031b3706370537032703170725071506520
private theorem box30328_31_gram136_checked : box30328_31_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram136_run (by decide +kernel)

private def box30328_31_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram135_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram137_run0 : Option (Grid 12) := box30328_31_gram137_run0Rows.map Grid.ofRows
private theorem box30328_31_gram137_run0_eq : (box30328_31_gram135_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram137_run0 := by decide +kernel

private theorem box30328_31_gram137_run : box30328_31_gram135_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram137_run0 :=
  box30328_31_gram137_run0_eq

def box30328_31_gram137 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram137_checked : box30328_31_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram137_run (by decide +kernel)

def box30328_31_gram135 : Tree 12 := .split 60 0x82b6607363b8865382536370652063b882b660738653652063b8607386536370652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865365b0637043b86052b370312086ba31a5b0a5a8536572a3726372b0524251a0515370327072502150 0 7 (103255660246078) box30328_31_gram136 box30328_31_gram137
private theorem box30328_31_gram135_checked : box30328_31_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram131_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram135_run box30328_31_gram135_left_eq box30328_31_gram135_right_eq box30328_31_gram136_checked box30328_31_gram137_checked

def box30328_31_gram131 : Tree 12 := .split 11 0x8073875353b7b370b073b3a0a8b5ba75a372a0727250 0 5 (114460207341168) box30328_31_gram132 box30328_31_gram135
private theorem box30328_31_gram131_checked : box30328_31_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram130_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram131_run box30328_31_gram131_left_eq box30328_31_gram131_right_eq box30328_31_gram132_checked box30328_31_gram135_checked

private def box30328_31_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram130_right.bind (run row30328Orientation.signs 21 0x8073875353b7b073b370b073b3a0b073a372a072607274b1b3a0321031b7a8b572b571a5ba75b3a0b250))).map Grid.toRows)
private def box30328_31_gram138_run0 : Option (Grid 12) := box30328_31_gram138_run0Rows.map Grid.ofRows
private theorem box30328_31_gram138_run0_eq : (box30328_31_gram130_right.bind (run row30328Orientation.signs 21 0x8073875353b7b073b370b073b3a0b073a372a072607274b1b3a0321031b7a8b572b571a5ba75b3a0b250)) = box30328_31_gram138_run0 := by decide +kernel

private theorem box30328_31_gram138_run : box30328_31_gram130_right.bind (run row30328Orientation.signs 21 0x8073875353b7b073b370b073b3a0b073a372a072607274b1b3a0321031b7a8b572b571a5ba75b3a0b250) = box30328_31_gram138_run0 :=
  box30328_31_gram138_run0_eq

private def box30328_31_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram138_run0 0 0 0 5 (114460207341168) false).map Grid.toRows)
private def box30328_31_gram138_left : Option (Grid 12) := box30328_31_gram138_leftRows.map Grid.ofRows
private theorem box30328_31_gram138_left_eq : splitChild? row30328Orientation.signs box30328_31_gram138_run0 0 0 0 5 (114460207341168) false = box30328_31_gram138_left := by decide +kernel

private def box30328_31_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram138_run0 0 0 0 5 (114460207341168) true).map Grid.toRows)
private def box30328_31_gram138_right : Option (Grid 12) := box30328_31_gram138_rightRows.map Grid.ofRows
private theorem box30328_31_gram138_right_eq : splitChild? row30328Orientation.signs box30328_31_gram138_run0 0 0 0 5 (114460207341168) true = box30328_31_gram138_right := by decide +kernel

private def box30328_31_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram138_left.bind (run row30328Orientation.signs 25 0x82b66073865363b8865363b88653637063b88253865082305320321043b831b7657260727120312072b5425165b0b2502150))).map Grid.toRows)
private def box30328_31_gram139_run0 : Option (Grid 12) := box30328_31_gram139_run0Rows.map Grid.ofRows
private theorem box30328_31_gram139_run0_eq : (box30328_31_gram138_left.bind (run row30328Orientation.signs 25 0x82b66073865363b8865363b88653637063b88253865082305320321043b831b7657260727120312072b5425165b0b2502150)) = box30328_31_gram139_run0 := by decide +kernel

private theorem box30328_31_gram139_run : box30328_31_gram138_left.bind (run row30328Orientation.signs 25 0x82b66073865363b8865363b88653637063b88253865082305320321043b831b7657260727120312072b5425165b0b2502150) = box30328_31_gram139_run0 :=
  box30328_31_gram139_run0_eq

private def box30328_31_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram139_run0 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram139_left : Option (Grid 12) := box30328_31_gram139_leftRows.map Grid.ofRows
private theorem box30328_31_gram139_left_eq : splitChild? row30328Orientation.signs box30328_31_gram139_run0 0 0 0 7 (103255660246078) false = box30328_31_gram139_left := by decide +kernel

private def box30328_31_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram139_run0 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram139_right : Option (Grid 12) := box30328_31_gram139_rightRows.map Grid.ofRows
private theorem box30328_31_gram139_right_eq : splitChild? row30328Orientation.signs box30328_31_gram139_run0 0 0 0 7 (103255660246078) true = box30328_31_gram139_right := by decide +kernel

private def box30328_31_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram139_left.bind (run row30328Orientation.signs 32 0xa28442a34283a853a25343a2a48253824382a372a832427174807130312082768765658374838073a8538653a2538253805343a2a3726372873265324271423140317130532074107210321063b843b882b686534031b370637031707120))).map Grid.toRows)
private def box30328_31_gram140_run0 : Option (Grid 12) := box30328_31_gram140_run0Rows.map Grid.ofRows
private theorem box30328_31_gram140_run0_eq : (box30328_31_gram139_left.bind (run row30328Orientation.signs 32 0xa28442a34283a853a25343a2a48253824382a372a832427174807130312082768765658374838073a8538653a2538253805343a2a3726372873265324271423140317130532074107210321063b843b882b686534031b370637031707120)) = box30328_31_gram140_run0 := by decide +kernel

private def box30328_31_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram140_run0.bind (run row30328Orientation.signs 15 0xa28442a34283a853a25343a2a48253824382a372a8324271748071303120))).map Grid.toRows)
private def box30328_31_gram140_run32 : Option (Grid 12) := box30328_31_gram140_run32Rows.map Grid.ofRows
private theorem box30328_31_gram140_run32_eq : (box30328_31_gram140_run0.bind (run row30328Orientation.signs 15 0xa28442a34283a853a25343a2a48253824382a372a8324271748071303120)) = box30328_31_gram140_run32 := by decide +kernel

private theorem box30328_31_gram140_run : box30328_31_gram139_left.bind (run row30328Orientation.signs 47 0xa28442a34283a853a25343a2a48253824382a372a832427174807130312082768765658374838073a8538653a2538253805343a2a3726372873265324271423140317130532074107210321063b843b882b686534031b370637031707120) = box30328_31_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa28442a34283a853a25343a2a48253824382a372a832427174807130312082768765658374838073a8538653a2538253805343a2a3726372873265324271423140317130532074107210321063b843b882b686534031b370637031707120 box30328_31_gram140_run0_eq (box30328_31_gram140_run32_eq)

def box30328_31_gram140 : Tree 12 := .close 47 0xa28442a34283a853a25343a2a48253824382a372a832427174807130312082768765658374838073a8538653a2538253805343a2a3726372873265324271423140317130532074107210321063b843b882b686534031b370637031707120
private theorem box30328_31_gram140_checked : box30328_31_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram140_run (by decide +kernel)

private def box30328_31_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram139_right.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a37285324271748071303120827687657483807372638653a2538253805343a2a372637287327632653242714231403171305320321063b843b882b6748386728732b37031707230))).map Grid.toRows)
private def box30328_31_gram141_run0 : Option (Grid 12) := box30328_31_gram141_run0Rows.map Grid.ofRows
private theorem box30328_31_gram141_run0_eq : (box30328_31_gram139_right.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a37285324271748071303120827687657483807372638653a2538253805343a2a372637287327632653242714231403171305320321063b843b882b6748386728732b37031707230)) = box30328_31_gram141_run0 := by decide +kernel

private def box30328_31_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram141_run0.bind (run row30328Orientation.signs 10 0x42a34283a25343a253824382a372853242717480))).map Grid.toRows)
private def box30328_31_gram141_run32 : Option (Grid 12) := box30328_31_gram141_run32Rows.map Grid.ofRows
private theorem box30328_31_gram141_run32_eq : (box30328_31_gram141_run0.bind (run row30328Orientation.signs 10 0x42a34283a25343a253824382a372853242717480)) = box30328_31_gram141_run32 := by decide +kernel

private theorem box30328_31_gram141_run : box30328_31_gram139_right.bind (run row30328Orientation.signs 42 0x42a34283a25343a253824382a37285324271748071303120827687657483807372638653a2538253805343a2a372637287327632653242714231403171305320321063b843b882b6748386728732b37031707230) = box30328_31_gram141_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x42a34283a25343a253824382a37285324271748071303120827687657483807372638653a2538253805343a2a372637287327632653242714231403171305320321063b843b882b6748386728732b37031707230 box30328_31_gram141_run0_eq (box30328_31_gram141_run32_eq)

def box30328_31_gram141 : Tree 12 := .close 42 0x42a34283a25343a253824382a37285324271748071303120827687657483807372638653a2538253805343a2a372637287327632653242714231403171305320321063b843b882b6748386728732b37031707230
private theorem box30328_31_gram141_checked : box30328_31_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram141_run (by decide +kernel)

def box30328_31_gram139 : Tree 12 := .split 25 0x82b66073865363b8865363b88653637063b88253865082305320321043b831b7657260727120312072b5425165b0b2502150 0 7 (103255660246078) box30328_31_gram140 box30328_31_gram141
private theorem box30328_31_gram139_checked : box30328_31_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram138_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram139_run box30328_31_gram139_left_eq box30328_31_gram139_right_eq box30328_31_gram140_checked box30328_31_gram141_checked

private def box30328_31_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram138_right.bind (run row30328Orientation.signs 6 0x321031b731204251a0512150))).map Grid.toRows)
private def box30328_31_gram142_run0 : Option (Grid 12) := box30328_31_gram142_run0Rows.map Grid.ofRows
private theorem box30328_31_gram142_run0_eq : (box30328_31_gram138_right.bind (run row30328Orientation.signs 6 0x321031b731204251a0512150)) = box30328_31_gram142_run0 := by decide +kernel

private theorem box30328_31_gram142_run : box30328_31_gram138_right.bind (run row30328Orientation.signs 6 0x321031b731204251a0512150) = box30328_31_gram142_run0 :=
  box30328_31_gram142_run0_eq

private def box30328_31_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram142_run0 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram142_left : Option (Grid 12) := box30328_31_gram142_leftRows.map Grid.ofRows
private theorem box30328_31_gram142_left_eq : splitChild? row30328Orientation.signs box30328_31_gram142_run0 0 0 0 7 (103255660246078) false = box30328_31_gram142_left := by decide +kernel

private def box30328_31_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram142_run0 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram142_right : Option (Grid 12) := box30328_31_gram142_rightRows.map Grid.ofRows
private theorem box30328_31_gram142_right_eq : splitChild? row30328Orientation.signs box30328_31_gram142_run0 0 0 0 7 (103255660246078) true = box30328_31_gram142_right := by decide +kernel

private def box30328_31_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram142_left.bind (run row30328Orientation.signs 32 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a37287326532b41063b843b882b665838653a2538253a3726372403165b086a0b370823071305320321043b8b073a853a6726572a3726172a0726072317071207210))).map Grid.toRows)
private def box30328_31_gram143_run0 : Option (Grid 12) := box30328_31_gram143_run0Rows.map Grid.ofRows
private theorem box30328_31_gram143_run0_eq : (box30328_31_gram142_left.bind (run row30328Orientation.signs 32 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a37287326532b41063b843b882b665838653a2538253a3726372403165b086a0b370823071305320321043b8b073a853a6726572a3726172a0726072317071207210)) = box30328_31_gram143_run0 := by decide +kernel

private def box30328_31_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram143_run0.bind (run row30328Orientation.signs 32 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a372))).map Grid.toRows)
private def box30328_31_gram143_run32 : Option (Grid 12) := box30328_31_gram143_run32Rows.map Grid.ofRows
private theorem box30328_31_gram143_run32_eq : (box30328_31_gram143_run0.bind (run row30328Orientation.signs 32 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a372)) = box30328_31_gram143_run32 := by decide +kernel

private def box30328_31_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram143_run32.bind (run row30328Orientation.signs 2 0xa4324271))).map Grid.toRows)
private def box30328_31_gram143_run64 : Option (Grid 12) := box30328_31_gram143_run64Rows.map Grid.ofRows
private theorem box30328_31_gram143_run64_eq : (box30328_31_gram143_run32.bind (run row30328Orientation.signs 2 0xa4324271)) = box30328_31_gram143_run64 := by decide +kernel

private theorem box30328_31_gram143_run : box30328_31_gram142_left.bind (run row30328Orientation.signs 66 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a37287326532b41063b843b882b665838653a2538253a3726372403165b086a0b370823071305320321043b8b073a853a6726572a3726172a0726072317071207210) = box30328_31_gram143_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a37287326532b41063b843b882b665838653a2538253a3726372403165b086a0b370823071305320321043b8b073a853a6726572a3726172a0726072317071207210 box30328_31_gram143_run0_eq (run_from_eq row30328Orientation.signs 32 2 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a372 box30328_31_gram143_run32_eq (box30328_31_gram143_run64_eq))

def box30328_31_gram143 : Tree 12 := .close 66 0xa4324271746143613150612064a963b8728660738653a2538253a4827482538243826052a8328732a632763285326532a4324271423163b843b8827674838653a253a37287326532b41063b843b882b665838653a2538253a3726372403165b086a0b370823071305320321043b8b073a853a6726572a3726172a0726072317071207210
private theorem box30328_31_gram143_checked : box30328_31_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram143_run (by decide +kernel)

private def box30328_31_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram142_right.bind (run row30328Orientation.signs 32 0x63413150612064a963b86073865343a2a482538243826052a832a6328532a4324271423163b88276658374838653a2538253a3726372873265325320321063b843b882b6865365b086a0637031708230712053b7b0738073a853a67265726072b37072507230))).map Grid.toRows)
private def box30328_31_gram144_run0 : Option (Grid 12) := box30328_31_gram144_run0Rows.map Grid.ofRows
private theorem box30328_31_gram144_run0_eq : (box30328_31_gram142_right.bind (run row30328Orientation.signs 32 0x63413150612064a963b86073865343a2a482538243826052a832a6328532a4324271423163b88276658374838653a2538253a3726372873265325320321063b843b882b6865365b086a0637031708230712053b7b0738073a853a67265726072b37072507230)) = box30328_31_gram144_run0 := by decide +kernel

private def box30328_31_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram144_run0.bind (run row30328Orientation.signs 19 0x63413150612064a963b86073865343a2a482538243826052a832a6328532a4324271423163b8))).map Grid.toRows)
private def box30328_31_gram144_run32 : Option (Grid 12) := box30328_31_gram144_run32Rows.map Grid.ofRows
private theorem box30328_31_gram144_run32_eq : (box30328_31_gram144_run0.bind (run row30328Orientation.signs 19 0x63413150612064a963b86073865343a2a482538243826052a832a6328532a4324271423163b8)) = box30328_31_gram144_run32 := by decide +kernel

private theorem box30328_31_gram144_run : box30328_31_gram142_right.bind (run row30328Orientation.signs 51 0x63413150612064a963b86073865343a2a482538243826052a832a6328532a4324271423163b88276658374838653a2538253a3726372873265325320321063b843b882b6865365b086a0637031708230712053b7b0738073a853a67265726072b37072507230) = box30328_31_gram144_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x63413150612064a963b86073865343a2a482538243826052a832a6328532a4324271423163b88276658374838653a2538253a3726372873265325320321063b843b882b6865365b086a0637031708230712053b7b0738073a853a67265726072b37072507230 box30328_31_gram144_run0_eq (box30328_31_gram144_run32_eq)

def box30328_31_gram144 : Tree 12 := .close 51 0x63413150612064a963b86073865343a2a482538243826052a832a6328532a4324271423163b88276658374838653a2538253a3726372873265325320321063b843b882b6865365b086a0637031708230712053b7b0738073a853a67265726072b37072507230
private theorem box30328_31_gram144_checked : box30328_31_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram144_run (by decide +kernel)

def box30328_31_gram142 : Tree 12 := .split 6 0x321031b731204251a0512150 0 7 (103255660246078) box30328_31_gram143 box30328_31_gram144
private theorem box30328_31_gram142_checked : box30328_31_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram138_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram142_run box30328_31_gram142_left_eq box30328_31_gram142_right_eq box30328_31_gram143_checked box30328_31_gram144_checked

def box30328_31_gram138 : Tree 12 := .split 21 0x8073875353b7b073b370b073b3a0b073a372a072607274b1b3a0321031b7a8b572b571a5ba75b3a0b250 0 5 (114460207341168) box30328_31_gram139 box30328_31_gram142
private theorem box30328_31_gram138_checked : box30328_31_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram130_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram138_run box30328_31_gram138_left_eq box30328_31_gram138_right_eq box30328_31_gram139_checked box30328_31_gram142_checked

def box30328_31_gram130 : Tree 12 := .split 46 0xb073a372a072b3a0327072b5a372a0723270b25072b5b073b3a0b250b073b3a0b073a372a072b3a0327072b5a3723270b250b21072b5b073b3a0b073b052b3a0b210b073b052b3a0b210b073a051b3a0a120a372a072327072507120 5 7 (-199853574764677) box30328_31_gram131 box30328_31_gram138
private theorem box30328_31_gram130_checked : box30328_31_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram129_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram130_run box30328_31_gram130_left_eq box30328_31_gram130_right_eq box30328_31_gram131_checked box30328_31_gram138_checked

private def box30328_31_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram129_right.bind (run row30328Orientation.signs 17 0x65b0b3a0b210b073b0526052b3a0a120b210b073b3a26572a372a072327072507230))).map Grid.toRows)
private def box30328_31_gram145_run0 : Option (Grid 12) := box30328_31_gram145_run0Rows.map Grid.ofRows
private theorem box30328_31_gram145_run0_eq : (box30328_31_gram129_right.bind (run row30328Orientation.signs 17 0x65b0b3a0b210b073b0526052b3a0a120b210b073b3a26572a372a072327072507230)) = box30328_31_gram145_run0 := by decide +kernel

private theorem box30328_31_gram145_run : box30328_31_gram129_right.bind (run row30328Orientation.signs 17 0x65b0b3a0b210b073b0526052b3a0a120b210b073b3a26572a372a072327072507230) = box30328_31_gram145_run0 :=
  box30328_31_gram145_run0_eq

private def box30328_31_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram145_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram145_left : Option (Grid 12) := box30328_31_gram145_leftRows.map Grid.ofRows
private theorem box30328_31_gram145_left_eq : splitChild? row30328Orientation.signs box30328_31_gram145_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram145_left := by decide +kernel

private def box30328_31_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram145_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram145_right : Option (Grid 12) := box30328_31_gram145_rightRows.map Grid.ofRows
private theorem box30328_31_gram145_right_eq : splitChild? row30328Orientation.signs box30328_31_gram145_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram145_right := by decide +kernel

private def box30328_31_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram145_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram146_run0 : Option (Grid 12) := box30328_31_gram146_run0Rows.map Grid.ofRows
private theorem box30328_31_gram146_run0_eq : (box30328_31_gram145_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram146_run0 := by decide +kernel

private theorem box30328_31_gram146_run : box30328_31_gram145_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram146_run0 :=
  box30328_31_gram146_run0_eq

def box30328_31_gram146 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram146_checked : box30328_31_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram146_run (by decide +kernel)

private def box30328_31_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram145_right.bind (run row30328Orientation.signs 32 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372605287326370a1506520321063b882b631a56073865382536572a372a07263b853b772b5865365b0b37063708650b250823080738753b052605253b7b2756572))).map Grid.toRows)
private def box30328_31_gram147_run0 : Option (Grid 12) := box30328_31_gram147_run0Rows.map Grid.ofRows
private theorem box30328_31_gram147_run0_eq : (box30328_31_gram145_right.bind (run row30328Orientation.signs 32 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372605287326370a1506520321063b882b631a56073865382536572a372a07263b853b772b5865365b0b37063708650b250823080738753b052605253b7b2756572)) = box30328_31_gram147_run0 := by decide +kernel

private def box30328_31_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram147_run0.bind (run row30328Orientation.signs 32 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372))).map Grid.toRows)
private def box30328_31_gram147_run32 : Option (Grid 12) := box30328_31_gram147_run32Rows.map Grid.ofRows
private theorem box30328_31_gram147_run32_eq : (box30328_31_gram147_run0.bind (run row30328Orientation.signs 32 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372)) = box30328_31_gram147_run32 := by decide +kernel

private def box30328_31_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram147_run32.bind (run row30328Orientation.signs 7 0x8073876280527260825076208520))).map Grid.toRows)
private def box30328_31_gram147_run64 : Option (Grid 12) := box30328_31_gram147_run64Rows.map Grid.ofRows
private theorem box30328_31_gram147_run64_eq : (box30328_31_gram147_run32.bind (run row30328Orientation.signs 7 0x8073876280527260825076208520)) = box30328_31_gram147_run64 := by decide +kernel

private theorem box30328_31_gram147_run : box30328_31_gram145_right.bind (run row30328Orientation.signs 71 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372605287326370a1506520321063b882b631a56073865382536572a372a07263b853b772b5865365b0b37063708650b250823080738753b052605253b7b2756572) = box30328_31_gram147_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372605287326370a1506520321063b882b631a56073865382536572a372a07263b853b772b5865365b0b37063708650b250823080738753b052605253b7b2756572 box30328_31_gram147_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372 box30328_31_gram147_run32_eq (box30328_31_gram147_run64_eq))

def box30328_31_gram147 : Tree 12 := .close 71 0x8073876280527260825076208520827672b5b2658073607386538052873263706520321063b88276317672b58765b2656073865361728732637065206120321063b8827671a531a560738653a372605287326370a1506520321063b882b631a56073865382536572a372a07263b853b772b5865365b0b37063708650b250823080738753b052605253b7b2756572
private theorem box30328_31_gram147_checked : box30328_31_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram147_run (by decide +kernel)

def box30328_31_gram145 : Tree 12 := .split 17 0x65b0b3a0b210b073b0526052b3a0a120b210b073b3a26572a372a072327072507230 5 7 (-199853574764677) box30328_31_gram146 box30328_31_gram147
private theorem box30328_31_gram145_checked : box30328_31_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram145_run box30328_31_gram145_left_eq box30328_31_gram145_right_eq box30328_31_gram146_checked box30328_31_gram147_checked

def box30328_31_gram129 : Tree 12 := .split 4 0xb0a5b052a0512150 0 7 (108857933793623) box30328_31_gram130 box30328_31_gram145
theorem box30328_31_gram129_checked : box30328_31_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram129_run box30328_31_gram129_left_eq box30328_31_gram129_right_eq box30328_31_gram130_checked box30328_31_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
