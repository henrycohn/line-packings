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
private def box30328_27_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram73_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram81_run0 : Option (Grid 12) := box30328_27_gram81_run0Rows.map Grid.ofRows
private theorem box30328_27_gram81_run0_eq : (box30328_27_gram73_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150)) = box30328_27_gram81_run0 := by decide +kernel

private theorem box30328_27_gram81_run : box30328_27_gram73_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150) = box30328_27_gram81_run0 :=
  box30328_27_gram81_run0_eq

private def box30328_27_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram81_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram81_left : Option (Grid 12) := box30328_27_gram81_leftRows.map Grid.ofRows
private theorem box30328_27_gram81_left_eq : splitChild? row30328Orientation.signs box30328_27_gram81_run0 0 0 0 7 (107299416468302) false = box30328_27_gram81_left := by decide +kernel

private def box30328_27_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram81_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram81_right : Option (Grid 12) := box30328_27_gram81_rightRows.map Grid.ofRows
private theorem box30328_27_gram81_right_eq : splitChild? row30328Orientation.signs box30328_27_gram81_run0 0 0 0 7 (107299416468302) true = box30328_27_gram81_right := by decide +kernel

private def box30328_27_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram81_left.bind (run row30328Orientation.signs 32 0x43b8b073a672a0726072b37072b5b073b3a0b250b073a372a072b3a0327072b5b073a372a072b3a072a03270b250b073a072b052b3a072a0b210b073a051b3a0a1203120a372a072327072507120))).map Grid.toRows)
private def box30328_27_gram82_run0 : Option (Grid 12) := box30328_27_gram82_run0Rows.map Grid.ofRows
private theorem box30328_27_gram82_run0_eq : (box30328_27_gram81_left.bind (run row30328Orientation.signs 32 0x43b8b073a672a0726072b37072b5b073b3a0b250b073a372a072b3a0327072b5b073a372a072b3a072a03270b250b073a072b052b3a072a0b210b073a051b3a0a1203120a372a072327072507120)) = box30328_27_gram82_run0 := by decide +kernel

private def box30328_27_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram82_run0.bind (run row30328Orientation.signs 7 0x43b8b073a672a0726072b37072b5))).map Grid.toRows)
private def box30328_27_gram82_run32 : Option (Grid 12) := box30328_27_gram82_run32Rows.map Grid.ofRows
private theorem box30328_27_gram82_run32_eq : (box30328_27_gram82_run0.bind (run row30328Orientation.signs 7 0x43b8b073a672a0726072b37072b5)) = box30328_27_gram82_run32 := by decide +kernel

private theorem box30328_27_gram82_run : box30328_27_gram81_left.bind (run row30328Orientation.signs 39 0x43b8b073a672a0726072b37072b5b073b3a0b250b073a372a072b3a0327072b5b073a372a072b3a072a03270b250b073a072b052b3a072a0b210b073a051b3a0a1203120a372a072327072507120) = box30328_27_gram82_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x43b8b073a672a0726072b37072b5b073b3a0b250b073a372a072b3a0327072b5b073a372a072b3a072a03270b250b073a072b052b3a072a0b210b073a051b3a0a1203120a372a072327072507120 box30328_27_gram82_run0_eq (box30328_27_gram82_run32_eq)

private def box30328_27_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram82_run32 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram82_left : Option (Grid 12) := box30328_27_gram82_leftRows.map Grid.ofRows
private theorem box30328_27_gram82_left_eq : splitChild? row30328Orientation.signs box30328_27_gram82_run32 0 0 5 7 (-198838377856108) false = box30328_27_gram82_left := by decide +kernel

private def box30328_27_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram82_run32 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram82_right : Option (Grid 12) := box30328_27_gram82_rightRows.map Grid.ofRows
private theorem box30328_27_gram82_right_eq : splitChild? row30328Orientation.signs box30328_27_gram82_run32 0 0 5 7 (-198838377856108) true = box30328_27_gram82_right := by decide +kernel

private def box30328_27_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram82_left.bind (run row30328Orientation.signs 8 0x80738753657274b153b7a8b571a5ba75))).map Grid.toRows)
private def box30328_27_gram83_run0 : Option (Grid 12) := box30328_27_gram83_run0Rows.map Grid.ofRows
private theorem box30328_27_gram83_run0_eq : (box30328_27_gram82_left.bind (run row30328Orientation.signs 8 0x80738753657274b153b7a8b571a5ba75)) = box30328_27_gram83_run0 := by decide +kernel

private theorem box30328_27_gram83_run : box30328_27_gram82_left.bind (run row30328Orientation.signs 8 0x80738753657274b153b7a8b571a5ba75) = box30328_27_gram83_run0 :=
  box30328_27_gram83_run0_eq

private def box30328_27_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram83_run0 0 0 0 5 (112947225877595) false).map Grid.toRows)
private def box30328_27_gram83_left : Option (Grid 12) := box30328_27_gram83_leftRows.map Grid.ofRows
private theorem box30328_27_gram83_left_eq : splitChild? row30328Orientation.signs box30328_27_gram83_run0 0 0 0 5 (112947225877595) false = box30328_27_gram83_left := by decide +kernel

private def box30328_27_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram83_run0 0 0 0 5 (112947225877595) true).map Grid.toRows)
private def box30328_27_gram83_right : Option (Grid 12) := box30328_27_gram83_rightRows.map Grid.ofRows
private theorem box30328_27_gram83_right_eq : splitChild? row30328Orientation.signs box30328_27_gram83_run0 0 0 0 5 (112947225877595) true = box30328_27_gram83_right := by decide +kernel

private def box30328_27_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram83_left.bind (run row30328Orientation.signs 32 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8607386536370652063b86073865363b8865365b0637063b853b772b586536372617260726052b37063708650b250321031b772b5b0524251a05165b0b2502150))).map Grid.toRows)
private def box30328_27_gram84_run0 : Option (Grid 12) := box30328_27_gram84_run0Rows.map Grid.ofRows
private theorem box30328_27_gram84_run0_eq : (box30328_27_gram83_left.bind (run row30328Orientation.signs 32 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8607386536370652063b86073865363b8865365b0637063b853b772b586536372617260726052b37063708650b250321031b772b5b0524251a05165b0b2502150)) = box30328_27_gram84_run0 := by decide +kernel

private def box30328_27_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram84_run0.bind (run row30328Orientation.signs 32 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8))).map Grid.toRows)
private def box30328_27_gram84_run32 : Option (Grid 12) := box30328_27_gram84_run32Rows.map Grid.ofRows
private theorem box30328_27_gram84_run32_eq : (box30328_27_gram84_run0.bind (run row30328Orientation.signs 32 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8)) = box30328_27_gram84_run32 := by decide +kernel

private def box30328_27_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram84_run32.bind (run row30328Orientation.signs 3 0x63b882b63176))).map Grid.toRows)
private def box30328_27_gram84_run64 : Option (Grid 12) := box30328_27_gram84_run64Rows.map Grid.ofRows
private theorem box30328_27_gram84_run64_eq : (box30328_27_gram84_run32.bind (run row30328Orientation.signs 3 0x63b882b63176)) = box30328_27_gram84_run64 := by decide +kernel

private theorem box30328_27_gram84_run : box30328_27_gram83_left.bind (run row30328Orientation.signs 67 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8607386536370652063b86073865363b8865365b0637063b853b772b586536372617260726052b37063708650b250321031b772b5b0524251a05165b0b2502150) = box30328_27_gram84_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8607386536370652063b86073865363b8865365b0637063b853b772b586536372617260726052b37063708650b250321031b772b5b0524251a05165b0b2502150 box30328_27_gram84_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8 box30328_27_gram84_run32_eq (box30328_27_gram84_run64_eq))

private def box30328_27_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram84_run64 0 0 0 7 (101651607059009) false).map Grid.toRows)
private def box30328_27_gram84_left : Option (Grid 12) := box30328_27_gram84_leftRows.map Grid.ofRows
private theorem box30328_27_gram84_left_eq : splitChild? row30328Orientation.signs box30328_27_gram84_run64 0 0 0 7 (101651607059009) false = box30328_27_gram84_left := by decide +kernel

private def box30328_27_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram84_run64 0 0 0 7 (101651607059009) true).map Grid.toRows)
private def box30328_27_gram84_right : Option (Grid 12) := box30328_27_gram84_rightRows.map Grid.ofRows
private theorem box30328_27_gram84_right_eq : splitChild? row30328Orientation.signs box30328_27_gram84_run64 0 0 0 7 (101651607059009) true = box30328_27_gram84_right := by decide +kernel

private def box30328_27_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram84_left.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a253824382a3726372a8328532a43264324271423174807130312064a9827687657483726343828672a3728052873276326532a432427142314031a6b0321063b882b67483b07386538253a372a07260728732637031706520712031203210))).map Grid.toRows)
private def box30328_27_gram85_run0 : Option (Grid 12) := box30328_27_gram85_run0Rows.map Grid.ofRows
private theorem box30328_27_gram85_run0_eq : (box30328_27_gram84_left.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a253824382a3726372a8328532a43264324271423174807130312064a9827687657483726343828672a3728052873276326532a432427142314031a6b0321063b882b67483b07386538253a372a07260728732637031706520712031203210)) = box30328_27_gram85_run0 := by decide +kernel

private def box30328_27_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram85_run0.bind (run row30328Orientation.signs 20 0xa28442a34263a25343a253824382a3726372a8328532a43264324271423174807130312064a98276))).map Grid.toRows)
private def box30328_27_gram85_run32 : Option (Grid 12) := box30328_27_gram85_run32Rows.map Grid.ofRows
private theorem box30328_27_gram85_run32_eq : (box30328_27_gram85_run0.bind (run row30328Orientation.signs 20 0xa28442a34263a25343a253824382a3726372a8328532a43264324271423174807130312064a98276)) = box30328_27_gram85_run32 := by decide +kernel

private theorem box30328_27_gram85_run : box30328_27_gram84_left.bind (run row30328Orientation.signs 52 0xa28442a34263a25343a253824382a3726372a8328532a43264324271423174807130312064a9827687657483726343828672a3728052873276326532a432427142314031a6b0321063b882b67483b07386538253a372a07260728732637031706520712031203210) = box30328_27_gram85_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0xa28442a34263a25343a253824382a3726372a8328532a43264324271423174807130312064a9827687657483726343828672a3728052873276326532a432427142314031a6b0321063b882b67483b07386538253a372a07260728732637031706520712031203210 box30328_27_gram85_run0_eq (box30328_27_gram85_run32_eq)

def box30328_27_gram85 : Tree 12 := .close 52 0xa28442a34263a25343a253824382a3726372a8328532a43264324271423174807130312064a9827687657483726343828672a3728052873276326532a432427142314031a6b0321063b882b67483b07386538253a372a07260728732637031706520712031203210
private theorem box30328_27_gram85_checked : box30328_27_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram85_run (by decide +kernel)

private def box30328_27_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram84_right.bind (run row30328Orientation.signs 32 0xa372a342427174614361612064a963b87483607372638653a25343a2a48253824382a37263726072a832873276328532a43242714231a6b0652071203120321063b882767483b0736073865382536572a37263726172a07260728732327031707150723065203120))).map Grid.toRows)
private def box30328_27_gram86_run0 : Option (Grid 12) := box30328_27_gram86_run0Rows.map Grid.ofRows
private theorem box30328_27_gram86_run0_eq : (box30328_27_gram84_right.bind (run row30328Orientation.signs 32 0xa372a342427174614361612064a963b87483607372638653a25343a2a48253824382a37263726072a832873276328532a43242714231a6b0652071203120321063b882767483b0736073865382536572a37263726172a07260728732327031707150723065203120)) = box30328_27_gram86_run0 := by decide +kernel

private def box30328_27_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram86_run0.bind (run row30328Orientation.signs 20 0xa372a342427174614361612064a963b87483607372638653a25343a2a48253824382a37263726072))).map Grid.toRows)
private def box30328_27_gram86_run32 : Option (Grid 12) := box30328_27_gram86_run32Rows.map Grid.ofRows
private theorem box30328_27_gram86_run32_eq : (box30328_27_gram86_run0.bind (run row30328Orientation.signs 20 0xa372a342427174614361612064a963b87483607372638653a25343a2a48253824382a37263726072)) = box30328_27_gram86_run32 := by decide +kernel

private theorem box30328_27_gram86_run : box30328_27_gram84_right.bind (run row30328Orientation.signs 52 0xa372a342427174614361612064a963b87483607372638653a25343a2a48253824382a37263726072a832873276328532a43242714231a6b0652071203120321063b882767483b0736073865382536572a37263726172a07260728732327031707150723065203120) = box30328_27_gram86_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0xa372a342427174614361612064a963b87483607372638653a25343a2a48253824382a37263726072a832873276328532a43242714231a6b0652071203120321063b882767483b0736073865382536572a37263726172a07260728732327031707150723065203120 box30328_27_gram86_run0_eq (box30328_27_gram86_run32_eq)

def box30328_27_gram86 : Tree 12 := .close 52 0xa372a342427174614361612064a963b87483607372638653a25343a2a48253824382a37263726072a832873276328532a43242714231a6b0652071203120321063b882767483b0736073865382536572a37263726172a07260728732327031707150723065203120
private theorem box30328_27_gram86_checked : box30328_27_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram86_run (by decide +kernel)

def box30328_27_gram84 : Tree 12 := .split 67 0x63b882b631766073865382536370652063b8607386536370652063b882b6607386536370652063b8607386536370652063b860738653652063b86073a85386536370652063b8607386536370652063b86073865363b8865365b0637063b853b772b586536372617260726052b37063708650b250321031b772b5b0524251a05165b0b2502150 0 7 (101651607059009) box30328_27_gram85 box30328_27_gram86
private theorem box30328_27_gram84_checked : box30328_27_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram84_run box30328_27_gram84_left_eq box30328_27_gram84_right_eq box30328_27_gram85_checked box30328_27_gram86_checked

private def box30328_27_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram83_right.bind (run row30328Orientation.signs 32 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b86073865363b88653652063b860738653637063b86073865363b8865365b0637063b861726072865053b772b5657265b0b370b25031206072b0524251a051725071502150))).map Grid.toRows)
private def box30328_27_gram87_run0 : Option (Grid 12) := box30328_27_gram87_run0Rows.map Grid.ofRows
private theorem box30328_27_gram87_run0_eq : (box30328_27_gram83_right.bind (run row30328Orientation.signs 32 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b86073865363b88653652063b860738653637063b86073865363b8865365b0637063b861726072865053b772b5657265b0b370b25031206072b0524251a051725071502150)) = box30328_27_gram87_run0 := by decide +kernel

private def box30328_27_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram87_run0.bind (run row30328Orientation.signs 32 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b860738653))).map Grid.toRows)
private def box30328_27_gram87_run32 : Option (Grid 12) := box30328_27_gram87_run32Rows.map Grid.ofRows
private theorem box30328_27_gram87_run32_eq : (box30328_27_gram87_run0.bind (run row30328Orientation.signs 32 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b860738653)) = box30328_27_gram87_run32 := by decide +kernel

private def box30328_27_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram87_run32.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_27_gram87_run64 : Option (Grid 12) := box30328_27_gram87_run64Rows.map Grid.ofRows
private theorem box30328_27_gram87_run64_eq : (box30328_27_gram87_run32.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_27_gram87_run64 := by decide +kernel

private theorem box30328_27_gram87_run : box30328_27_gram83_right.bind (run row30328Orientation.signs 65 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b86073865363b88653652063b860738653637063b86073865363b8865365b0637063b861726072865053b772b5657265b0b370b25031206072b0524251a051725071502150) = box30328_27_gram87_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b86073865363b88653652063b860738653637063b86073865363b8865365b0637063b861726072865053b772b5657265b0b370b25031206072b0524251a051725071502150 box30328_27_gram87_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b860738653 box30328_27_gram87_run32_eq (box30328_27_gram87_run64_eq))

private def box30328_27_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram87_run64 0 0 0 7 (101651607059009) false).map Grid.toRows)
private def box30328_27_gram87_left : Option (Grid 12) := box30328_27_gram87_leftRows.map Grid.ofRows
private theorem box30328_27_gram87_left_eq : splitChild? row30328Orientation.signs box30328_27_gram87_run64 0 0 0 7 (101651607059009) false = box30328_27_gram87_left := by decide +kernel

private def box30328_27_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram87_run64 0 0 0 7 (101651607059009) true).map Grid.toRows)
private def box30328_27_gram87_right : Option (Grid 12) := box30328_27_gram87_rightRows.map Grid.ofRows
private theorem box30328_27_gram87_right_eq : splitChild? row30328Orientation.signs box30328_27_gram87_run64 0 0 0 7 (101651607059009) true = box30328_27_gram87_right := by decide +kernel

private def box30328_27_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram87_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a253824382a3726372a83276328532a432643242714231748064a963b882768765748372638653a2538253a4824382a3726372a832873276326532a4324271a6b07130321063b853b782b67483b07386538253a372a072607242314031b370637031707250873065203210))).map Grid.toRows)
private def box30328_27_gram88_run0 : Option (Grid 12) := box30328_27_gram88_run0Rows.map Grid.ofRows
private theorem box30328_27_gram88_run0_eq : (box30328_27_gram87_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a253824382a3726372a83276328532a432643242714231748064a963b882768765748372638653a2538253a4824382a3726372a832873276326532a4324271a6b07130321063b853b782b67483b07386538253a372a072607242314031b370637031707250873065203210)) = box30328_27_gram88_run0 := by decide +kernel

private def box30328_27_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram88_run0.bind (run row30328Orientation.signs 27 0xa28442a34263a853a25343a253824382a3726372a83276328532a432643242714231748064a963b882768765748372638653a2538253))).map Grid.toRows)
private def box30328_27_gram88_run32 : Option (Grid 12) := box30328_27_gram88_run32Rows.map Grid.ofRows
private theorem box30328_27_gram88_run32_eq : (box30328_27_gram88_run0.bind (run row30328Orientation.signs 27 0xa28442a34263a853a25343a253824382a3726372a83276328532a432643242714231748064a963b882768765748372638653a2538253)) = box30328_27_gram88_run32 := by decide +kernel

private theorem box30328_27_gram88_run : box30328_27_gram87_left.bind (run row30328Orientation.signs 59 0xa28442a34263a853a25343a253824382a3726372a83276328532a432643242714231748064a963b882768765748372638653a2538253a4824382a3726372a832873276326532a4324271a6b07130321063b853b782b67483b07386538253a372a072607242314031b370637031707250873065203210) = box30328_27_gram88_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0xa28442a34263a853a25343a253824382a3726372a83276328532a432643242714231748064a963b882768765748372638653a2538253a4824382a3726372a832873276326532a4324271a6b07130321063b853b782b67483b07386538253a372a072607242314031b370637031707250873065203210 box30328_27_gram88_run0_eq (box30328_27_gram88_run32_eq)

def box30328_27_gram88 : Tree 12 := .close 59 0xa28442a34263a853a25343a253824382a3726372a83276328532a432643242714231748064a963b882768765748372638653a2538253a4824382a3726372a832873276326532a4324271a6b07130321063b853b782b67483b07386538253a372a072607242314031b370637031707250873065203210
private theorem box30328_27_gram88_checked : box30328_27_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram87_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram88_run (by decide +kernel)

private def box30328_27_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram87_right.bind (run row30328Orientation.signs 32 0x4083407374a243a2a48274824382a872a3728052873285324271748032108276748380738653a2538253a372873274b140315370327031708750725071507230))).map Grid.toRows)
private def box30328_27_gram89_run0 : Option (Grid 12) := box30328_27_gram89_run0Rows.map Grid.ofRows
private theorem box30328_27_gram89_run0_eq : (box30328_27_gram87_right.bind (run row30328Orientation.signs 32 0x4083407374a243a2a48274824382a872a3728052873285324271748032108276748380738653a2538253a372873274b140315370327031708750725071507230)) = box30328_27_gram89_run0 := by decide +kernel

private theorem box30328_27_gram89_run : box30328_27_gram87_right.bind (run row30328Orientation.signs 32 0x4083407374a243a2a48274824382a872a3728052873285324271748032108276748380738653a2538253a372873274b140315370327031708750725071507230) = box30328_27_gram89_run0 :=
  box30328_27_gram89_run0_eq

def box30328_27_gram89 : Tree 12 := .close 32 0x4083407374a243a2a48274824382a872a3728052873285324271748032108276748380738653a2538253a372873274b140315370327031708750725071507230
private theorem box30328_27_gram89_checked : box30328_27_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram87_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram89_run (by decide +kernel)

def box30328_27_gram87 : Tree 12 := .split 65 0x63b8317680736073865380526370652063b882b687656073a85386536370652063b860738653825363706520321063b882b63176607386536370652063b86073865363b88653652063b860738653637063b86073865363b8865365b0637063b861726072865053b772b5657265b0b370b25031206072b0524251a051725071502150 0 7 (101651607059009) box30328_27_gram88 box30328_27_gram89
private theorem box30328_27_gram87_checked : box30328_27_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram83_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram87_run box30328_27_gram87_left_eq box30328_27_gram87_right_eq box30328_27_gram88_checked box30328_27_gram89_checked

def box30328_27_gram83 : Tree 12 := .split 8 0x80738753657274b153b7a8b571a5ba75 0 5 (112947225877595) box30328_27_gram84 box30328_27_gram87
private theorem box30328_27_gram83_checked : box30328_27_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram83_run box30328_27_gram83_left_eq box30328_27_gram83_right_eq box30328_27_gram84_checked box30328_27_gram87_checked

private def box30328_27_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram82_right.bind (run row30328Orientation.signs 12 0x63b886a082308073a8538753a372321053b731b7a8b571a5))).map Grid.toRows)
private def box30328_27_gram90_run0 : Option (Grid 12) := box30328_27_gram90_run0Rows.map Grid.ofRows
private theorem box30328_27_gram90_run0_eq : (box30328_27_gram82_right.bind (run row30328Orientation.signs 12 0x63b886a082308073a8538753a372321053b731b7a8b571a5)) = box30328_27_gram90_run0 := by decide +kernel

private theorem box30328_27_gram90_run : box30328_27_gram82_right.bind (run row30328Orientation.signs 12 0x63b886a082308073a8538753a372321053b731b7a8b571a5) = box30328_27_gram90_run0 :=
  box30328_27_gram90_run0_eq

private def box30328_27_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram90_run0 0 0 0 5 (112947225877595) false).map Grid.toRows)
private def box30328_27_gram90_left : Option (Grid 12) := box30328_27_gram90_leftRows.map Grid.ofRows
private theorem box30328_27_gram90_left_eq : splitChild? row30328Orientation.signs box30328_27_gram90_run0 0 0 0 5 (112947225877595) false = box30328_27_gram90_left := by decide +kernel

private def box30328_27_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram90_run0 0 0 0 5 (112947225877595) true).map Grid.toRows)
private def box30328_27_gram90_right : Option (Grid 12) := box30328_27_gram90_rightRows.map Grid.ofRows
private theorem box30328_27_gram90_right_eq : splitChild? row30328Orientation.signs box30328_27_gram90_run0 0 0 0 5 (112947225877595) true = box30328_27_gram90_right := by decide +kernel

private def box30328_27_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram90_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427143616431423164a963b8728674a243a243828672a37263726172876261528732a6326532a4324271423131207410321063b843b882b665838653a2538253a37263724031b3708650713053203120b41072103210b0524251403165b0317031502150))).map Grid.toRows)
private def box30328_27_gram91_run0 : Option (Grid 12) := box30328_27_gram91_run0Rows.map Grid.ofRows
private theorem box30328_27_gram91_run0_eq : (box30328_27_gram90_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427143616431423164a963b8728674a243a243828672a37263726172876261528732a6326532a4324271423131207410321063b843b882b665838653a2538253a37263724031b3708650713053203120b41072103210b0524251403165b0317031502150)) = box30328_27_gram91_run0 := by decide +kernel

private def box30328_27_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram91_run0.bind (run row30328Orientation.signs 24 0xa64343a2a672a372a4326432427143616431423164a963b8728674a243a243828672a37263726172876261528732a632))).map Grid.toRows)
private def box30328_27_gram91_run32 : Option (Grid 12) := box30328_27_gram91_run32Rows.map Grid.ofRows
private theorem box30328_27_gram91_run32_eq : (box30328_27_gram91_run0.bind (run row30328Orientation.signs 24 0xa64343a2a672a372a4326432427143616431423164a963b8728674a243a243828672a37263726172876261528732a632)) = box30328_27_gram91_run32 := by decide +kernel

private theorem box30328_27_gram91_run : box30328_27_gram90_left.bind (run row30328Orientation.signs 56 0xa64343a2a672a372a4326432427143616431423164a963b8728674a243a243828672a37263726172876261528732a6326532a4324271423131207410321063b843b882b665838653a2538253a37263724031b3708650713053203120b41072103210b0524251403165b0317031502150) = box30328_27_gram91_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xa64343a2a672a372a4326432427143616431423164a963b8728674a243a243828672a37263726172876261528732a6326532a4324271423131207410321063b843b882b665838653a2538253a37263724031b3708650713053203120b41072103210b0524251403165b0317031502150 box30328_27_gram91_run0_eq (box30328_27_gram91_run32_eq)

def box30328_27_gram91 : Tree 12 := .close 56 0xa64343a2a672a372a4326432427143616431423164a963b8728674a243a243828672a37263726172876261528732a6326532a4324271423131207410321063b843b882b665838653a2538253a37263724031b3708650713053203120b41072103210b0524251403165b0317031502150
private theorem box30328_27_gram91_checked : box30328_27_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram91_run (by decide +kernel)

private def box30328_27_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram90_right.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a48253824382a3726372a83276324271643164a963b872868276748372638672a3728732a632a4324271741063b843b882b68653a2538253a3726372617265b0865071305320b410321063b8657260724231403165b086a0b37031707120312072b5b0524251a051b2502150))).map Grid.toRows)
private def box30328_27_gram92_run0 : Option (Grid 12) := box30328_27_gram92_run0Rows.map Grid.ofRows
private theorem box30328_27_gram92_run0_eq : (box30328_27_gram90_right.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a48253824382a3726372a83276324271643164a963b872868276748372638672a3728732a632a4324271741063b843b882b68653a2538253a3726372617265b0865071305320b410321063b8657260724231403165b086a0b37031707120312072b5b0524251a051b2502150)) = box30328_27_gram92_run0 := by decide +kernel

private def box30328_27_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram92_run0.bind (run row30328Orientation.signs 28 0xa28442a34263a853a25343a2a48253824382a3726372a83276324271643164a963b872868276748372638672a3728732a632a43242717410))).map Grid.toRows)
private def box30328_27_gram92_run32 : Option (Grid 12) := box30328_27_gram92_run32Rows.map Grid.ofRows
private theorem box30328_27_gram92_run32_eq : (box30328_27_gram92_run0.bind (run row30328Orientation.signs 28 0xa28442a34263a853a25343a2a48253824382a3726372a83276324271643164a963b872868276748372638672a3728732a632a43242717410)) = box30328_27_gram92_run32 := by decide +kernel

private theorem box30328_27_gram92_run : box30328_27_gram90_right.bind (run row30328Orientation.signs 60 0xa28442a34263a853a25343a2a48253824382a3726372a83276324271643164a963b872868276748372638672a3728732a632a4324271741063b843b882b68653a2538253a3726372617265b0865071305320b410321063b8657260724231403165b086a0b37031707120312072b5b0524251a051b2502150) = box30328_27_gram92_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa28442a34263a853a25343a2a48253824382a3726372a83276324271643164a963b872868276748372638672a3728732a632a4324271741063b843b882b68653a2538253a3726372617265b0865071305320b410321063b8657260724231403165b086a0b37031707120312072b5b0524251a051b2502150 box30328_27_gram92_run0_eq (box30328_27_gram92_run32_eq)

def box30328_27_gram92 : Tree 12 := .close 60 0xa28442a34263a853a25343a2a48253824382a3726372a83276324271643164a963b872868276748372638672a3728732a632a4324271741063b843b882b68653a2538253a3726372617265b0865071305320b410321063b8657260724231403165b086a0b37031707120312072b5b0524251a051b2502150
private theorem box30328_27_gram92_checked : box30328_27_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram92_run (by decide +kernel)

def box30328_27_gram90 : Tree 12 := .split 12 0x63b886a082308073a8538753a372321053b731b7a8b571a5 0 5 (112947225877595) box30328_27_gram91 box30328_27_gram92
private theorem box30328_27_gram90_checked : box30328_27_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram90_run box30328_27_gram90_left_eq box30328_27_gram90_right_eq box30328_27_gram91_checked box30328_27_gram92_checked

def box30328_27_gram82 : Tree 12 := .split 39 0x43b8b073a672a0726072b37072b5b073b3a0b250b073a372a072b3a0327072b5b073a372a072b3a072a03270b250b073a072b052b3a072a0b210b073a051b3a0a1203120a372a072327072507120 5 7 (-198838377856108) box30328_27_gram83 box30328_27_gram90
private theorem box30328_27_gram82_checked : box30328_27_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram82_run box30328_27_gram82_left_eq box30328_27_gram82_right_eq box30328_27_gram83_checked box30328_27_gram90_checked

private def box30328_27_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram81_right.bind (run row30328Orientation.signs 24 0x607265b0b370865072b5b05265b0b250b073b052b3a0a1207120b210b0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_27_gram93_run0 : Option (Grid 12) := box30328_27_gram93_run0Rows.map Grid.ofRows
private theorem box30328_27_gram93_run0_eq : (box30328_27_gram81_right.bind (run row30328Orientation.signs 24 0x607265b0b370865072b5b05265b0b250b073b052b3a0a1207120b210b0738073b3a26572a372a0726072327072507230)) = box30328_27_gram93_run0 := by decide +kernel

private theorem box30328_27_gram93_run : box30328_27_gram81_right.bind (run row30328Orientation.signs 24 0x607265b0b370865072b5b05265b0b250b073b052b3a0a1207120b210b0738073b3a26572a372a0726072327072507230) = box30328_27_gram93_run0 :=
  box30328_27_gram93_run0_eq

private def box30328_27_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram93_run0 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram93_left : Option (Grid 12) := box30328_27_gram93_leftRows.map Grid.ofRows
private theorem box30328_27_gram93_left_eq : splitChild? row30328Orientation.signs box30328_27_gram93_run0 0 0 5 7 (-198838377856108) false = box30328_27_gram93_left := by decide +kernel

private def box30328_27_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram93_run0 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram93_right : Option (Grid 12) := box30328_27_gram93_rightRows.map Grid.ofRows
private theorem box30328_27_gram93_right_eq : splitChild? row30328Orientation.signs box30328_27_gram93_run0 0 0 5 7 (-198838377856108) true = box30328_27_gram93_right := by decide +kernel

private def box30328_27_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram93_left.bind (run row30328Orientation.signs 32 0x8520827676b56583807386538052873263708750652080b68276607386538253605287328730321063b882b680b631a586536572a37263726072537032707250))).map Grid.toRows)
private def box30328_27_gram94_run0 : Option (Grid 12) := box30328_27_gram94_run0Rows.map Grid.ofRows
private theorem box30328_27_gram94_run0_eq : (box30328_27_gram93_left.bind (run row30328Orientation.signs 32 0x8520827676b56583807386538052873263708750652080b68276607386538253605287328730321063b882b680b631a586536572a37263726072537032707250)) = box30328_27_gram94_run0 := by decide +kernel

private theorem box30328_27_gram94_run : box30328_27_gram93_left.bind (run row30328Orientation.signs 32 0x8520827676b56583807386538052873263708750652080b68276607386538253605287328730321063b882b680b631a586536572a37263726072537032707250) = box30328_27_gram94_run0 :=
  box30328_27_gram94_run0_eq

def box30328_27_gram94 : Tree 12 := .close 32 0x8520827676b56583807386538052873263708750652080b68276607386538253605287328730321063b882b680b631a586536572a37263726072537032707250
private theorem box30328_27_gram94_checked : box30328_27_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram93_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram94_run (by decide +kernel)

private def box30328_27_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram93_right.bind (run row30328Orientation.signs 32 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a372873265205320321063b8827631a5607382538672a37287325320321063b882b631a586538253a3726372865082305320321063b831a580738753a3728650321053b731b771a56572))).map Grid.toRows)
private def box30328_27_gram95_run0 : Option (Grid 12) := box30328_27_gram95_run0Rows.map Grid.ofRows
private theorem box30328_27_gram95_run0_eq : (box30328_27_gram93_right.bind (run row30328Orientation.signs 32 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a372873265205320321063b8827631a5607382538672a37287325320321063b882b631a586538253a3726372865082305320321063b831a580738753a3728650321053b731b771a56572)) = box30328_27_gram95_run0 := by decide +kernel

private def box30328_27_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram95_run0.bind (run row30328Orientation.signs 32 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a3728732652053203210))).map Grid.toRows)
private def box30328_27_gram95_run32 : Option (Grid 12) := box30328_27_gram95_run32Rows.map Grid.ofRows
private theorem box30328_27_gram95_run32_eq : (box30328_27_gram95_run0.bind (run row30328Orientation.signs 32 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a3728732652053203210)) = box30328_27_gram95_run32 := by decide +kernel

private def box30328_27_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram95_run32.bind (run row30328Orientation.signs 10 0x805353825062805285328250321053b76587b387))).map Grid.toRows)
private def box30328_27_gram95_run64 : Option (Grid 12) := box30328_27_gram95_run64Rows.map Grid.ofRows
private theorem box30328_27_gram95_run64_eq : (box30328_27_gram95_run32.bind (run row30328Orientation.signs 10 0x805353825062805285328250321053b76587b387)) = box30328_27_gram95_run64 := by decide +kernel

private theorem box30328_27_gram95_run : box30328_27_gram93_right.bind (run row30328Orientation.signs 74 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a372873265205320321063b8827631a5607382538672a37287325320321063b882b631a586538253a3726372865082305320321063b831a580738753a3728650321053b731b771a56572) = box30328_27_gram95_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a372873265205320321063b8827631a5607382538672a37287325320321063b882b631a586538253a3726372865082305320321063b831a580738753a3728650321053b731b771a56572 box30328_27_gram95_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a3728732652053203210 box30328_27_gram95_run32_eq (box30328_27_gram95_run64_eq))

def box30328_27_gram95 : Tree 12 := .close 74 0x805353825062805285328250321053b76587b38785768276317672b5768563858765b265658380736073865353826172805287326370762065206120321063b8827631a5876560738672a372873265205320321063b8827631a5607382538672a37287325320321063b882b631a586538253a3726372865082305320321063b831a580738753a3728650321053b731b771a56572
private theorem box30328_27_gram95_checked : box30328_27_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram95_run (by decide +kernel)

def box30328_27_gram93 : Tree 12 := .split 24 0x607265b0b370865072b5b05265b0b250b073b052b3a0a1207120b210b0738073b3a26572a372a0726072327072507230 5 7 (-198838377856108) box30328_27_gram94 box30328_27_gram95
private theorem box30328_27_gram93_checked : box30328_27_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram93_run box30328_27_gram93_left_eq box30328_27_gram93_right_eq box30328_27_gram94_checked box30328_27_gram95_checked

def box30328_27_gram81 : Tree 12 := .split 4 0xb0a5b052a0512150 0 7 (107299416468302) box30328_27_gram82 box30328_27_gram93
theorem box30328_27_gram81_checked : box30328_27_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram73_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram81_run box30328_27_gram81_left_eq box30328_27_gram81_right_eq box30328_27_gram82_checked box30328_27_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
