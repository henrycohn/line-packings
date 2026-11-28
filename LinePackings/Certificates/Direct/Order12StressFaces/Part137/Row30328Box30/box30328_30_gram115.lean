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
private def box30328_30_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram101_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_30_gram115_run0 : Option (Grid 12) := box30328_30_gram115_run0Rows.map Grid.ofRows
private theorem box30328_30_gram115_run0_eq : (box30328_30_gram101_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_30_gram115_run0 := by decide +kernel

private theorem box30328_30_gram115_run : box30328_30_gram101_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_30_gram115_run0 :=
  box30328_30_gram115_run0_eq

private def box30328_30_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram115_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram115_left : Option (Grid 12) := box30328_30_gram115_leftRows.map Grid.ofRows
private theorem box30328_30_gram115_left_eq : splitChild? row30328Orientation.signs box30328_30_gram115_run0 0 0 0 7 (108467895340888) false = box30328_30_gram115_left := by decide +kernel

private def box30328_30_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram115_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram115_right : Option (Grid 12) := box30328_30_gram115_rightRows.map Grid.ofRows
private theorem box30328_30_gram115_right_eq : splitChild? row30328Orientation.signs box30328_30_gram115_run0 0 0 0 7 (108467895340888) true = box30328_30_gram115_right := by decide +kernel

private def box30328_30_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram115_left.bind (run row30328Orientation.signs 25 0x72b5b250b073b3a0a372a072327072b5b250b073b3a0b052b210b073a372b3a072a0b073a051a120b3a7a372a07232707250))).map Grid.toRows)
private def box30328_30_gram116_run0 : Option (Grid 12) := box30328_30_gram116_run0Rows.map Grid.ofRows
private theorem box30328_30_gram116_run0_eq : (box30328_30_gram115_left.bind (run row30328Orientation.signs 25 0x72b5b250b073b3a0a372a072327072b5b250b073b3a0b052b210b073a372b3a072a0b073a051a120b3a7a372a07232707250)) = box30328_30_gram116_run0 := by decide +kernel

private theorem box30328_30_gram116_run : box30328_30_gram115_left.bind (run row30328Orientation.signs 25 0x72b5b250b073b3a0a372a072327072b5b250b073b3a0b052b210b073a372b3a072a0b073a051a120b3a7a372a07232707250) = box30328_30_gram116_run0 :=
  box30328_30_gram116_run0_eq

private def box30328_30_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram116_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram116_left : Option (Grid 12) := box30328_30_gram116_leftRows.map Grid.ofRows
private theorem box30328_30_gram116_left_eq : splitChild? row30328Orientation.signs box30328_30_gram116_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram116_left := by decide +kernel

private def box30328_30_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram116_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram116_right : Option (Grid 12) := box30328_30_gram116_rightRows.map Grid.ofRows
private theorem box30328_30_gram116_right_eq : splitChild? row30328Orientation.signs box30328_30_gram116_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram116_right := by decide +kernel

private def box30328_30_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram116_left.bind (run row30328Orientation.signs 13 0x71a58073875353b7b370b073b3a0a8b5ba756572a37232707250))).map Grid.toRows)
private def box30328_30_gram117_run0 : Option (Grid 12) := box30328_30_gram117_run0Rows.map Grid.ofRows
private theorem box30328_30_gram117_run0_eq : (box30328_30_gram116_left.bind (run row30328Orientation.signs 13 0x71a58073875353b7b370b073b3a0a8b5ba756572a37232707250)) = box30328_30_gram117_run0 := by decide +kernel

private theorem box30328_30_gram117_run : box30328_30_gram116_left.bind (run row30328Orientation.signs 13 0x71a58073875353b7b370b073b3a0a8b5ba756572a37232707250) = box30328_30_gram117_run0 :=
  box30328_30_gram117_run0_eq

private def box30328_30_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram117_run0 0 0 0 5 (114081575582837) false).map Grid.toRows)
private def box30328_30_gram117_left : Option (Grid 12) := box30328_30_gram117_leftRows.map Grid.ofRows
private theorem box30328_30_gram117_left_eq : splitChild? row30328Orientation.signs box30328_30_gram117_run0 0 0 0 5 (114081575582837) false = box30328_30_gram117_left := by decide +kernel

private def box30328_30_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram117_run0 0 0 0 5 (114081575582837) true).map Grid.toRows)
private def box30328_30_gram117_right : Option (Grid 12) := box30328_30_gram117_rightRows.map Grid.ofRows
private theorem box30328_30_gram117_right_eq : splitChild? row30328Orientation.signs box30328_30_gram117_run0 0 0 0 5 (114081575582837) true = box30328_30_gram117_right := by decide +kernel

private def box30328_30_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram117_left.bind (run row30328Orientation.signs 29 0x317663b88653637063b86073865363b88653617263b871a586536370a15063b8a072605265b08650607265b072b5b05260524251a051b2502150))).map Grid.toRows)
private def box30328_30_gram118_run0 : Option (Grid 12) := box30328_30_gram118_run0Rows.map Grid.ofRows
private theorem box30328_30_gram118_run0_eq : (box30328_30_gram117_left.bind (run row30328Orientation.signs 29 0x317663b88653637063b86073865363b88653617263b871a586536370a15063b8a072605265b08650607265b072b5b05260524251a051b2502150)) = box30328_30_gram118_run0 := by decide +kernel

private theorem box30328_30_gram118_run : box30328_30_gram117_left.bind (run row30328Orientation.signs 29 0x317663b88653637063b86073865363b88653617263b871a586536370a15063b8a072605265b08650607265b072b5b05260524251a051b2502150) = box30328_30_gram118_run0 :=
  box30328_30_gram118_run0_eq

private def box30328_30_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram118_run0 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram118_left : Option (Grid 12) := box30328_30_gram118_leftRows.map Grid.ofRows
private theorem box30328_30_gram118_left_eq : splitChild? row30328Orientation.signs box30328_30_gram118_run0 0 0 0 7 (102854215098939) false = box30328_30_gram118_left := by decide +kernel

private def box30328_30_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram118_run0 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram118_right : Option (Grid 12) := box30328_30_gram118_rightRows.map Grid.ofRows
private theorem box30328_30_gram118_right_eq : splitChild? row30328Orientation.signs box30328_30_gram118_run0 0 0 0 7 (102854215098939) true = box30328_30_gram118_right := by decide +kernel

private def box30328_30_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram118_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732a6327632a432427142314031312063b8827672b57483a8538653a2538253a372637287326532b2505320321063b843b882b6b0738653b3706370317071203120))).map Grid.toRows)
private def box30328_30_gram119_run0 : Option (Grid 12) := box30328_30_gram119_run0Rows.map Grid.ofRows
private theorem box30328_30_gram119_run0_eq : (box30328_30_gram118_left.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732a6327632a432427142314031312063b8827672b57483a8538653a2538253a372637287326532b2505320321063b843b882b6b0738653b3706370317071203120)) = box30328_30_gram119_run0 := by decide +kernel

private def box30328_30_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram119_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732))).map Grid.toRows)
private def box30328_30_gram119_run32 : Option (Grid 12) := box30328_30_gram119_run32Rows.map Grid.ofRows
private theorem box30328_30_gram119_run32_eq : (box30328_30_gram119_run0.bind (run row30328Orientation.signs 32 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732)) = box30328_30_gram119_run32 := by decide +kernel

private def box30328_30_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram119_run32.bind (run row30328Orientation.signs 2 0x21a5a284))).map Grid.toRows)
private def box30328_30_gram119_run64 : Option (Grid 12) := box30328_30_gram119_run64Rows.map Grid.ofRows
private theorem box30328_30_gram119_run64_eq : (box30328_30_gram119_run32.bind (run row30328Orientation.signs 2 0x21a5a284)) = box30328_30_gram119_run64 := by decide +kernel

private theorem box30328_30_gram119_run : box30328_30_gram118_left.bind (run row30328Orientation.signs 66 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732a6327632a432427142314031312063b8827672b57483a8538653a2538253a372637287326532b2505320321063b843b882b6b0738653b3706370317071203120) = box30328_30_gram119_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732a6327632a432427142314031312063b8827672b57483a8538653a2538253a372637287326532b2505320321063b843b882b6b0738653b3706370317071203120 box30328_30_gram119_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732 box30328_30_gram119_run32_eq (box30328_30_gram119_run64_eq))

def box30328_30_gram119 : Tree 12 := .close 66 0x21a5a28442a34263a25343a253824382a3726372a83276328532a432643242714231748064a963b8827674838073a853a25343a2a482538243828672a3728052a8328732a6327632a432427142314031312063b8827672b57483a8538653a2538253a372637287326532b2505320321063b843b882b6b0738653b3706370317071203120
private theorem box30328_30_gram119_checked : box30328_30_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram119_run (by decide +kernel)

private def box30328_30_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram118_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37263724271436164316120312064a963b8827674836073a25343a2a48253824382a8728672a37287327632a43242714231321063b843b88276748386538732a6b0b3706370317065207120312063b843b882b6b0736073a853865382536572637261723172a0726072653253703270725082307230))).map Grid.toRows)
private def box30328_30_gram120_run0 : Option (Grid 12) := box30328_30_gram120_run0Rows.map Grid.ofRows
private theorem box30328_30_gram120_run0_eq : (box30328_30_gram118_right.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37263724271436164316120312064a963b8827674836073a25343a2a48253824382a8728672a37287327632a43242714231321063b843b88276748386538732a6b0b3706370317065207120312063b843b882b6b0736073a853865382536572637261723172a0726072653253703270725082307230)) = box30328_30_gram120_run0 := by decide +kernel

private def box30328_30_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram120_run0.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37263724271436164316120312064a963b8827674836073a25343a2a48253824382a8728672a37287327632a43242714231321063b8))).map Grid.toRows)
private def box30328_30_gram120_run32 : Option (Grid 12) := box30328_30_gram120_run32Rows.map Grid.ofRows
private theorem box30328_30_gram120_run32_eq : (box30328_30_gram120_run0.bind (run row30328Orientation.signs 32 0x42a34263a25343a25382a37263724271436164316120312064a963b8827674836073a25343a2a48253824382a8728672a37287327632a43242714231321063b8)) = box30328_30_gram120_run32 := by decide +kernel

private theorem box30328_30_gram120_run : box30328_30_gram118_right.bind (run row30328Orientation.signs 64 0x42a34263a25343a25382a37263724271436164316120312064a963b8827674836073a25343a2a48253824382a8728672a37287327632a43242714231321063b843b88276748386538732a6b0b3706370317065207120312063b843b882b6b0736073a853865382536572637261723172a0726072653253703270725082307230) = box30328_30_gram120_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x42a34263a25343a25382a37263724271436164316120312064a963b8827674836073a25343a2a48253824382a8728672a37287327632a43242714231321063b843b88276748386538732a6b0b3706370317065207120312063b843b882b6b0736073a853865382536572637261723172a0726072653253703270725082307230 box30328_30_gram120_run0_eq (box30328_30_gram120_run32_eq)

def box30328_30_gram120 : Tree 12 := .close 64 0x42a34263a25343a25382a37263724271436164316120312064a963b8827674836073a25343a2a48253824382a8728672a37287327632a43242714231321063b843b88276748386538732a6b0b3706370317065207120312063b843b882b6b0736073a853865382536572637261723172a0726072653253703270725082307230
private theorem box30328_30_gram120_checked : box30328_30_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram120_run (by decide +kernel)

def box30328_30_gram118 : Tree 12 := .split 29 0x317663b88653637063b86073865363b88653617263b871a586536370a15063b8a072605265b08650607265b072b5b05260524251a051b2502150 0 7 (102854215098939) box30328_30_gram119 box30328_30_gram120
private theorem box30328_30_gram118_checked : box30328_30_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram117_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram118_run box30328_30_gram118_left_eq box30328_30_gram118_right_eq box30328_30_gram119_checked box30328_30_gram120_checked

private def box30328_30_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram117_right.bind (run row30328Orientation.signs 28 0x607363b83176865363706520607363b8865363b8865365b063708650605265b0312080738753657263726172b05260524251537072502150))).map Grid.toRows)
private def box30328_30_gram121_run0 : Option (Grid 12) := box30328_30_gram121_run0Rows.map Grid.ofRows
private theorem box30328_30_gram121_run0_eq : (box30328_30_gram117_right.bind (run row30328Orientation.signs 28 0x607363b83176865363706520607363b8865363b8865365b063708650605265b0312080738753657263726172b05260524251537072502150)) = box30328_30_gram121_run0 := by decide +kernel

private theorem box30328_30_gram121_run : box30328_30_gram117_right.bind (run row30328Orientation.signs 28 0x607363b83176865363706520607363b8865363b8865365b063708650605265b0312080738753657263726172b05260524251537072502150) = box30328_30_gram121_run0 :=
  box30328_30_gram121_run0_eq

private def box30328_30_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram121_run0 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram121_left : Option (Grid 12) := box30328_30_gram121_leftRows.map Grid.ofRows
private theorem box30328_30_gram121_left_eq : splitChild? row30328Orientation.signs box30328_30_gram121_run0 0 0 0 7 (102854215098939) false = box30328_30_gram121_left := by decide +kernel

private def box30328_30_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram121_run0 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram121_right : Option (Grid 12) := box30328_30_gram121_rightRows.map Grid.ofRows
private theorem box30328_30_gram121_right_eq : splitChild? row30328Orientation.signs box30328_30_gram121_run0 0 0 0 7 (102854215098939) true = box30328_30_gram121_right := by decide +kernel

private def box30328_30_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram121_left.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a4326432427174614361423164a963b8a253a48274825382438286726172a8328732a6327632a4324271423163b8827674838653a2538253a372637287326532321063b843b882b6a8538653a672b370637053703170725071506520))).map Grid.toRows)
private def box30328_30_gram122_run0 : Option (Grid 12) := box30328_30_gram122_run0Rows.map Grid.ofRows
private theorem box30328_30_gram122_run0_eq : (box30328_30_gram121_left.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a4326432427174614361423164a963b8a253a48274825382438286726172a8328732a6327632a4324271423163b8827674838653a2538253a372637287326532321063b843b882b6a8538653a672b370637053703170725071506520)) = box30328_30_gram122_run0 := by decide +kernel

private def box30328_30_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram122_run0.bind (run row30328Orientation.signs 18 0xa64343a2a372a342a4326432427174614361423164a963b8a253a4827482538243828672))).map Grid.toRows)
private def box30328_30_gram122_run32 : Option (Grid 12) := box30328_30_gram122_run32Rows.map Grid.ofRows
private theorem box30328_30_gram122_run32_eq : (box30328_30_gram122_run0.bind (run row30328Orientation.signs 18 0xa64343a2a372a342a4326432427174614361423164a963b8a253a4827482538243828672)) = box30328_30_gram122_run32 := by decide +kernel

private theorem box30328_30_gram122_run : box30328_30_gram121_left.bind (run row30328Orientation.signs 50 0xa64343a2a372a342a4326432427174614361423164a963b8a253a48274825382438286726172a8328732a6327632a4324271423163b8827674838653a2538253a372637287326532321063b843b882b6a8538653a672b370637053703170725071506520) = box30328_30_gram122_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xa64343a2a372a342a4326432427174614361423164a963b8a253a48274825382438286726172a8328732a6327632a4324271423163b8827674838653a2538253a372637287326532321063b843b882b6a8538653a672b370637053703170725071506520 box30328_30_gram122_run0_eq (box30328_30_gram122_run32_eq)

def box30328_30_gram122 : Tree 12 := .close 50 0xa64343a2a372a342a4326432427174614361423164a963b8a253a48274825382438286726172a8328732a6327632a4324271423163b8827674838653a2538253a372637287326532321063b843b882b6a8538653a672b370637053703170725071506520
private theorem box30328_30_gram122_checked : box30328_30_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram121_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram122_run (by decide +kernel)

private def box30328_30_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram121_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram123_run0 : Option (Grid 12) := box30328_30_gram123_run0Rows.map Grid.ofRows
private theorem box30328_30_gram123_run0_eq : (box30328_30_gram121_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram123_run0 := by decide +kernel

private theorem box30328_30_gram123_run : box30328_30_gram121_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram123_run0 :=
  box30328_30_gram123_run0_eq

def box30328_30_gram123 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram123_checked : box30328_30_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram121_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram123_run (by decide +kernel)

def box30328_30_gram121 : Tree 12 := .split 28 0x607363b83176865363706520607363b8865363b8865365b063708650605265b0312080738753657263726172b05260524251537072502150 0 7 (102854215098939) box30328_30_gram122 box30328_30_gram123
private theorem box30328_30_gram121_checked : box30328_30_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram117_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram121_run box30328_30_gram121_left_eq box30328_30_gram121_right_eq box30328_30_gram122_checked box30328_30_gram123_checked

def box30328_30_gram117 : Tree 12 := .split 13 0x71a58073875353b7b370b073b3a0a8b5ba756572a37232707250 0 5 (114081575582837) box30328_30_gram118 box30328_30_gram121
private theorem box30328_30_gram117_checked : box30328_30_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram116_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram117_run box30328_30_gram117_left_eq box30328_30_gram117_right_eq box30328_30_gram118_checked box30328_30_gram121_checked

private def box30328_30_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram116_right.bind (run row30328Orientation.signs 16 0x80738753657253b7b073b370b07374b1b3a0a8b571a5ba75a372a07260723270))).map Grid.toRows)
private def box30328_30_gram124_run0 : Option (Grid 12) := box30328_30_gram124_run0Rows.map Grid.ofRows
private theorem box30328_30_gram124_run0_eq : (box30328_30_gram116_right.bind (run row30328Orientation.signs 16 0x80738753657253b7b073b370b07374b1b3a0a8b571a5ba75a372a07260723270)) = box30328_30_gram124_run0 := by decide +kernel

private theorem box30328_30_gram124_run : box30328_30_gram116_right.bind (run row30328Orientation.signs 16 0x80738753657253b7b073b370b07374b1b3a0a8b571a5ba75a372a07260723270) = box30328_30_gram124_run0 :=
  box30328_30_gram124_run0_eq

private def box30328_30_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram124_run0 0 0 0 5 (114081575582837) false).map Grid.toRows)
private def box30328_30_gram124_left : Option (Grid 12) := box30328_30_gram124_leftRows.map Grid.ofRows
private theorem box30328_30_gram124_left_eq : splitChild? row30328Orientation.signs box30328_30_gram124_run0 0 0 0 5 (114081575582837) false = box30328_30_gram124_left := by decide +kernel

private def box30328_30_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram124_run0 0 0 0 5 (114081575582837) true).map Grid.toRows)
private def box30328_30_gram124_right : Option (Grid 12) := box30328_30_gram124_rightRows.map Grid.ofRows
private theorem box30328_30_gram124_right_eq : splitChild? row30328Orientation.signs box30328_30_gram124_run0 0 0 0 5 (114081575582837) true = box30328_30_gram124_right := by decide +kernel

private def box30328_30_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram124_left.bind (run row30328Orientation.signs 32 0x82b686b06073867280528732825063b882b686728052873282b680538672873282b68653825382305320321063b843b831b7637086507120312072b5b052425165b0b2502150))).map Grid.toRows)
private def box30328_30_gram125_run0 : Option (Grid 12) := box30328_30_gram125_run0Rows.map Grid.ofRows
private theorem box30328_30_gram125_run0_eq : (box30328_30_gram124_left.bind (run row30328Orientation.signs 32 0x82b686b06073867280528732825063b882b686728052873282b680538672873282b68653825382305320321063b843b831b7637086507120312072b5b052425165b0b2502150)) = box30328_30_gram125_run0 := by decide +kernel

private def box30328_30_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram125_run0.bind (run row30328Orientation.signs 3 0x82b686b06073))).map Grid.toRows)
private def box30328_30_gram125_run32 : Option (Grid 12) := box30328_30_gram125_run32Rows.map Grid.ofRows
private theorem box30328_30_gram125_run32_eq : (box30328_30_gram125_run0.bind (run row30328Orientation.signs 3 0x82b686b06073)) = box30328_30_gram125_run32 := by decide +kernel

private theorem box30328_30_gram125_run : box30328_30_gram124_left.bind (run row30328Orientation.signs 35 0x82b686b06073867280528732825063b882b686728052873282b680538672873282b68653825382305320321063b843b831b7637086507120312072b5b052425165b0b2502150) = box30328_30_gram125_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x82b686b06073867280528732825063b882b686728052873282b680538672873282b68653825382305320321063b843b831b7637086507120312072b5b052425165b0b2502150 box30328_30_gram125_run0_eq (box30328_30_gram125_run32_eq)

private def box30328_30_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram125_run32 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram125_left : Option (Grid 12) := box30328_30_gram125_leftRows.map Grid.ofRows
private theorem box30328_30_gram125_left_eq : splitChild? row30328Orientation.signs box30328_30_gram125_run32 0 0 0 7 (102854215098939) false = box30328_30_gram125_left := by decide +kernel

private def box30328_30_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram125_run32 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram125_right : Option (Grid 12) := box30328_30_gram125_rightRows.map Grid.ofRows
private theorem box30328_30_gram125_right_eq : splitChild? row30328Orientation.signs box30328_30_gram125_run32 0 0 0 7 (102854215098939) true = box30328_30_gram125_right := by decide +kernel

private def box30328_30_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram125_left.bind (run row30328Orientation.signs 30 0x42a34283a25343a253824382a37242717480713082768765658374838653a25382538053a37263728052873265324031532031207210321063b83170))).map Grid.toRows)
private def box30328_30_gram126_run0 : Option (Grid 12) := box30328_30_gram126_run0Rows.map Grid.ofRows
private theorem box30328_30_gram126_run0_eq : (box30328_30_gram125_left.bind (run row30328Orientation.signs 30 0x42a34283a25343a253824382a37242717480713082768765658374838653a25382538053a37263728052873265324031532031207210321063b83170)) = box30328_30_gram126_run0 := by decide +kernel

private theorem box30328_30_gram126_run : box30328_30_gram125_left.bind (run row30328Orientation.signs 30 0x42a34283a25343a253824382a37242717480713082768765658374838653a25382538053a37263728052873265324031532031207210321063b83170) = box30328_30_gram126_run0 :=
  box30328_30_gram126_run0_eq

def box30328_30_gram126 : Tree 12 := .close 30 0x42a34283a25343a253824382a37242717480713082768765658374838653a25382538053a37263728052873265324031532031207210321063b83170
private theorem box30328_30_gram126_checked : box30328_30_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram126_run (by decide +kernel)

private def box30328_30_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram125_right.bind (run row30328Orientation.signs 32 0x874374a243a2a48274824382a872a3728762873242714231748072868276748372638653a2538253805343a24382a37263728052873276326532427142314031713053203120321063b843b88276748386728732b370317082507230))).map Grid.toRows)
private def box30328_30_gram127_run0 : Option (Grid 12) := box30328_30_gram127_run0Rows.map Grid.ofRows
private theorem box30328_30_gram127_run0_eq : (box30328_30_gram125_right.bind (run row30328Orientation.signs 32 0x874374a243a2a48274824382a872a3728762873242714231748072868276748372638653a2538253805343a24382a37263728052873276326532427142314031713053203120321063b843b88276748386728732b370317082507230)) = box30328_30_gram127_run0 := by decide +kernel

private def box30328_30_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram127_run0.bind (run row30328Orientation.signs 14 0x874374a243a2a48274824382a872a372876287324271423174807286))).map Grid.toRows)
private def box30328_30_gram127_run32 : Option (Grid 12) := box30328_30_gram127_run32Rows.map Grid.ofRows
private theorem box30328_30_gram127_run32_eq : (box30328_30_gram127_run0.bind (run row30328Orientation.signs 14 0x874374a243a2a48274824382a872a372876287324271423174807286)) = box30328_30_gram127_run32 := by decide +kernel

private theorem box30328_30_gram127_run : box30328_30_gram125_right.bind (run row30328Orientation.signs 46 0x874374a243a2a48274824382a872a3728762873242714231748072868276748372638653a2538253805343a24382a37263728052873276326532427142314031713053203120321063b843b88276748386728732b370317082507230) = box30328_30_gram127_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x874374a243a2a48274824382a872a3728762873242714231748072868276748372638653a2538253805343a24382a37263728052873276326532427142314031713053203120321063b843b88276748386728732b370317082507230 box30328_30_gram127_run0_eq (box30328_30_gram127_run32_eq)

def box30328_30_gram127 : Tree 12 := .close 46 0x874374a243a2a48274824382a872a3728762873242714231748072868276748372638653a2538253805343a24382a37263728052873276326532427142314031713053203120321063b843b88276748386728732b370317082507230
private theorem box30328_30_gram127_checked : box30328_30_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram125_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram127_run (by decide +kernel)

def box30328_30_gram125 : Tree 12 := .split 35 0x82b686b06073867280528732825063b882b686728052873282b680538672873282b68653825382305320321063b843b831b7637086507120312072b5b052425165b0b2502150 0 7 (102854215098939) box30328_30_gram126 box30328_30_gram127
private theorem box30328_30_gram125_checked : box30328_30_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram125_run box30328_30_gram125_left_eq box30328_30_gram125_right_eq box30328_30_gram126_checked box30328_30_gram127_checked

private def box30328_30_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram124_right.bind (run row30328Orientation.signs 9 0x8230321043b831b7712031204210b0522150))).map Grid.toRows)
private def box30328_30_gram128_run0 : Option (Grid 12) := box30328_30_gram128_run0Rows.map Grid.ofRows
private theorem box30328_30_gram128_run0_eq : (box30328_30_gram124_right.bind (run row30328Orientation.signs 9 0x8230321043b831b7712031204210b0522150)) = box30328_30_gram128_run0 := by decide +kernel

private theorem box30328_30_gram128_run : box30328_30_gram124_right.bind (run row30328Orientation.signs 9 0x8230321043b831b7712031204210b0522150) = box30328_30_gram128_run0 :=
  box30328_30_gram128_run0_eq

private def box30328_30_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram128_run0 0 0 0 7 (102854215098939) false).map Grid.toRows)
private def box30328_30_gram128_left : Option (Grid 12) := box30328_30_gram128_leftRows.map Grid.ofRows
private theorem box30328_30_gram128_left_eq : splitChild? row30328Orientation.signs box30328_30_gram128_run0 0 0 0 7 (102854215098939) false = box30328_30_gram128_left := by decide +kernel

private def box30328_30_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram128_run0 0 0 0 7 (102854215098939) true).map Grid.toRows)
private def box30328_30_gram128_right : Option (Grid 12) := box30328_30_gram128_rightRows.map Grid.ofRows
private theorem box30328_30_gram128_right_eq : splitChild? row30328Orientation.signs box30328_30_gram128_run0 0 0 0 7 (102854215098939) true = box30328_30_gram128_right := by decide +kernel

private def box30328_30_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram128_left.bind (run row30328Orientation.signs 32 0xa28442a3426343a2a4824382a842a832a43264324271748064a963b8827674838073a25343828672a372876280528732a632a432427142314031741063b843b882b6a8538653a2538253a372637265b086a071305320b4103210b073a853a672a372a07260724031b37031707210))).map Grid.toRows)
private def box30328_30_gram129_run0 : Option (Grid 12) := box30328_30_gram129_run0Rows.map Grid.ofRows
private theorem box30328_30_gram129_run0_eq : (box30328_30_gram128_left.bind (run row30328Orientation.signs 32 0xa28442a3426343a2a4824382a842a832a43264324271748064a963b8827674838073a25343828672a372876280528732a632a432427142314031741063b843b882b6a8538653a2538253a372637265b086a071305320b4103210b073a853a672a372a07260724031b37031707210)) = box30328_30_gram129_run0 := by decide +kernel

private def box30328_30_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram129_run0.bind (run row30328Orientation.signs 23 0xa28442a3426343a2a4824382a842a832a43264324271748064a963b8827674838073a25343828672a37287628052))).map Grid.toRows)
private def box30328_30_gram129_run32 : Option (Grid 12) := box30328_30_gram129_run32Rows.map Grid.ofRows
private theorem box30328_30_gram129_run32_eq : (box30328_30_gram129_run0.bind (run row30328Orientation.signs 23 0xa28442a3426343a2a4824382a842a832a43264324271748064a963b8827674838073a25343828672a37287628052)) = box30328_30_gram129_run32 := by decide +kernel

private theorem box30328_30_gram129_run : box30328_30_gram128_left.bind (run row30328Orientation.signs 55 0xa28442a3426343a2a4824382a842a832a43264324271748064a963b8827674838073a25343828672a372876280528732a632a432427142314031741063b843b882b6a8538653a2538253a372637265b086a071305320b4103210b073a853a672a372a07260724031b37031707210) = box30328_30_gram129_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0xa28442a3426343a2a4824382a842a832a43264324271748064a963b8827674838073a25343828672a372876280528732a632a432427142314031741063b843b882b6a8538653a2538253a372637265b086a071305320b4103210b073a853a672a372a07260724031b37031707210 box30328_30_gram129_run0_eq (box30328_30_gram129_run32_eq)

def box30328_30_gram129 : Tree 12 := .close 55 0xa28442a3426343a2a4824382a842a832a43264324271748064a963b8827674838073a25343828672a372876280528732a632a432427142314031741063b843b882b6a8538653a2538253a372637265b086a071305320b4103210b073a853a672a372a07260724031b37031707210
private theorem box30328_30_gram129_checked : box30328_30_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram129_run (by decide +kernel)

private def box30328_30_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram128_right.bind (run row30328Orientation.signs 32 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a8538653a2538253a37263728732653271305320b410321063b882b672b58653403165b086a063703170b250712043b853b7b073a853a6726572a3726072b3707230))).map Grid.toRows)
private def box30328_30_gram130_run0 : Option (Grid 12) := box30328_30_gram130_run0Rows.map Grid.ofRows
private theorem box30328_30_gram130_run0_eq : (box30328_30_gram128_right.bind (run row30328Orientation.signs 32 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a8538653a2538253a37263728732653271305320b410321063b882b672b58653403165b086a063703170b250712043b853b7b073a853a6726572a3726072b3707230)) = box30328_30_gram130_run0 := by decide +kernel

private def box30328_30_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram130_run0.bind (run row30328Orientation.signs 32 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a853))).map Grid.toRows)
private def box30328_30_gram130_run32 : Option (Grid 12) := box30328_30_gram130_run32Rows.map Grid.ofRows
private theorem box30328_30_gram130_run32_eq : (box30328_30_gram130_run0.bind (run row30328Orientation.signs 32 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a853)) = box30328_30_gram130_run32 := by decide +kernel

private def box30328_30_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram130_run32.bind (run row30328Orientation.signs 6 0x42a8429797a692a672868276))).map Grid.toRows)
private def box30328_30_gram130_run64 : Option (Grid 12) := box30328_30_gram130_run64Rows.map Grid.ofRows
private theorem box30328_30_gram130_run64_eq : (box30328_30_gram130_run32.bind (run row30328Orientation.signs 6 0x42a8429797a692a672868276)) = box30328_30_gram130_run64 := by decide +kernel

private theorem box30328_30_gram130_run : box30328_30_gram128_right.bind (run row30328Orientation.signs 70 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a8538653a2538253a37263728732653271305320b410321063b882b672b58653403165b086a063703170b250712043b853b7b073a853a6726572a3726072b3707230) = box30328_30_gram130_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a8538653a2538253a37263728732653271305320b410321063b882b672b58653403165b086a063703170b250712043b853b7b073a853a6726572a3726072b3707230 box30328_30_gram130_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a853 box30328_30_gram130_run32_eq (box30328_30_gram130_run64_eq))

def box30328_30_gram130 : Tree 12 := .close 70 0x42a8429797a692a67286827672a57685a28442a3658342837263a8538653a253825374a243a2a482748253824382a3726372a8328732a6327632853265324271423163b843b882767483a8538653a2538253a37263728732653271305320b410321063b882b672b58653403165b086a063703170b250712043b853b7b073a853a6726572a3726072b3707230
private theorem box30328_30_gram130_checked : box30328_30_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram130_run (by decide +kernel)

def box30328_30_gram128 : Tree 12 := .split 9 0x8230321043b831b7712031204210b0522150 0 7 (102854215098939) box30328_30_gram129 box30328_30_gram130
private theorem box30328_30_gram128_checked : box30328_30_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram128_run box30328_30_gram128_left_eq box30328_30_gram128_right_eq box30328_30_gram129_checked box30328_30_gram130_checked

def box30328_30_gram124 : Tree 12 := .split 16 0x80738753657253b7b073b370b07374b1b3a0a8b571a5ba75a372a07260723270 0 5 (114081575582837) box30328_30_gram125 box30328_30_gram128
private theorem box30328_30_gram124_checked : box30328_30_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram124_run box30328_30_gram124_left_eq box30328_30_gram124_right_eq box30328_30_gram125_checked box30328_30_gram128_checked

def box30328_30_gram116 : Tree 12 := .split 25 0x72b5b250b073b3a0a372a072327072b5b250b073b3a0b052b210b073a372b3a072a0b073a051a120b3a7a372a07232707250 5 7 (-199598293162056) box30328_30_gram117 box30328_30_gram124
private theorem box30328_30_gram116_checked : box30328_30_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram115_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram116_run box30328_30_gram116_left_eq box30328_30_gram116_right_eq box30328_30_gram117_checked box30328_30_gram124_checked

private def box30328_30_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram115_right.bind (run row30328Orientation.signs 18 0x72b5b370b250b073b052b3a0a150b210b073a051b3a7a372a172a0723270725071507230))).map Grid.toRows)
private def box30328_30_gram131_run0 : Option (Grid 12) := box30328_30_gram131_run0Rows.map Grid.ofRows
private theorem box30328_30_gram131_run0_eq : (box30328_30_gram115_right.bind (run row30328Orientation.signs 18 0x72b5b370b250b073b052b3a0a150b210b073a051b3a7a372a172a0723270725071507230)) = box30328_30_gram131_run0 := by decide +kernel

private theorem box30328_30_gram131_run : box30328_30_gram115_right.bind (run row30328Orientation.signs 18 0x72b5b370b250b073b052b3a0a150b210b073a051b3a7a372a172a0723270725071507230) = box30328_30_gram131_run0 :=
  box30328_30_gram131_run0_eq

private def box30328_30_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram131_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram131_left : Option (Grid 12) := box30328_30_gram131_leftRows.map Grid.ofRows
private theorem box30328_30_gram131_left_eq : splitChild? row30328Orientation.signs box30328_30_gram131_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram131_left := by decide +kernel

private def box30328_30_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram131_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram131_right : Option (Grid 12) := box30328_30_gram131_rightRows.map Grid.ofRows
private theorem box30328_30_gram131_right_eq : splitChild? row30328Orientation.signs box30328_30_gram131_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram131_right := by decide +kernel

private def box30328_30_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram131_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram132_run0 : Option (Grid 12) := box30328_30_gram132_run0Rows.map Grid.ofRows
private theorem box30328_30_gram132_run0_eq : (box30328_30_gram131_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram132_run0 := by decide +kernel

private theorem box30328_30_gram132_run : box30328_30_gram131_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram132_run0 :=
  box30328_30_gram132_run0_eq

def box30328_30_gram132 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram132_checked : box30328_30_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram132_run (by decide +kernel)

private def box30328_30_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram131_right.bind (run row30328Orientation.signs 32 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520321063b882b631a5607386538253a3726370321063b853b731a58653a372605265b0b37063708650823032108073875361723172b052605253b771a5b2756572))).map Grid.toRows)
private def box30328_30_gram133_run0 : Option (Grid 12) := box30328_30_gram133_run0Rows.map Grid.ofRows
private theorem box30328_30_gram133_run0_eq : (box30328_30_gram131_right.bind (run row30328Orientation.signs 32 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520321063b882b631a5607386538253a3726370321063b853b731a58653a372605265b0b37063708650823032108073875361723172b052605253b771a5b2756572)) = box30328_30_gram133_run0 := by decide +kernel

private def box30328_30_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram133_run0.bind (run row30328Orientation.signs 32 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520))).map Grid.toRows)
private def box30328_30_gram133_run32 : Option (Grid 12) := box30328_30_gram133_run32Rows.map Grid.ofRows
private theorem box30328_30_gram133_run32_eq : (box30328_30_gram133_run0.bind (run row30328Orientation.signs 32 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520)) = box30328_30_gram133_run32 := by decide +kernel

private def box30328_30_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram133_run32.bind (run row30328Orientation.signs 4 0x8520827672b57685))).map Grid.toRows)
private def box30328_30_gram133_run64 : Option (Grid 12) := box30328_30_gram133_run64Rows.map Grid.ofRows
private theorem box30328_30_gram133_run64_eq : (box30328_30_gram133_run32.bind (run row30328Orientation.signs 4 0x8520827672b57685)) = box30328_30_gram133_run64 := by decide +kernel

private theorem box30328_30_gram133_run : box30328_30_gram131_right.bind (run row30328Orientation.signs 68 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520321063b882b631a5607386538253a3726370321063b853b731a58653a372605265b0b37063708650823032108073875361723172b052605253b771a5b2756572) = box30328_30_gram133_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520321063b882b631a5607386538253a3726370321063b853b731a58653a372605265b0b37063708650823032108073875361723172b052605253b771a5b2756572 box30328_30_gram133_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520 box30328_30_gram133_run32_eq (box30328_30_gram133_run64_eq))

def box30328_30_gram133 : Tree 12 := .close 68 0x8520827672b57685b26580738653538280528732637076206520321063b88276317672b58765b265607386538732637065206120321063b8827631a560738653a372873263706520321063b882b631a5607386538253a3726370321063b853b731a58653a372605265b0b37063708650823032108073875361723172b052605253b771a5b2756572
private theorem box30328_30_gram133_checked : box30328_30_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram133_run (by decide +kernel)

def box30328_30_gram131 : Tree 12 := .split 18 0x72b5b370b250b073b052b3a0a150b210b073a051b3a7a372a172a0723270725071507230 5 7 (-199598293162056) box30328_30_gram132 box30328_30_gram133
private theorem box30328_30_gram131_checked : box30328_30_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram131_run box30328_30_gram131_left_eq box30328_30_gram131_right_eq box30328_30_gram132_checked box30328_30_gram133_checked

def box30328_30_gram115 : Tree 12 := .split 2 0xb0522150 0 7 (108467895340888) box30328_30_gram116 box30328_30_gram131
theorem box30328_30_gram115_checked : box30328_30_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram115_run box30328_30_gram115_left_eq box30328_30_gram115_right_eq box30328_30_gram116_checked box30328_30_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
