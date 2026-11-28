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
private def box30328_29_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram91_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram101_run0 : Option (Grid 12) := box30328_29_gram101_run0Rows.map Grid.ofRows
private theorem box30328_29_gram101_run0_eq : (box30328_29_gram91_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150)) = box30328_29_gram101_run0 := by decide +kernel

private theorem box30328_29_gram101_run : box30328_29_gram91_right.bind (run row30328Orientation.signs 4 0xb0a5b052a0512150) = box30328_29_gram101_run0 :=
  box30328_29_gram101_run0_eq

private def box30328_29_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram101_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram101_left : Option (Grid 12) := box30328_29_gram101_leftRows.map Grid.ofRows
private theorem box30328_29_gram101_left_eq : splitChild? row30328Orientation.signs box30328_29_gram101_run0 0 0 0 7 (108078129635756) false = box30328_29_gram101_left := by decide +kernel

private def box30328_29_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram101_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram101_right : Option (Grid 12) := box30328_29_gram101_rightRows.map Grid.ofRows
private theorem box30328_29_gram101_right_eq : splitChild? row30328Orientation.signs box30328_29_gram101_run0 0 0 0 7 (108078129635756) true = box30328_29_gram101_right := by decide +kernel

private def box30328_29_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram101_left.bind (run row30328Orientation.signs 32 0xb073b370b073b3a0a372a072327072b5b250b073b3a0a372a072327072b5b250b073b052b3a0b210b073a372b052b3a072a0b210b073a051b3a0a120a372a07232707250))).map Grid.toRows)
private def box30328_29_gram102_run0 : Option (Grid 12) := box30328_29_gram102_run0Rows.map Grid.ofRows
private theorem box30328_29_gram102_run0_eq : (box30328_29_gram101_left.bind (run row30328Orientation.signs 32 0xb073b370b073b3a0a372a072327072b5b250b073b3a0a372a072327072b5b250b073b052b3a0b210b073a372b052b3a072a0b210b073a051b3a0a120a372a07232707250)) = box30328_29_gram102_run0 := by decide +kernel

private def box30328_29_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram102_run0.bind (run row30328Orientation.signs 2 0xb073b370))).map Grid.toRows)
private def box30328_29_gram102_run32 : Option (Grid 12) := box30328_29_gram102_run32Rows.map Grid.ofRows
private theorem box30328_29_gram102_run32_eq : (box30328_29_gram102_run0.bind (run row30328Orientation.signs 2 0xb073b370)) = box30328_29_gram102_run32 := by decide +kernel

private theorem box30328_29_gram102_run : box30328_29_gram101_left.bind (run row30328Orientation.signs 34 0xb073b370b073b3a0a372a072327072b5b250b073b3a0a372a072327072b5b250b073b052b3a0b210b073a372b052b3a072a0b210b073a051b3a0a120a372a07232707250) = box30328_29_gram102_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xb073b370b073b3a0a372a072327072b5b250b073b3a0a372a072327072b5b250b073b052b3a0b210b073a372b052b3a072a0b210b073a051b3a0a120a372a07232707250 box30328_29_gram102_run0_eq (box30328_29_gram102_run32_eq)

private def box30328_29_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram102_run32 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram102_left : Option (Grid 12) := box30328_29_gram102_leftRows.map Grid.ofRows
private theorem box30328_29_gram102_left_eq : splitChild? row30328Orientation.signs box30328_29_gram102_run32 0 0 5 7 (-199344004237883) false = box30328_29_gram102_left := by decide +kernel

private def box30328_29_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram102_run32 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram102_right : Option (Grid 12) := box30328_29_gram102_rightRows.map Grid.ofRows
private theorem box30328_29_gram102_right_eq : splitChild? row30328Orientation.signs box30328_29_gram102_run32 0 0 5 7 (-199344004237883) true = box30328_29_gram102_right := by decide +kernel

private def box30328_29_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram102_left.bind (run row30328Orientation.signs 7 0x71a580738753607253b7a8b5ba75))).map Grid.toRows)
private def box30328_29_gram103_run0 : Option (Grid 12) := box30328_29_gram103_run0Rows.map Grid.ofRows
private theorem box30328_29_gram103_run0_eq : (box30328_29_gram102_left.bind (run row30328Orientation.signs 7 0x71a580738753607253b7a8b5ba75)) = box30328_29_gram103_run0 := by decide +kernel

private theorem box30328_29_gram103_run : box30328_29_gram102_left.bind (run row30328Orientation.signs 7 0x71a580738753607253b7a8b5ba75) = box30328_29_gram103_run0 :=
  box30328_29_gram103_run0_eq

private def box30328_29_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram103_run0 0 0 0 5 (113703201419464) false).map Grid.toRows)
private def box30328_29_gram103_left : Option (Grid 12) := box30328_29_gram103_leftRows.map Grid.ofRows
private theorem box30328_29_gram103_left_eq : splitChild? row30328Orientation.signs box30328_29_gram103_run0 0 0 0 5 (113703201419464) false = box30328_29_gram103_left := by decide +kernel

private def box30328_29_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram103_run0 0 0 0 5 (113703201419464) true).map Grid.toRows)
private def box30328_29_gram103_right : Option (Grid 12) := box30328_29_gram103_rightRows.map Grid.ofRows
private theorem box30328_29_gram103_right_eq : splitChild? row30328Orientation.signs box30328_29_gram103_run0 0 0 0 5 (113703201419464) true = box30328_29_gram103_right := by decide +kernel

private def box30328_29_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram103_left.bind (run row30328Orientation.signs 32 0x60738253321063b882b631768653637065203120607363b886536370652063b860738653637063b860738653637063b86073865363b88653637063b865b0865043b853b76572637261726072b370b25072b571a5b0524251a05165b0b250a1502150))).map Grid.toRows)
private def box30328_29_gram104_run0 : Option (Grid 12) := box30328_29_gram104_run0Rows.map Grid.ofRows
private theorem box30328_29_gram104_run0_eq : (box30328_29_gram103_left.bind (run row30328Orientation.signs 32 0x60738253321063b882b631768653637065203120607363b886536370652063b860738653637063b860738653637063b86073865363b88653637063b865b0865043b853b76572637261726072b370b25072b571a5b0524251a05165b0b250a1502150)) = box30328_29_gram104_run0 := by decide +kernel

private def box30328_29_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram104_run0.bind (run row30328Orientation.signs 17 0x60738253321063b882b631768653637065203120607363b886536370652063b86073))).map Grid.toRows)
private def box30328_29_gram104_run32 : Option (Grid 12) := box30328_29_gram104_run32Rows.map Grid.ofRows
private theorem box30328_29_gram104_run32_eq : (box30328_29_gram104_run0.bind (run row30328Orientation.signs 17 0x60738253321063b882b631768653637065203120607363b886536370652063b86073)) = box30328_29_gram104_run32 := by decide +kernel

private theorem box30328_29_gram104_run : box30328_29_gram103_left.bind (run row30328Orientation.signs 49 0x60738253321063b882b631768653637065203120607363b886536370652063b860738653637063b860738653637063b86073865363b88653637063b865b0865043b853b76572637261726072b370b25072b571a5b0524251a05165b0b250a1502150) = box30328_29_gram104_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x60738253321063b882b631768653637065203120607363b886536370652063b860738653637063b860738653637063b86073865363b88653637063b865b0865043b853b76572637261726072b370b25072b571a5b0524251a05165b0b250a1502150 box30328_29_gram104_run0_eq (box30328_29_gram104_run32_eq)

private def box30328_29_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram104_run32 0 0 0 7 (102453057852047) false).map Grid.toRows)
private def box30328_29_gram104_left : Option (Grid 12) := box30328_29_gram104_leftRows.map Grid.ofRows
private theorem box30328_29_gram104_left_eq : splitChild? row30328Orientation.signs box30328_29_gram104_run32 0 0 0 7 (102453057852047) false = box30328_29_gram104_left := by decide +kernel

private def box30328_29_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram104_run32 0 0 0 7 (102453057852047) true).map Grid.toRows)
private def box30328_29_gram104_right : Option (Grid 12) := box30328_29_gram104_rightRows.map Grid.ofRows
private theorem box30328_29_gram104_right_eq : splitChild? row30328Orientation.signs box30328_29_gram104_run32 0 0 0 7 (102453057852047) true = box30328_29_gram104_right := by decide +kernel

private def box30328_29_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram104_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a43264324271436164a963b842a3a25343a2a4827482538243828672a3726172a8328732a6327632a4324271423163b843b8827672b57483a8538653a2538253a372637287326532b25053203120b410321063b882b6b07386534031b3706370317065207120))).map Grid.toRows)
private def box30328_29_gram105_run0 : Option (Grid 12) := box30328_29_gram105_run0Rows.map Grid.ofRows
private theorem box30328_29_gram105_run0_eq : (box30328_29_gram104_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a43264324271436164a963b842a3a25343a2a4827482538243828672a3726172a8328732a6327632a4324271423163b843b8827672b57483a8538653a2538253a372637287326532b25053203120b410321063b882b6b07386534031b3706370317065207120)) = box30328_29_gram105_run0 := by decide +kernel

private def box30328_29_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram105_run0.bind (run row30328Orientation.signs 22 0xa64343a2a672a43264324271436164a963b842a3a25343a2a4827482538243828672a3726172a8328732a632))).map Grid.toRows)
private def box30328_29_gram105_run32 : Option (Grid 12) := box30328_29_gram105_run32Rows.map Grid.ofRows
private theorem box30328_29_gram105_run32_eq : (box30328_29_gram105_run0.bind (run row30328Orientation.signs 22 0xa64343a2a672a43264324271436164a963b842a3a25343a2a4827482538243828672a3726172a8328732a632)) = box30328_29_gram105_run32 := by decide +kernel

private theorem box30328_29_gram105_run : box30328_29_gram104_left.bind (run row30328Orientation.signs 54 0xa64343a2a672a43264324271436164a963b842a3a25343a2a4827482538243828672a3726172a8328732a6327632a4324271423163b843b8827672b57483a8538653a2538253a372637287326532b25053203120b410321063b882b6b07386534031b3706370317065207120) = box30328_29_gram105_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0xa64343a2a672a43264324271436164a963b842a3a25343a2a4827482538243828672a3726172a8328732a6327632a4324271423163b843b8827672b57483a8538653a2538253a372637287326532b25053203120b410321063b882b6b07386534031b3706370317065207120 box30328_29_gram105_run0_eq (box30328_29_gram105_run32_eq)

def box30328_29_gram105 : Tree 12 := .close 54 0xa64343a2a672a43264324271436164a963b842a3a25343a2a4827482538243828672a3726172a8328732a6327632a4324271423163b843b8827672b57483a8538653a2538253a372637287326532b25053203120b410321063b882b6b07386534031b3706370317065207120
private theorem box30328_29_gram105_checked : box30328_29_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram105_run (by decide +kernel)

private def box30328_29_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram104_right.bind (run row30328Orientation.signs 32 0x643243616341612064a963b842a36073a46342638653a25343a253824382a3724271643142316370652061203120321064a963b8827674836073865343828732a43242714231a6b06370317065207120312063b882767483b073607386538253a672a37263723172a072607287325370327072507230))).map Grid.toRows)
private def box30328_29_gram106_run0 : Option (Grid 12) := box30328_29_gram106_run0Rows.map Grid.ofRows
private theorem box30328_29_gram106_run0_eq : (box30328_29_gram104_right.bind (run row30328Orientation.signs 32 0x643243616341612064a963b842a36073a46342638653a25343a253824382a3724271643142316370652061203120321064a963b8827674836073865343828732a43242714231a6b06370317065207120312063b882767483b073607386538253a672a37263723172a072607287325370327072507230)) = box30328_29_gram106_run0 := by decide +kernel

private def box30328_29_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram106_run0.bind (run row30328Orientation.signs 27 0x643243616341612064a963b842a36073a46342638653a25343a253824382a3724271643142316370652061203120321064a963b88276))).map Grid.toRows)
private def box30328_29_gram106_run32 : Option (Grid 12) := box30328_29_gram106_run32Rows.map Grid.ofRows
private theorem box30328_29_gram106_run32_eq : (box30328_29_gram106_run0.bind (run row30328Orientation.signs 27 0x643243616341612064a963b842a36073a46342638653a25343a253824382a3724271643142316370652061203120321064a963b88276)) = box30328_29_gram106_run32 := by decide +kernel

private theorem box30328_29_gram106_run : box30328_29_gram104_right.bind (run row30328Orientation.signs 59 0x643243616341612064a963b842a36073a46342638653a25343a253824382a3724271643142316370652061203120321064a963b8827674836073865343828732a43242714231a6b06370317065207120312063b882767483b073607386538253a672a37263723172a072607287325370327072507230) = box30328_29_gram106_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x643243616341612064a963b842a36073a46342638653a25343a253824382a3724271643142316370652061203120321064a963b8827674836073865343828732a43242714231a6b06370317065207120312063b882767483b073607386538253a672a37263723172a072607287325370327072507230 box30328_29_gram106_run0_eq (box30328_29_gram106_run32_eq)

def box30328_29_gram106 : Tree 12 := .close 59 0x643243616341612064a963b842a36073a46342638653a25343a253824382a3724271643142316370652061203120321064a963b8827674836073865343828732a43242714231a6b06370317065207120312063b882767483b073607386538253a672a37263723172a072607287325370327072507230
private theorem box30328_29_gram106_checked : box30328_29_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram106_run (by decide +kernel)

def box30328_29_gram104 : Tree 12 := .split 49 0x60738253321063b882b631768653637065203120607363b886536370652063b860738653637063b860738653637063b86073865363b88653637063b865b0865043b853b76572637261726072b370b25072b571a5b0524251a05165b0b250a1502150 0 7 (102453057852047) box30328_29_gram105 box30328_29_gram106
private theorem box30328_29_gram104_checked : box30328_29_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram103_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram104_run box30328_29_gram104_left_eq box30328_29_gram104_right_eq box30328_29_gram105_checked box30328_29_gram106_checked

private def box30328_29_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram103_right.bind (run row30328Orientation.signs 17 0x865082308073875365b053b76052b37031204210321031b76572b052725071502150))).map Grid.toRows)
private def box30328_29_gram107_run0 : Option (Grid 12) := box30328_29_gram107_run0Rows.map Grid.ofRows
private theorem box30328_29_gram107_run0_eq : (box30328_29_gram103_right.bind (run row30328Orientation.signs 17 0x865082308073875365b053b76052b37031204210321031b76572b052725071502150)) = box30328_29_gram107_run0 := by decide +kernel

private theorem box30328_29_gram107_run : box30328_29_gram103_right.bind (run row30328Orientation.signs 17 0x865082308073875365b053b76052b37031204210321031b76572b052725071502150) = box30328_29_gram107_run0 :=
  box30328_29_gram107_run0_eq

private def box30328_29_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram107_run0 0 0 0 7 (102453057852047) false).map Grid.toRows)
private def box30328_29_gram107_left : Option (Grid 12) := box30328_29_gram107_leftRows.map Grid.ofRows
private theorem box30328_29_gram107_left_eq : splitChild? row30328Orientation.signs box30328_29_gram107_run0 0 0 0 7 (102453057852047) false = box30328_29_gram107_left := by decide +kernel

private def box30328_29_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram107_run0 0 0 0 7 (102453057852047) true).map Grid.toRows)
private def box30328_29_gram107_right : Option (Grid 12) := box30328_29_gram107_rightRows.map Grid.ofRows
private theorem box30328_29_gram107_right_eq : splitChild? row30328Orientation.signs box30328_29_gram107_run0 0 0 0 7 (102453057852047) true = box30328_29_gram107_right := by decide +kernel

private def box30328_29_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram107_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a253824382a8328532a432643242714231748064a963b882767483a48243828672a3728052a8328732a6327632a43242714231403163b843b8827674838073a85387538653a2538253a372637287326532321063b853b782b687b386536372b370637053703270317072507150))).map Grid.toRows)
private def box30328_29_gram108_run0 : Option (Grid 12) := box30328_29_gram108_run0Rows.map Grid.ofRows
private theorem box30328_29_gram108_run0_eq : (box30328_29_gram107_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a253824382a8328532a432643242714231748064a963b882767483a48243828672a3728052a8328732a6327632a43242714231403163b843b8827674838073a85387538653a2538253a372637287326532321063b853b782b687b386536372b370637053703270317072507150)) = box30328_29_gram108_run0 := by decide +kernel

private def box30328_29_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram108_run0.bind (run row30328Orientation.signs 28 0xa28442a34263a853a25343a253824382a8328532a432643242714231748064a963b882767483a48243828672a3728052a8328732a6327632))).map Grid.toRows)
private def box30328_29_gram108_run32 : Option (Grid 12) := box30328_29_gram108_run32Rows.map Grid.ofRows
private theorem box30328_29_gram108_run32_eq : (box30328_29_gram108_run0.bind (run row30328Orientation.signs 28 0xa28442a34263a853a25343a253824382a8328532a432643242714231748064a963b882767483a48243828672a3728052a8328732a6327632)) = box30328_29_gram108_run32 := by decide +kernel

private theorem box30328_29_gram108_run : box30328_29_gram107_left.bind (run row30328Orientation.signs 60 0xa28442a34263a853a25343a253824382a8328532a432643242714231748064a963b882767483a48243828672a3728052a8328732a6327632a43242714231403163b843b8827674838073a85387538653a2538253a372637287326532321063b853b782b687b386536372b370637053703270317072507150) = box30328_29_gram108_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa28442a34263a853a25343a253824382a8328532a432643242714231748064a963b882767483a48243828672a3728052a8328732a6327632a43242714231403163b843b8827674838073a85387538653a2538253a372637287326532321063b853b782b687b386536372b370637053703270317072507150 box30328_29_gram108_run0_eq (box30328_29_gram108_run32_eq)

def box30328_29_gram108 : Tree 12 := .close 60 0xa28442a34263a853a25343a253824382a8328532a432643242714231748064a963b882767483a48243828672a3728052a8328732a6327632a43242714231403163b843b8827674838073a85387538653a2538253a372637287326532321063b853b782b687b386536372b370637053703270317072507150
private theorem box30328_29_gram108_checked : box30328_29_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram107_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram108_run (by decide +kernel)

private def box30328_29_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram107_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram109_run0 : Option (Grid 12) := box30328_29_gram109_run0Rows.map Grid.ofRows
private theorem box30328_29_gram109_run0_eq : (box30328_29_gram107_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram109_run0 := by decide +kernel

private theorem box30328_29_gram109_run : box30328_29_gram107_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram109_run0 :=
  box30328_29_gram109_run0_eq

def box30328_29_gram109 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram109_checked : box30328_29_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram107_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram109_run (by decide +kernel)

def box30328_29_gram107 : Tree 12 := .split 17 0x865082308073875365b053b76052b37031204210321031b76572b052725071502150 0 7 (102453057852047) box30328_29_gram108 box30328_29_gram109
private theorem box30328_29_gram107_checked : box30328_29_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram107_run box30328_29_gram107_left_eq box30328_29_gram107_right_eq box30328_29_gram108_checked box30328_29_gram109_checked

def box30328_29_gram103 : Tree 12 := .split 7 0x71a580738753607253b7a8b5ba75 0 5 (113703201419464) box30328_29_gram104 box30328_29_gram107
private theorem box30328_29_gram103_checked : box30328_29_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram103_run box30328_29_gram103_left_eq box30328_29_gram103_right_eq box30328_29_gram104_checked box30328_29_gram107_checked

private def box30328_29_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram102_right.bind (run row30328Orientation.signs 6 0x8073875353b7a8b571a56072))).map Grid.toRows)
private def box30328_29_gram110_run0 : Option (Grid 12) := box30328_29_gram110_run0Rows.map Grid.ofRows
private theorem box30328_29_gram110_run0_eq : (box30328_29_gram102_right.bind (run row30328Orientation.signs 6 0x8073875353b7a8b571a56072)) = box30328_29_gram110_run0 := by decide +kernel

private theorem box30328_29_gram110_run : box30328_29_gram102_right.bind (run row30328Orientation.signs 6 0x8073875353b7a8b571a56072) = box30328_29_gram110_run0 :=
  box30328_29_gram110_run0_eq

private def box30328_29_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram110_run0 0 0 0 5 (113703201419464) false).map Grid.toRows)
private def box30328_29_gram110_left : Option (Grid 12) := box30328_29_gram110_leftRows.map Grid.ofRows
private theorem box30328_29_gram110_left_eq : splitChild? row30328Orientation.signs box30328_29_gram110_run0 0 0 0 5 (113703201419464) false = box30328_29_gram110_left := by decide +kernel

private def box30328_29_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram110_run0 0 0 0 5 (113703201419464) true).map Grid.toRows)
private def box30328_29_gram110_right : Option (Grid 12) := box30328_29_gram110_rightRows.map Grid.ofRows
private theorem box30328_29_gram110_right_eq : splitChild? row30328Orientation.signs box30328_29_gram110_run0 0 0 0 5 (113703201419464) true = box30328_29_gram110_right := by decide +kernel

private def box30328_29_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram110_left.bind (run row30328Orientation.signs 32 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732653253203120b410321063b882b6865365726372403165b031705320321063b843b831b772b56072b3708650b2507120312072b58053b052425165b0b2502150))).map Grid.toRows)
private def box30328_29_gram111_run0 : Option (Grid 12) := box30328_29_gram111_run0Rows.map Grid.ofRows
private theorem box30328_29_gram111_run0_eq : (box30328_29_gram110_left.bind (run row30328Orientation.signs 32 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732653253203120b410321063b882b6865365726372403165b031705320321063b843b831b772b56072b3708650b2507120312072b58053b052425165b0b2502150)) = box30328_29_gram111_run0 := by decide +kernel

private def box30328_29_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram111_run0.bind (run row30328Orientation.signs 32 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732))).map Grid.toRows)
private def box30328_29_gram111_run32 : Option (Grid 12) := box30328_29_gram111_run32Rows.map Grid.ofRows
private theorem box30328_29_gram111_run32_eq : (box30328_29_gram111_run0.bind (run row30328Orientation.signs 32 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732)) = box30328_29_gram111_run32 := by decide +kernel

private def box30328_29_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram111_run32.bind (run row30328Orientation.signs 17 0x64324271746143616341423161506120321064a96587728676856385876565836073))).map Grid.toRows)
private def box30328_29_gram111_run64 : Option (Grid 12) := box30328_29_gram111_run64Rows.map Grid.ofRows
private theorem box30328_29_gram111_run64_eq : (box30328_29_gram111_run32.bind (run row30328Orientation.signs 17 0x64324271746143616341423161506120321064a96587728676856385876565836073)) = box30328_29_gram111_run64 := by decide +kernel

private theorem box30328_29_gram111_run : box30328_29_gram110_left.bind (run row30328Orientation.signs 81 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732653253203120b410321063b882b6865365726372403165b031705320321063b843b831b772b56072b3708650b2507120312072b58053b052425165b0b2502150) = box30328_29_gram111_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732653253203120b410321063b882b6865365726372403165b031705320321063b843b831b772b56072b3708650b2507120312072b58053b052425165b0b2502150 box30328_29_gram111_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732 box30328_29_gram111_run32_eq (box30328_29_gram111_run64_eq))

def box30328_29_gram111 : Tree 12 := .close 81 0x64324271746143616341423161506120321064a965877286768563858765658360738653825343a2a482748253824382a37263726052a8328732a632763285326532a43242714231713063b843b8827665837483a8538653a2538253a37263728732653253203120b410321063b882b6865365726372403165b031705320321063b843b831b772b56072b3708650b2507120312072b58053b052425165b0b2502150
private theorem box30328_29_gram111_checked : box30328_29_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram110_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram111_run (by decide +kernel)

private def box30328_29_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram110_right.bind (run row30328Orientation.signs 9 0x43b831b772b58230712031204251b2502150))).map Grid.toRows)
private def box30328_29_gram112_run0 : Option (Grid 12) := box30328_29_gram112_run0Rows.map Grid.ofRows
private theorem box30328_29_gram112_run0_eq : (box30328_29_gram110_right.bind (run row30328Orientation.signs 9 0x43b831b772b58230712031204251b2502150)) = box30328_29_gram112_run0 := by decide +kernel

private theorem box30328_29_gram112_run : box30328_29_gram110_right.bind (run row30328Orientation.signs 9 0x43b831b772b58230712031204251b2502150) = box30328_29_gram112_run0 :=
  box30328_29_gram112_run0_eq

private def box30328_29_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram112_run0 0 0 0 7 (102453057852047) false).map Grid.toRows)
private def box30328_29_gram112_left : Option (Grid 12) := box30328_29_gram112_leftRows.map Grid.ofRows
private theorem box30328_29_gram112_left_eq : splitChild? row30328Orientation.signs box30328_29_gram112_run0 0 0 0 7 (102453057852047) false = box30328_29_gram112_left := by decide +kernel

private def box30328_29_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram112_run0 0 0 0 7 (102453057852047) true).map Grid.toRows)
private def box30328_29_gram112_right : Option (Grid 12) := box30328_29_gram112_rightRows.map Grid.ofRows
private theorem box30328_29_gram112_right_eq : splitChild? row30328Orientation.signs box30328_29_gram112_run0 0 0 0 7 (102453057852047) true = box30328_29_gram112_right := by decide +kernel

private def box30328_29_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram112_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a253824382a3724271423164a963b882767483865343a243828732a6326532a4324271741063b843b882b68653a2538253a372637265b086a0713053203210b073a853a672a372a072607242314031b37031707210))).map Grid.toRows)
private def box30328_29_gram113_run0 : Option (Grid 12) := box30328_29_gram113_run0Rows.map Grid.ofRows
private theorem box30328_29_gram113_run0_eq : (box30328_29_gram112_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a253824382a3724271423164a963b882767483865343a243828732a6326532a4324271741063b843b882b68653a2538253a372637265b086a0713053203210b073a853a672a372a072607242314031b37031707210)) = box30328_29_gram113_run0 := by decide +kernel

private def box30328_29_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram113_run0.bind (run row30328Orientation.signs 14 0x42a34263a25343a253824382a3724271423164a963b8827674838653))).map Grid.toRows)
private def box30328_29_gram113_run32 : Option (Grid 12) := box30328_29_gram113_run32Rows.map Grid.ofRows
private theorem box30328_29_gram113_run32_eq : (box30328_29_gram113_run0.bind (run row30328Orientation.signs 14 0x42a34263a25343a253824382a3724271423164a963b8827674838653)) = box30328_29_gram113_run32 := by decide +kernel

private theorem box30328_29_gram113_run : box30328_29_gram112_left.bind (run row30328Orientation.signs 46 0x42a34263a25343a253824382a3724271423164a963b882767483865343a243828732a6326532a4324271741063b843b882b68653a2538253a372637265b086a0713053203210b073a853a672a372a072607242314031b37031707210) = box30328_29_gram113_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x42a34263a25343a253824382a3724271423164a963b882767483865343a243828732a6326532a4324271741063b843b882b68653a2538253a372637265b086a0713053203210b073a853a672a372a072607242314031b37031707210 box30328_29_gram113_run0_eq (box30328_29_gram113_run32_eq)

def box30328_29_gram113 : Tree 12 := .close 46 0x42a34263a25343a253824382a3724271423164a963b882767483865343a243828732a6326532a4324271741063b843b882b68653a2538253a372637265b086a0713053203210b073a853a672a372a072607242314031b37031707210
private theorem box30328_29_gram113_checked : box30328_29_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram113_run (by decide +kernel)

private def box30328_29_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram112_right.bind (run row30328Orientation.signs 28 0x852080b682768073607372638672876260528732763263b882b672b5658386538253637265b08650b25053203210b0736572607231707230))).map Grid.toRows)
private def box30328_29_gram114_run0 : Option (Grid 12) := box30328_29_gram114_run0Rows.map Grid.ofRows
private theorem box30328_29_gram114_run0_eq : (box30328_29_gram112_right.bind (run row30328Orientation.signs 28 0x852080b682768073607372638672876260528732763263b882b672b5658386538253637265b08650b25053203210b0736572607231707230)) = box30328_29_gram114_run0 := by decide +kernel

private theorem box30328_29_gram114_run : box30328_29_gram112_right.bind (run row30328Orientation.signs 28 0x852080b682768073607372638672876260528732763263b882b672b5658386538253637265b08650b25053203210b0736572607231707230) = box30328_29_gram114_run0 :=
  box30328_29_gram114_run0_eq

def box30328_29_gram114 : Tree 12 := .close 28 0x852080b682768073607372638672876260528732763263b882b672b5658386538253637265b08650b25053203210b0736572607231707230
private theorem box30328_29_gram114_checked : box30328_29_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram112_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram114_run (by decide +kernel)

def box30328_29_gram112 : Tree 12 := .split 9 0x43b831b772b58230712031204251b2502150 0 7 (102453057852047) box30328_29_gram113 box30328_29_gram114
private theorem box30328_29_gram112_checked : box30328_29_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram110_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram112_run box30328_29_gram112_left_eq box30328_29_gram112_right_eq box30328_29_gram113_checked box30328_29_gram114_checked

def box30328_29_gram110 : Tree 12 := .split 6 0x8073875353b7a8b571a56072 0 5 (113703201419464) box30328_29_gram111 box30328_29_gram112
private theorem box30328_29_gram110_checked : box30328_29_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram110_run box30328_29_gram110_left_eq box30328_29_gram110_right_eq box30328_29_gram111_checked box30328_29_gram112_checked

def box30328_29_gram102 : Tree 12 := .split 34 0xb073b370b073b3a0a372a072327072b5b250b073b3a0a372a072327072b5b250b073b052b3a0b210b073a372b052b3a072a0b210b073a051b3a0a120a372a07232707250 5 7 (-199344004237883) box30328_29_gram103 box30328_29_gram110
private theorem box30328_29_gram102_checked : box30328_29_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram102_run box30328_29_gram102_left_eq box30328_29_gram102_right_eq box30328_29_gram103_checked box30328_29_gram110_checked

private def box30328_29_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram101_right.bind (run row30328Orientation.signs 14 0x65b0b37072b5b052b210b073b3a0a120a372a0726072327072507230))).map Grid.toRows)
private def box30328_29_gram115_run0 : Option (Grid 12) := box30328_29_gram115_run0Rows.map Grid.ofRows
private theorem box30328_29_gram115_run0_eq : (box30328_29_gram101_right.bind (run row30328Orientation.signs 14 0x65b0b37072b5b052b210b073b3a0a120a372a0726072327072507230)) = box30328_29_gram115_run0 := by decide +kernel

private theorem box30328_29_gram115_run : box30328_29_gram101_right.bind (run row30328Orientation.signs 14 0x65b0b37072b5b052b210b073b3a0a120a372a0726072327072507230) = box30328_29_gram115_run0 :=
  box30328_29_gram115_run0_eq

private def box30328_29_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram115_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram115_left : Option (Grid 12) := box30328_29_gram115_leftRows.map Grid.ofRows
private theorem box30328_29_gram115_left_eq : splitChild? row30328Orientation.signs box30328_29_gram115_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram115_left := by decide +kernel

private def box30328_29_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram115_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram115_right : Option (Grid 12) := box30328_29_gram115_rightRows.map Grid.ofRows
private theorem box30328_29_gram115_right_eq : splitChild? row30328Orientation.signs box30328_29_gram115_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram115_right := by decide +kernel

private def box30328_29_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram115_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram116_run0 : Option (Grid 12) := box30328_29_gram116_run0Rows.map Grid.ofRows
private theorem box30328_29_gram116_run0_eq : (box30328_29_gram115_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram116_run0 := by decide +kernel

private theorem box30328_29_gram116_run : box30328_29_gram115_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram116_run0 :=
  box30328_29_gram116_run0_eq

def box30328_29_gram116 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram116_checked : box30328_29_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram116_run (by decide +kernel)

private def box30328_29_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram115_right.bind (run row30328Orientation.signs 32 0x8520827672b57685b2658073865380528732652032108276317672b58765b26560738653873265206120321063b8827631a560738653a372873263706520321063b8827631a560738653a3728732321063b882b631a58653825365b063708650823080738753a37261726052321053b731b771a56572))).map Grid.toRows)
private def box30328_29_gram117_run0 : Option (Grid 12) := box30328_29_gram117_run0Rows.map Grid.ofRows
private theorem box30328_29_gram117_run0_eq : (box30328_29_gram115_right.bind (run row30328Orientation.signs 32 0x8520827672b57685b2658073865380528732652032108276317672b58765b26560738653873265206120321063b8827631a560738653a372873263706520321063b8827631a560738653a3728732321063b882b631a58653825365b063708650823080738753a37261726052321053b731b771a56572)) = box30328_29_gram117_run0 := by decide +kernel

private def box30328_29_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram117_run0.bind (run row30328Orientation.signs 27 0x8520827672b57685b2658073865380528732652032108276317672b58765b26560738653873265206120321063b8827631a560738653))).map Grid.toRows)
private def box30328_29_gram117_run32 : Option (Grid 12) := box30328_29_gram117_run32Rows.map Grid.ofRows
private theorem box30328_29_gram117_run32_eq : (box30328_29_gram117_run0.bind (run row30328Orientation.signs 27 0x8520827672b57685b2658073865380528732652032108276317672b58765b26560738653873265206120321063b8827631a560738653)) = box30328_29_gram117_run32 := by decide +kernel

private theorem box30328_29_gram117_run : box30328_29_gram115_right.bind (run row30328Orientation.signs 59 0x8520827672b57685b2658073865380528732652032108276317672b58765b26560738653873265206120321063b8827631a560738653a372873263706520321063b8827631a560738653a3728732321063b882b631a58653825365b063708650823080738753a37261726052321053b731b771a56572) = box30328_29_gram117_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x8520827672b57685b2658073865380528732652032108276317672b58765b26560738653873265206120321063b8827631a560738653a372873263706520321063b8827631a560738653a3728732321063b882b631a58653825365b063708650823080738753a37261726052321053b731b771a56572 box30328_29_gram117_run0_eq (box30328_29_gram117_run32_eq)

def box30328_29_gram117 : Tree 12 := .close 59 0x8520827672b57685b2658073865380528732652032108276317672b58765b26560738653873265206120321063b8827631a560738653a372873263706520321063b8827631a560738653a3728732321063b882b631a58653825365b063708650823080738753a37261726052321053b731b771a56572
private theorem box30328_29_gram117_checked : box30328_29_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram117_run (by decide +kernel)

def box30328_29_gram115 : Tree 12 := .split 14 0x65b0b37072b5b052b210b073b3a0a120a372a0726072327072507230 5 7 (-199344004237883) box30328_29_gram116 box30328_29_gram117
private theorem box30328_29_gram115_checked : box30328_29_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram115_run box30328_29_gram115_left_eq box30328_29_gram115_right_eq box30328_29_gram116_checked box30328_29_gram117_checked

def box30328_29_gram101 : Tree 12 := .split 4 0xb0a5b052a0512150 0 7 (108078129635756) box30328_29_gram102 box30328_29_gram115
theorem box30328_29_gram101_checked : box30328_29_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram101_run box30328_29_gram101_left_eq box30328_29_gram101_right_eq box30328_29_gram102_checked box30328_29_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
