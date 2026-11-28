module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram79_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_28_gram87_run0 : Option (Grid 12) := box30328_28_gram87_run0Rows.map Grid.ofRows
private theorem box30328_28_gram87_run0_eq : (box30328_28_gram79_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_28_gram87_run0 := by decide +kernel

private theorem box30328_28_gram87_run : box30328_28_gram79_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_28_gram87_run0 :=
  box30328_28_gram87_run0_eq

private def box30328_28_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram87_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram87_left : Option (Grid 12) := box30328_28_gram87_leftRows.map Grid.ofRows
private theorem box30328_28_gram87_left_eq : splitChild? row30328Orientation.signs box30328_28_gram87_run0 0 0 0 7 (107688636678228) false = box30328_28_gram87_left := by decide +kernel

private def box30328_28_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram87_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram87_right : Option (Grid 12) := box30328_28_gram87_rightRows.map Grid.ofRows
private theorem box30328_28_gram87_right_eq : splitChild? row30328Orientation.signs box30328_28_gram87_run0 0 0 0 7 (107688636678228) true = box30328_28_gram87_right := by decide +kernel

private def box30328_28_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram87_left.bind (run row30328Orientation.signs 32 0xb073b370b073b3a0a372a0726072327072b5b073b3a0b250b073a372b052b3a0a3703270b210b073a072b052b3a072a0b210b073a051b3a0a120a372a072327072507120))).map Grid.toRows)
private def box30328_28_gram88_run0 : Option (Grid 12) := box30328_28_gram88_run0Rows.map Grid.ofRows
private theorem box30328_28_gram88_run0_eq : (box30328_28_gram87_left.bind (run row30328Orientation.signs 32 0xb073b370b073b3a0a372a0726072327072b5b073b3a0b250b073a372b052b3a0a3703270b210b073a072b052b3a072a0b210b073a051b3a0a120a372a072327072507120)) = box30328_28_gram88_run0 := by decide +kernel

private def box30328_28_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram88_run0.bind (run row30328Orientation.signs 2 0xb073b370))).map Grid.toRows)
private def box30328_28_gram88_run32 : Option (Grid 12) := box30328_28_gram88_run32Rows.map Grid.ofRows
private theorem box30328_28_gram88_run32_eq : (box30328_28_gram88_run0.bind (run row30328Orientation.signs 2 0xb073b370)) = box30328_28_gram88_run32 := by decide +kernel

private theorem box30328_28_gram88_run : box30328_28_gram87_left.bind (run row30328Orientation.signs 34 0xb073b370b073b3a0a372a0726072327072b5b073b3a0b250b073a372b052b3a0a3703270b210b073a072b052b3a072a0b210b073a051b3a0a120a372a072327072507120) = box30328_28_gram88_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xb073b370b073b3a0a372a0726072327072b5b073b3a0b250b073a372b052b3a0a3703270b210b073a072b052b3a072a0b210b073a051b3a0a120a372a072327072507120 box30328_28_gram88_run0_eq (box30328_28_gram88_run32_eq)

private def box30328_28_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram88_run32 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram88_left : Option (Grid 12) := box30328_28_gram88_leftRows.map Grid.ofRows
private theorem box30328_28_gram88_left_eq : splitChild? row30328Orientation.signs box30328_28_gram88_run32 0 0 5 7 (-199090701332286) false = box30328_28_gram88_left := by decide +kernel

private def box30328_28_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram88_run32 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram88_right : Option (Grid 12) := box30328_28_gram88_rightRows.map Grid.ofRows
private theorem box30328_28_gram88_right_eq : splitChild? row30328Orientation.signs box30328_28_gram88_run32 0 0 5 7 (-199090701332286) true = box30328_28_gram88_right := by decide +kernel

private def box30328_28_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram88_left.bind (run row30328Orientation.signs 8 0x71a580738753657274b153b7a8b5ba75))).map Grid.toRows)
private def box30328_28_gram89_run0 : Option (Grid 12) := box30328_28_gram89_run0Rows.map Grid.ofRows
private theorem box30328_28_gram89_run0_eq : (box30328_28_gram88_left.bind (run row30328Orientation.signs 8 0x71a580738753657274b153b7a8b5ba75)) = box30328_28_gram89_run0 := by decide +kernel

private theorem box30328_28_gram89_run : box30328_28_gram88_left.bind (run row30328Orientation.signs 8 0x71a580738753657274b153b7a8b5ba75) = box30328_28_gram89_run0 :=
  box30328_28_gram89_run0_eq

private def box30328_28_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram89_run0 0 0 0 5 (113325084851051) false).map Grid.toRows)
private def box30328_28_gram89_left : Option (Grid 12) := box30328_28_gram89_leftRows.map Grid.ofRows
private theorem box30328_28_gram89_left_eq : splitChild? row30328Orientation.signs box30328_28_gram89_run0 0 0 0 5 (113325084851051) false = box30328_28_gram89_left := by decide +kernel

private def box30328_28_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram89_run0 0 0 0 5 (113325084851051) true).map Grid.toRows)
private def box30328_28_gram89_right : Option (Grid 12) := box30328_28_gram89_rightRows.map Grid.ofRows
private theorem box30328_28_gram89_right_eq : splitChild? row30328Orientation.signs box30328_28_gram89_run0 0 0 0 5 (113325084851051) true = box30328_28_gram89_right := by decide +kernel

private def box30328_28_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram89_left.bind (run row30328Orientation.signs 32 0x63b882b6317660738653825363706520321063b882b63176607386536370652063b8607386536370652063b860738653637063b860738653637063b8865361726072605265b0637063b843b853b772b571a560726052b3708650b25072b5b0524251a05165b0b250a1502150))).map Grid.toRows)
private def box30328_28_gram90_run0 : Option (Grid 12) := box30328_28_gram90_run0Rows.map Grid.ofRows
private theorem box30328_28_gram90_run0_eq : (box30328_28_gram89_left.bind (run row30328Orientation.signs 32 0x63b882b6317660738653825363706520321063b882b63176607386536370652063b8607386536370652063b860738653637063b860738653637063b8865361726072605265b0637063b843b853b772b571a560726052b3708650b25072b5b0524251a05165b0b250a1502150)) = box30328_28_gram90_run0 := by decide +kernel

private def box30328_28_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram90_run0.bind (run row30328Orientation.signs 22 0x63b882b6317660738653825363706520321063b882b63176607386536370652063b8607386536370652063b8))).map Grid.toRows)
private def box30328_28_gram90_run32 : Option (Grid 12) := box30328_28_gram90_run32Rows.map Grid.ofRows
private theorem box30328_28_gram90_run32_eq : (box30328_28_gram90_run0.bind (run row30328Orientation.signs 22 0x63b882b6317660738653825363706520321063b882b63176607386536370652063b8607386536370652063b8)) = box30328_28_gram90_run32 := by decide +kernel

private theorem box30328_28_gram90_run : box30328_28_gram89_left.bind (run row30328Orientation.signs 54 0x63b882b6317660738653825363706520321063b882b63176607386536370652063b8607386536370652063b860738653637063b860738653637063b8865361726072605265b0637063b843b853b772b571a560726052b3708650b25072b5b0524251a05165b0b250a1502150) = box30328_28_gram90_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x63b882b6317660738653825363706520321063b882b63176607386536370652063b8607386536370652063b860738653637063b860738653637063b8865361726072605265b0637063b843b853b772b571a560726052b3708650b25072b5b0524251a05165b0b250a1502150 box30328_28_gram90_run0_eq (box30328_28_gram90_run32_eq)

private def box30328_28_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram90_run32 0 0 0 7 (102052188505405) false).map Grid.toRows)
private def box30328_28_gram90_left : Option (Grid 12) := box30328_28_gram90_leftRows.map Grid.ofRows
private theorem box30328_28_gram90_left_eq : splitChild? row30328Orientation.signs box30328_28_gram90_run32 0 0 0 7 (102052188505405) false = box30328_28_gram90_left := by decide +kernel

private def box30328_28_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram90_run32 0 0 0 7 (102052188505405) true).map Grid.toRows)
private def box30328_28_gram90_right : Option (Grid 12) := box30328_28_gram90_rightRows.map Grid.ofRows
private theorem box30328_28_gram90_right_eq : splitChild? row30328Orientation.signs box30328_28_gram90_run32 0 0 0 7 (102052188505405) true = box30328_28_gram90_right := by decide +kernel

private def box30328_28_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram90_left.bind (run row30328Orientation.signs 32 0x6432427174614361634164a963b842a38653a25343a2a482748253824382a37263726172a832a632763285326532a4324271423163b8658782767483a8538653a2538253a37263728732763265325310321063b882b68653637031706520712031203210))).map Grid.toRows)
private def box30328_28_gram91_run0 : Option (Grid 12) := box30328_28_gram91_run0Rows.map Grid.ofRows
private theorem box30328_28_gram91_run0_eq : (box30328_28_gram90_left.bind (run row30328Orientation.signs 32 0x6432427174614361634164a963b842a38653a25343a2a482748253824382a37263726172a832a632763285326532a4324271423163b8658782767483a8538653a2538253a37263728732763265325310321063b882b68653637031706520712031203210)) = box30328_28_gram91_run0 := by decide +kernel

private def box30328_28_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram91_run0.bind (run row30328Orientation.signs 18 0x6432427174614361634164a963b842a38653a25343a2a482748253824382a37263726172))).map Grid.toRows)
private def box30328_28_gram91_run32 : Option (Grid 12) := box30328_28_gram91_run32Rows.map Grid.ofRows
private theorem box30328_28_gram91_run32_eq : (box30328_28_gram91_run0.bind (run row30328Orientation.signs 18 0x6432427174614361634164a963b842a38653a25343a2a482748253824382a37263726172)) = box30328_28_gram91_run32 := by decide +kernel

private theorem box30328_28_gram91_run : box30328_28_gram90_left.bind (run row30328Orientation.signs 50 0x6432427174614361634164a963b842a38653a25343a2a482748253824382a37263726172a832a632763285326532a4324271423163b8658782767483a8538653a2538253a37263728732763265325310321063b882b68653637031706520712031203210) = box30328_28_gram91_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x6432427174614361634164a963b842a38653a25343a2a482748253824382a37263726172a832a632763285326532a4324271423163b8658782767483a8538653a2538253a37263728732763265325310321063b882b68653637031706520712031203210 box30328_28_gram91_run0_eq (box30328_28_gram91_run32_eq)

def box30328_28_gram91 : Tree 12 := .close 50 0x6432427174614361634164a963b842a38653a25343a2a482748253824382a37263726172a832a632763285326532a4324271423163b8658782767483a8538653a2538253a37263728732763265325310321063b882b68653637031706520712031203210
private theorem box30328_28_gram91_checked : box30328_28_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram91_run (by decide +kernel)

private def box30328_28_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram90_right.bind (run row30328Orientation.signs 32 0xa64343a2a372a432643242714361643142317480612064a963b8748360738653a253805343a2a4824382a3726372617260728052a83287327632a432427142314031a6b06520532071203120321063b882767483b07380736073a85386538253a6726572a3726372a0726072873253703270317072507150723065203120))).map Grid.toRows)
private def box30328_28_gram92_run0 : Option (Grid 12) := box30328_28_gram92_run0Rows.map Grid.ofRows
private theorem box30328_28_gram92_run0_eq : (box30328_28_gram90_right.bind (run row30328Orientation.signs 32 0xa64343a2a372a432643242714361643142317480612064a963b8748360738653a253805343a2a4824382a3726372617260728052a83287327632a432427142314031a6b06520532071203120321063b882767483b07380736073a85386538253a6726572a3726372a0726072873253703270317072507150723065203120)) = box30328_28_gram92_run0 := by decide +kernel

private def box30328_28_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram92_run0.bind (run row30328Orientation.signs 31 0xa64343a2a372a432643242714361643142317480612064a963b8748360738653a253805343a2a4824382a3726372617260728052a83287327632a4324271))).map Grid.toRows)
private def box30328_28_gram92_run32 : Option (Grid 12) := box30328_28_gram92_run32Rows.map Grid.ofRows
private theorem box30328_28_gram92_run32_eq : (box30328_28_gram92_run0.bind (run row30328Orientation.signs 31 0xa64343a2a372a432643242714361643142317480612064a963b8748360738653a253805343a2a4824382a3726372617260728052a83287327632a4324271)) = box30328_28_gram92_run32 := by decide +kernel

private theorem box30328_28_gram92_run : box30328_28_gram90_right.bind (run row30328Orientation.signs 63 0xa64343a2a372a432643242714361643142317480612064a963b8748360738653a253805343a2a4824382a3726372617260728052a83287327632a432427142314031a6b06520532071203120321063b882767483b07380736073a85386538253a6726572a3726372a0726072873253703270317072507150723065203120) = box30328_28_gram92_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0xa64343a2a372a432643242714361643142317480612064a963b8748360738653a253805343a2a4824382a3726372617260728052a83287327632a432427142314031a6b06520532071203120321063b882767483b07380736073a85386538253a6726572a3726372a0726072873253703270317072507150723065203120 box30328_28_gram92_run0_eq (box30328_28_gram92_run32_eq)

def box30328_28_gram92 : Tree 12 := .close 63 0xa64343a2a372a432643242714361643142317480612064a963b8748360738653a253805343a2a4824382a3726372617260728052a83287327632a432427142314031a6b06520532071203120321063b882767483b07380736073a85386538253a6726572a3726372a0726072873253703270317072507150723065203120
private theorem box30328_28_gram92_checked : box30328_28_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram92_run (by decide +kernel)

def box30328_28_gram90 : Tree 12 := .split 54 0x63b882b6317660738653825363706520321063b882b63176607386536370652063b8607386536370652063b860738653637063b860738653637063b8865361726072605265b0637063b843b853b772b571a560726052b3708650b25072b5b0524251a05165b0b250a1502150 0 7 (102052188505405) box30328_28_gram91 box30328_28_gram92
private theorem box30328_28_gram90_checked : box30328_28_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram90_run box30328_28_gram90_left_eq box30328_28_gram90_right_eq box30328_28_gram91_checked box30328_28_gram92_checked

private def box30328_28_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram89_right.bind (run row30328Orientation.signs 32 0x63b8607386536370652063b8607386536370652063b8317660738653652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865363b8865043b853b765b0b37063703120657261726072b052425172502150))).map Grid.toRows)
private def box30328_28_gram93_run0 : Option (Grid 12) := box30328_28_gram93_run0Rows.map Grid.ofRows
private theorem box30328_28_gram93_run0_eq : (box30328_28_gram89_right.bind (run row30328Orientation.signs 32 0x63b8607386536370652063b8607386536370652063b8317660738653652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865363b8865043b853b765b0b37063703120657261726072b052425172502150)) = box30328_28_gram93_run0 := by decide +kernel

private def box30328_28_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram93_run0.bind (run row30328Orientation.signs 21 0x63b8607386536370652063b8607386536370652063b8317660738653652063b8607386536370652063b8))).map Grid.toRows)
private def box30328_28_gram93_run32 : Option (Grid 12) := box30328_28_gram93_run32Rows.map Grid.ofRows
private theorem box30328_28_gram93_run32_eq : (box30328_28_gram93_run0.bind (run row30328Orientation.signs 21 0x63b8607386536370652063b8607386536370652063b8317660738653652063b8607386536370652063b8)) = box30328_28_gram93_run32 := by decide +kernel

private theorem box30328_28_gram93_run : box30328_28_gram89_right.bind (run row30328Orientation.signs 53 0x63b8607386536370652063b8607386536370652063b8317660738653652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865363b8865043b853b765b0b37063703120657261726072b052425172502150) = box30328_28_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x63b8607386536370652063b8607386536370652063b8317660738653652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865363b8865043b853b765b0b37063703120657261726072b052425172502150 box30328_28_gram93_run0_eq (box30328_28_gram93_run32_eq)

private def box30328_28_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram93_run32 0 0 0 7 (102052188505405) false).map Grid.toRows)
private def box30328_28_gram93_left : Option (Grid 12) := box30328_28_gram93_leftRows.map Grid.ofRows
private theorem box30328_28_gram93_left_eq : splitChild? row30328Orientation.signs box30328_28_gram93_run32 0 0 0 7 (102052188505405) false = box30328_28_gram93_left := by decide +kernel

private def box30328_28_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram93_run32 0 0 0 7 (102052188505405) true).map Grid.toRows)
private def box30328_28_gram93_right : Option (Grid 12) := box30328_28_gram93_rightRows.map Grid.ofRows
private theorem box30328_28_gram93_right_eq : splitChild? row30328Orientation.signs box30328_28_gram93_run32 0 0 0 7 (102052188505405) true = box30328_28_gram93_right := by decide +kernel

private def box30328_28_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram93_left.bind (run row30328Orientation.signs 32 0xa43242717461436164313150612064a963b860737263a253a482748253828672a37263726072a8328732a63276328532a4324271423163b843b882767483a8538653a2538253a37263726172873276326532b410321063b853b782b6b07386534031b37063703170725065207120))).map Grid.toRows)
private def box30328_28_gram94_run0 : Option (Grid 12) := box30328_28_gram94_run0Rows.map Grid.ofRows
private theorem box30328_28_gram94_run0_eq : (box30328_28_gram93_left.bind (run row30328Orientation.signs 32 0xa43242717461436164313150612064a963b860737263a253a482748253828672a37263726072a8328732a63276328532a4324271423163b843b882767483a8538653a2538253a37263726172873276326532b410321063b853b782b6b07386534031b37063703170725065207120)) = box30328_28_gram94_run0 := by decide +kernel

private def box30328_28_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram94_run0.bind (run row30328Orientation.signs 23 0xa43242717461436164313150612064a963b860737263a253a482748253828672a37263726072a8328732a6327632))).map Grid.toRows)
private def box30328_28_gram94_run32 : Option (Grid 12) := box30328_28_gram94_run32Rows.map Grid.ofRows
private theorem box30328_28_gram94_run32_eq : (box30328_28_gram94_run0.bind (run row30328Orientation.signs 23 0xa43242717461436164313150612064a963b860737263a253a482748253828672a37263726072a8328732a6327632)) = box30328_28_gram94_run32 := by decide +kernel

private theorem box30328_28_gram94_run : box30328_28_gram93_left.bind (run row30328Orientation.signs 55 0xa43242717461436164313150612064a963b860737263a253a482748253828672a37263726072a8328732a63276328532a4324271423163b843b882767483a8538653a2538253a37263726172873276326532b410321063b853b782b6b07386534031b37063703170725065207120) = box30328_28_gram94_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0xa43242717461436164313150612064a963b860737263a253a482748253828672a37263726072a8328732a63276328532a4324271423163b843b882767483a8538653a2538253a37263726172873276326532b410321063b853b782b6b07386534031b37063703170725065207120 box30328_28_gram94_run0_eq (box30328_28_gram94_run32_eq)

def box30328_28_gram94 : Tree 12 := .close 55 0xa43242717461436164313150612064a963b860737263a253a482748253828672a37263726072a8328732a63276328532a4324271423163b843b882767483a8538653a2538253a37263726172873276326532b410321063b853b782b6b07386534031b37063703170725065207120
private theorem box30328_28_gram94_checked : box30328_28_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram93_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram94_run (by decide +kernel)

private def box30328_28_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram93_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram95_run0 : Option (Grid 12) := box30328_28_gram95_run0Rows.map Grid.ofRows
private theorem box30328_28_gram95_run0_eq : (box30328_28_gram93_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram95_run0 := by decide +kernel

private theorem box30328_28_gram95_run : box30328_28_gram93_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram95_run0 :=
  box30328_28_gram95_run0_eq

def box30328_28_gram95 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram95_checked : box30328_28_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram95_run (by decide +kernel)

def box30328_28_gram93 : Tree 12 := .split 53 0x63b8607386536370652063b8607386536370652063b8317660738653652063b8607386536370652063b860738653652063b8607386536370652063b860738653637063b86073865363b8865363b8865043b853b765b0b37063703120657261726072b052425172502150 0 7 (102052188505405) box30328_28_gram94 box30328_28_gram95
private theorem box30328_28_gram93_checked : box30328_28_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram89_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram93_run box30328_28_gram93_left_eq box30328_28_gram93_right_eq box30328_28_gram94_checked box30328_28_gram95_checked

def box30328_28_gram89 : Tree 12 := .split 8 0x71a580738753657274b153b7a8b5ba75 0 5 (113325084851051) box30328_28_gram90 box30328_28_gram93
private theorem box30328_28_gram89_checked : box30328_28_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram89_run box30328_28_gram89_left_eq box30328_28_gram89_right_eq box30328_28_gram90_checked box30328_28_gram93_checked

private def box30328_28_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram88_right.bind (run row30328Orientation.signs 9 0x823080738753321053b731b7a8b571a56572))).map Grid.toRows)
private def box30328_28_gram96_run0 : Option (Grid 12) := box30328_28_gram96_run0Rows.map Grid.ofRows
private theorem box30328_28_gram96_run0_eq : (box30328_28_gram88_right.bind (run row30328Orientation.signs 9 0x823080738753321053b731b7a8b571a56572)) = box30328_28_gram96_run0 := by decide +kernel

private theorem box30328_28_gram96_run : box30328_28_gram88_right.bind (run row30328Orientation.signs 9 0x823080738753321053b731b7a8b571a56572) = box30328_28_gram96_run0 :=
  box30328_28_gram96_run0_eq

private def box30328_28_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram96_run0 0 0 0 5 (113325084851051) false).map Grid.toRows)
private def box30328_28_gram96_left : Option (Grid 12) := box30328_28_gram96_leftRows.map Grid.ofRows
private theorem box30328_28_gram96_left_eq : splitChild? row30328Orientation.signs box30328_28_gram96_run0 0 0 0 5 (113325084851051) false = box30328_28_gram96_left := by decide +kernel

private def box30328_28_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram96_run0 0 0 0 5 (113325084851051) true).map Grid.toRows)
private def box30328_28_gram96_right : Option (Grid 12) := box30328_28_gram96_rightRows.map Grid.ofRows
private theorem box30328_28_gram96_right_eq : splitChild? row30328Orientation.signs box30328_28_gram96_run0 0 0 0 5 (113325084851051) true = box30328_28_gram96_right := by decide +kernel

private def box30328_28_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram96_left.bind (run row30328Orientation.signs 32 0x6341612064a9607343a2a48243826052a832a632a4324271423163b8827665837483a8538653a253a37263728732653271305320321063b843b882b63170865071203120721082538053425165b02150))).map Grid.toRows)
private def box30328_28_gram97_run0 : Option (Grid 12) := box30328_28_gram97_run0Rows.map Grid.ofRows
private theorem box30328_28_gram97_run0_eq : (box30328_28_gram96_left.bind (run row30328Orientation.signs 32 0x6341612064a9607343a2a48243826052a832a632a4324271423163b8827665837483a8538653a253a37263728732653271305320321063b843b882b63170865071203120721082538053425165b02150)) = box30328_28_gram97_run0 := by decide +kernel

private def box30328_28_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram97_run0.bind (run row30328Orientation.signs 8 0x6341612064a9607343a2a48243826052))).map Grid.toRows)
private def box30328_28_gram97_run32 : Option (Grid 12) := box30328_28_gram97_run32Rows.map Grid.ofRows
private theorem box30328_28_gram97_run32_eq : (box30328_28_gram97_run0.bind (run row30328Orientation.signs 8 0x6341612064a9607343a2a48243826052)) = box30328_28_gram97_run32 := by decide +kernel

private theorem box30328_28_gram97_run : box30328_28_gram96_left.bind (run row30328Orientation.signs 40 0x6341612064a9607343a2a48243826052a832a632a4324271423163b8827665837483a8538653a253a37263728732653271305320321063b843b882b63170865071203120721082538053425165b02150) = box30328_28_gram97_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x6341612064a9607343a2a48243826052a832a632a4324271423163b8827665837483a8538653a253a37263728732653271305320321063b843b882b63170865071203120721082538053425165b02150 box30328_28_gram97_run0_eq (box30328_28_gram97_run32_eq)

def box30328_28_gram97 : Tree 12 := .close 40 0x6341612064a9607343a2a48243826052a832a632a4324271423163b8827665837483a8538653a253a37263728732653271305320321063b843b882b63170865071203120721082538053425165b02150
private theorem box30328_28_gram97_checked : box30328_28_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram96_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram97_run (by decide +kernel)

private def box30328_28_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram96_right.bind (run row30328Orientation.signs 32 0x63b88276876574837263a8538653a2538253a3726372873265325320321063b882b686536370317065203176607363b886536532637063b860738653637063b8607386728732653263b882b6865363b8865065b0617260726370321043b831b772b582536572b250712031204210321072b5b052b2502150))).map Grid.toRows)
private def box30328_28_gram98_run0 : Option (Grid 12) := box30328_28_gram98_run0Rows.map Grid.ofRows
private theorem box30328_28_gram98_run0_eq : (box30328_28_gram96_right.bind (run row30328Orientation.signs 32 0x63b88276876574837263a8538653a2538253a3726372873265325320321063b882b686536370317065203176607363b886536532637063b860738653637063b8607386728732653263b882b6865363b8865065b0617260726370321043b831b772b582536572b250712031204210321072b5b052b2502150)) = box30328_28_gram98_run0 := by decide +kernel

private def box30328_28_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram98_run0.bind (run row30328Orientation.signs 28 0x63b88276876574837263a8538653a2538253a3726372873265325320321063b882b686536370317065203176607363b886536532637063b8))).map Grid.toRows)
private def box30328_28_gram98_run32 : Option (Grid 12) := box30328_28_gram98_run32Rows.map Grid.ofRows
private theorem box30328_28_gram98_run32_eq : (box30328_28_gram98_run0.bind (run row30328Orientation.signs 28 0x63b88276876574837263a8538653a2538253a3726372873265325320321063b882b686536370317065203176607363b886536532637063b8)) = box30328_28_gram98_run32 := by decide +kernel

private theorem box30328_28_gram98_run : box30328_28_gram96_right.bind (run row30328Orientation.signs 60 0x63b88276876574837263a8538653a2538253a3726372873265325320321063b882b686536370317065203176607363b886536532637063b860738653637063b8607386728732653263b882b6865363b8865065b0617260726370321043b831b772b582536572b250712031204210321072b5b052b2502150) = box30328_28_gram98_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x63b88276876574837263a8538653a2538253a3726372873265325320321063b882b686536370317065203176607363b886536532637063b860738653637063b8607386728732653263b882b6865363b8865065b0617260726370321043b831b772b582536572b250712031204210321072b5b052b2502150 box30328_28_gram98_run0_eq (box30328_28_gram98_run32_eq)

private def box30328_28_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram98_run32 0 0 0 7 (102052188505405) false).map Grid.toRows)
private def box30328_28_gram98_left : Option (Grid 12) := box30328_28_gram98_leftRows.map Grid.ofRows
private theorem box30328_28_gram98_left_eq : splitChild? row30328Orientation.signs box30328_28_gram98_run32 0 0 0 7 (102052188505405) false = box30328_28_gram98_left := by decide +kernel

private def box30328_28_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram98_run32 0 0 0 7 (102052188505405) true).map Grid.toRows)
private def box30328_28_gram98_right : Option (Grid 12) := box30328_28_gram98_rightRows.map Grid.ofRows
private theorem box30328_28_gram98_right_eq : splitChild? row30328Orientation.signs box30328_28_gram98_run32 0 0 0 7 (102052188505405) true = box30328_28_gram98_right := by decide +kernel

private def box30328_28_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram98_left.bind (run row30328Orientation.signs 10 0x8520827676857285807386538052873285326532))).map Grid.toRows)
private def box30328_28_gram99_run0 : Option (Grid 12) := box30328_28_gram99_run0Rows.map Grid.ofRows
private theorem box30328_28_gram99_run0_eq : (box30328_28_gram98_left.bind (run row30328Orientation.signs 10 0x8520827676857285807386538052873285326532)) = box30328_28_gram99_run0 := by decide +kernel

private theorem box30328_28_gram99_run : box30328_28_gram98_left.bind (run row30328Orientation.signs 10 0x8520827676857285807386538052873285326532) = box30328_28_gram99_run0 :=
  box30328_28_gram99_run0_eq

def box30328_28_gram99 : Tree 12 := .close 10 0x8520827676857285807386538052873285326532
private theorem box30328_28_gram99_checked : box30328_28_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram98_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram99_run (by decide +kernel)

private def box30328_28_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram98_right.bind (run row30328Orientation.signs 28 0x20a5a284a08442a34283408380738263a853a253a05343a2a48253824382a872a37263728762805287327632853242714231317072307130))).map Grid.toRows)
private def box30328_28_gram100_run0 : Option (Grid 12) := box30328_28_gram100_run0Rows.map Grid.ofRows
private theorem box30328_28_gram100_run0_eq : (box30328_28_gram98_right.bind (run row30328Orientation.signs 28 0x20a5a284a08442a34283408380738263a853a253a05343a2a48253824382a872a37263728762805287327632853242714231317072307130)) = box30328_28_gram100_run0 := by decide +kernel

private theorem box30328_28_gram100_run : box30328_28_gram98_right.bind (run row30328Orientation.signs 28 0x20a5a284a08442a34283408380738263a853a253a05343a2a48253824382a872a37263728762805287327632853242714231317072307130) = box30328_28_gram100_run0 :=
  box30328_28_gram100_run0_eq

def box30328_28_gram100 : Tree 12 := .close 28 0x20a5a284a08442a34283408380738263a853a253a05343a2a48253824382a872a37263728762805287327632853242714231317072307130
private theorem box30328_28_gram100_checked : box30328_28_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram98_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram100_run (by decide +kernel)

def box30328_28_gram98 : Tree 12 := .split 60 0x63b88276876574837263a8538653a2538253a3726372873265325320321063b882b686536370317065203176607363b886536532637063b860738653637063b8607386728732653263b882b6865363b8865065b0617260726370321043b831b772b582536572b250712031204210321072b5b052b2502150 0 7 (102052188505405) box30328_28_gram99 box30328_28_gram100
private theorem box30328_28_gram98_checked : box30328_28_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram98_run box30328_28_gram98_left_eq box30328_28_gram98_right_eq box30328_28_gram99_checked box30328_28_gram100_checked

def box30328_28_gram96 : Tree 12 := .split 9 0x823080738753321053b731b7a8b571a56572 0 5 (113325084851051) box30328_28_gram97 box30328_28_gram98
private theorem box30328_28_gram96_checked : box30328_28_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram96_run box30328_28_gram96_left_eq box30328_28_gram96_right_eq box30328_28_gram97_checked box30328_28_gram98_checked

def box30328_28_gram88 : Tree 12 := .split 34 0xb073b370b073b3a0a372a0726072327072b5b073b3a0b250b073a372b052b3a0a3703270b210b073a072b052b3a072a0b210b073a051b3a0a120a372a072327072507120 5 7 (-199090701332286) box30328_28_gram89 box30328_28_gram96
private theorem box30328_28_gram88_checked : box30328_28_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram88_run box30328_28_gram88_left_eq box30328_28_gram88_right_eq box30328_28_gram89_checked box30328_28_gram96_checked

private def box30328_28_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram87_right.bind (run row30328Orientation.signs 21 0x65b072b5b073b3706370b250b073b0526052b3a0a1207120b210b073b3a26572a372a072327072507230))).map Grid.toRows)
private def box30328_28_gram101_run0 : Option (Grid 12) := box30328_28_gram101_run0Rows.map Grid.ofRows
private theorem box30328_28_gram101_run0_eq : (box30328_28_gram87_right.bind (run row30328Orientation.signs 21 0x65b072b5b073b3706370b250b073b0526052b3a0a1207120b210b073b3a26572a372a072327072507230)) = box30328_28_gram101_run0 := by decide +kernel

private theorem box30328_28_gram101_run : box30328_28_gram87_right.bind (run row30328Orientation.signs 21 0x65b072b5b073b3706370b250b073b0526052b3a0a1207120b210b073b3a26572a372a072327072507230) = box30328_28_gram101_run0 :=
  box30328_28_gram101_run0_eq

private def box30328_28_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram101_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram101_left : Option (Grid 12) := box30328_28_gram101_leftRows.map Grid.ofRows
private theorem box30328_28_gram101_left_eq : splitChild? row30328Orientation.signs box30328_28_gram101_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram101_left := by decide +kernel

private def box30328_28_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram101_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram101_right : Option (Grid 12) := box30328_28_gram101_rightRows.map Grid.ofRows
private theorem box30328_28_gram101_right_eq : splitChild? row30328Orientation.signs box30328_28_gram101_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram101_right := by decide +kernel

private def box30328_28_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram101_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram102_run0 : Option (Grid 12) := box30328_28_gram102_run0Rows.map Grid.ofRows
private theorem box30328_28_gram102_run0_eq : (box30328_28_gram101_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram102_run0 := by decide +kernel

private theorem box30328_28_gram102_run : box30328_28_gram101_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram102_run0 :=
  box30328_28_gram102_run0_eq

def box30328_28_gram102 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram102_checked : box30328_28_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram102_run (by decide +kernel)

private def box30328_28_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram101_right.bind (run row30328Orientation.signs 32 0x80738052853232108276317672b563858765b265865353828732637065206120321063b8827631a5607386538253a372873263706520321063b8827631a560738672a3728732321063b882b631a586538253a37286508230321031a580738753a3726172321053b731b771a5))).map Grid.toRows)
private def box30328_28_gram103_run0 : Option (Grid 12) := box30328_28_gram103_run0Rows.map Grid.ofRows
private theorem box30328_28_gram103_run0_eq : (box30328_28_gram101_right.bind (run row30328Orientation.signs 32 0x80738052853232108276317672b563858765b265865353828732637065206120321063b8827631a5607386538253a372873263706520321063b8827631a560738672a3728732321063b882b631a586538253a37286508230321031a580738753a3726172321053b731b771a5)) = box30328_28_gram103_run0 := by decide +kernel

private def box30328_28_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram103_run0.bind (run row30328Orientation.signs 22 0x80738052853232108276317672b563858765b265865353828732637065206120321063b8827631a560738653))).map Grid.toRows)
private def box30328_28_gram103_run32 : Option (Grid 12) := box30328_28_gram103_run32Rows.map Grid.ofRows
private theorem box30328_28_gram103_run32_eq : (box30328_28_gram103_run0.bind (run row30328Orientation.signs 22 0x80738052853232108276317672b563858765b265865353828732637065206120321063b8827631a560738653)) = box30328_28_gram103_run32 := by decide +kernel

private theorem box30328_28_gram103_run : box30328_28_gram101_right.bind (run row30328Orientation.signs 54 0x80738052853232108276317672b563858765b265865353828732637065206120321063b8827631a5607386538253a372873263706520321063b8827631a560738672a3728732321063b882b631a586538253a37286508230321031a580738753a3726172321053b731b771a5) = box30328_28_gram103_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x80738052853232108276317672b563858765b265865353828732637065206120321063b8827631a5607386538253a372873263706520321063b8827631a560738672a3728732321063b882b631a586538253a37286508230321031a580738753a3726172321053b731b771a5 box30328_28_gram103_run0_eq (box30328_28_gram103_run32_eq)

def box30328_28_gram103 : Tree 12 := .close 54 0x80738052853232108276317672b563858765b265865353828732637065206120321063b8827631a5607386538253a372873263706520321063b8827631a560738672a3728732321063b882b631a586538253a37286508230321031a580738753a3726172321053b731b771a5
private theorem box30328_28_gram103_checked : box30328_28_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram103_run (by decide +kernel)

def box30328_28_gram101 : Tree 12 := .split 21 0x65b072b5b073b3706370b250b073b0526052b3a0a1207120b210b073b3a26572a372a072327072507230 5 7 (-199090701332286) box30328_28_gram102 box30328_28_gram103
private theorem box30328_28_gram101_checked : box30328_28_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram101_run box30328_28_gram101_left_eq box30328_28_gram101_right_eq box30328_28_gram102_checked box30328_28_gram103_checked

def box30328_28_gram87 : Tree 12 := .split 3 0xb052a0512150 0 7 (107688636678228) box30328_28_gram88 box30328_28_gram101
theorem box30328_28_gram87_checked : box30328_28_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram87_run box30328_28_gram87_left_eq box30328_28_gram87_right_eq box30328_28_gram88_checked box30328_28_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
