module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram45_right.bind (run row30493Orientation.signs 2 0xb3755073))).map Grid.toRows)
private def box30493_0_gram85_run0 : Option (Grid 12) := box30493_0_gram85_run0Rows.map Grid.ofRows
private theorem box30493_0_gram85_run0_eq : (box30493_0_gram45_right.bind (run row30493Orientation.signs 2 0xb3755073)) = box30493_0_gram85_run0 := by decide +kernel

private theorem box30493_0_gram85_run : box30493_0_gram45_right.bind (run row30493Orientation.signs 2 0xb3755073) = box30493_0_gram85_run0 :=
  box30493_0_gram85_run0_eq

private def box30493_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram85_run0 0 0 2 3 (85065168438236) false).map Grid.toRows)
private def box30493_0_gram85_left : Option (Grid 12) := box30493_0_gram85_leftRows.map Grid.ofRows
private theorem box30493_0_gram85_left_eq : splitChild? row30493Orientation.signs box30493_0_gram85_run0 0 0 2 3 (85065168438236) false = box30493_0_gram85_left := by decide +kernel

private def box30493_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram85_run0 0 0 2 3 (85065168438236) true).map Grid.toRows)
private def box30493_0_gram85_right : Option (Grid 12) := box30493_0_gram85_rightRows.map Grid.ofRows
private theorem box30493_0_gram85_right_eq : splitChild? row30493Orientation.signs box30493_0_gram85_run0 0 0 2 3 (85065168438236) true = box30493_0_gram85_right := by decide +kernel

private def box30493_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram85_left.bind (run row30493Orientation.signs 4 0x9583879298327032))).map Grid.toRows)
private def box30493_0_gram86_run0 : Option (Grid 12) := box30493_0_gram86_run0Rows.map Grid.ofRows
private theorem box30493_0_gram86_run0_eq : (box30493_0_gram85_left.bind (run row30493Orientation.signs 4 0x9583879298327032)) = box30493_0_gram86_run0 := by decide +kernel

private theorem box30493_0_gram86_run : box30493_0_gram85_left.bind (run row30493Orientation.signs 4 0x9583879298327032) = box30493_0_gram86_run0 :=
  box30493_0_gram86_run0_eq

private def box30493_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram86_run0 0 0 3 5 (-37428308195352) false).map Grid.toRows)
private def box30493_0_gram86_left : Option (Grid 12) := box30493_0_gram86_leftRows.map Grid.ofRows
private theorem box30493_0_gram86_left_eq : splitChild? row30493Orientation.signs box30493_0_gram86_run0 0 0 3 5 (-37428308195352) false = box30493_0_gram86_left := by decide +kernel

private def box30493_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram86_run0 0 0 3 5 (-37428308195352) true).map Grid.toRows)
private def box30493_0_gram86_right : Option (Grid 12) := box30493_0_gram86_rightRows.map Grid.ofRows
private theorem box30493_0_gram86_right_eq : splitChild? row30493Orientation.signs box30493_0_gram86_run0 0 0 3 5 (-37428308195352) true = box30493_0_gram86_right := by decide +kernel

private def box30493_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram86_left.bind (run row30493Orientation.signs 6 0xa2b7b375a7b3b25342537532))).map Grid.toRows)
private def box30493_0_gram87_run0 : Option (Grid 12) := box30493_0_gram87_run0Rows.map Grid.ofRows
private theorem box30493_0_gram87_run0_eq : (box30493_0_gram86_left.bind (run row30493Orientation.signs 6 0xa2b7b375a7b3b25342537532)) = box30493_0_gram87_run0 := by decide +kernel

private theorem box30493_0_gram87_run : box30493_0_gram86_left.bind (run row30493Orientation.signs 6 0xa2b7b375a7b3b25342537532) = box30493_0_gram87_run0 :=
  box30493_0_gram87_run0_eq

private def box30493_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram87_run0 0 0 2 3 (73155953377515) false).map Grid.toRows)
private def box30493_0_gram87_left : Option (Grid 12) := box30493_0_gram87_leftRows.map Grid.ofRows
private theorem box30493_0_gram87_left_eq : splitChild? row30493Orientation.signs box30493_0_gram87_run0 0 0 2 3 (73155953377515) false = box30493_0_gram87_left := by decide +kernel

private def box30493_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram87_run0 0 0 2 3 (73155953377515) true).map Grid.toRows)
private def box30493_0_gram87_right : Option (Grid 12) := box30493_0_gram87_rightRows.map Grid.ofRows
private theorem box30493_0_gram87_right_eq : splitChild? row30493Orientation.signs box30493_0_gram87_run0 0 0 2 3 (73155953377515) true = box30493_0_gram87_right := by decide +kernel

private def box30493_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram87_left.bind (run row30493Orientation.signs 32 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563b95397539253759290526052b832983276329532b86071602150762092b663b5b3755093b563b9539753865376539253b0726352905260529532753270325032))).map Grid.toRows)
private def box30493_0_gram88_run0 : Option (Grid 12) := box30493_0_gram88_run0Rows.map Grid.ofRows
private theorem box30493_0_gram88_run0_eq : (box30493_0_gram87_left.bind (run row30493Orientation.signs 32 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563b95397539253759290526052b832983276329532b86071602150762092b663b5b3755093b563b9539753865376539253b0726352905260529532753270325032)) = box30493_0_gram88_run0 := by decide +kernel

private def box30493_0_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram88_run0.bind (run row30493Orientation.signs 32 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563))).map Grid.toRows)
private def box30493_0_gram88_run32 : Option (Grid 12) := box30493_0_gram88_run32Rows.map Grid.ofRows
private theorem box30493_0_gram88_run32_eq : (box30493_0_gram88_run0.bind (run row30493Orientation.signs 32 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563)) = box30493_0_gram88_run32 := by decide +kernel

private def box30493_0_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram88_run32.bind (run row30493Orientation.signs 32 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375))).map Grid.toRows)
private def box30493_0_gram88_run64 : Option (Grid 12) := box30493_0_gram88_run64Rows.map Grid.ofRows
private theorem box30493_0_gram88_run64_eq : (box30493_0_gram88_run32.bind (run row30493Orientation.signs 32 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375)) = box30493_0_gram88_run64 := by decide +kernel

private def box30493_0_gram88_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram88_run64.bind (run row30493Orientation.signs 10 0x90434392905243b14051b431423131b031b54295))).map Grid.toRows)
private def box30493_0_gram88_run96 : Option (Grid 12) := box30493_0_gram88_run96Rows.map Grid.ofRows
private theorem box30493_0_gram88_run96_eq : (box30493_0_gram88_run64.bind (run row30493Orientation.signs 10 0x90434392905243b14051b431423131b031b54295)) = box30493_0_gram88_run96 := by decide +kernel

private theorem box30493_0_gram88_run : box30493_0_gram87_left.bind (run row30493Orientation.signs 106 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563b95397539253759290526052b832983276329532b86071602150762092b663b5b3755093b563b9539753865376539253b0726352905260529532753270325032) = box30493_0_gram88_run96 :=
  run_from_eq row30493Orientation.signs 32 74 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563b95397539253759290526052b832983276329532b86071602150762092b663b5b3755093b563b9539753865376539253b0726352905260529532753270325032 box30493_0_gram88_run0_eq (run_from_eq row30493Orientation.signs 32 42 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563 box30493_0_gram88_run32_eq (run_from_eq row30493Orientation.signs 32 10 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375 box30493_0_gram88_run64_eq (box30493_0_gram88_run96_eq)))

def box30493_0_gram88 : Tree 12 := .close 106 0x90434392905243b14051b431423131b031b54295b375b175b1a4a19454b3a1b35093b563b453759254924392a982a382b0729052953243914231b16071603160216076203120421092b6a17663b58295a685b375b17591756175a5b3a2b3b563b063b9539753b253769275926052983295324391409171603160215076203120a3b892b676b563b58295b375917561755093b563b95397539253759290526052b832983276329532b86071602150762092b663b5b3755093b563b9539753865376539253b0726352905260529532753270325032
private theorem box30493_0_gram88_checked : box30493_0_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram87_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram88_run (by decide +kernel)

private def box30493_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram87_right.bind (run row30493Orientation.signs 12 0xb8607160b375807386537653b07263526052753270325032))).map Grid.toRows)
private def box30493_0_gram89_run0 : Option (Grid 12) := box30493_0_gram89_run0Rows.map Grid.ofRows
private theorem box30493_0_gram89_run0_eq : (box30493_0_gram87_right.bind (run row30493Orientation.signs 12 0xb8607160b375807386537653b07263526052753270325032)) = box30493_0_gram89_run0 := by decide +kernel

private theorem box30493_0_gram89_run : box30493_0_gram87_right.bind (run row30493Orientation.signs 12 0xb8607160b375807386537653b07263526052753270325032) = box30493_0_gram89_run0 :=
  box30493_0_gram89_run0_eq

private def box30493_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram89_run0 0 0 3 5 (-49337523256073) false).map Grid.toRows)
private def box30493_0_gram89_left : Option (Grid 12) := box30493_0_gram89_leftRows.map Grid.ofRows
private theorem box30493_0_gram89_left_eq : splitChild? row30493Orientation.signs box30493_0_gram89_run0 0 0 3 5 (-49337523256073) false = box30493_0_gram89_left := by decide +kernel

private def box30493_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram89_run0 0 0 3 5 (-49337523256073) true).map Grid.toRows)
private def box30493_0_gram89_right : Option (Grid 12) := box30493_0_gram89_rightRows.map Grid.ofRows
private theorem box30493_0_gram89_right_eq : splitChild? row30493Orientation.signs box30493_0_gram89_run0 0 0 3 5 (-49337523256073) true = box30493_0_gram89_right := by decide +kernel

private def box30493_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram89_left.bind (run row30493Orientation.signs 30 0xa194a982983292b6a1859175a5b3a2b3b563b9539753b25381607160a3b876b5b375617576838073b5639563b8538753865382536352605275325032))).map Grid.toRows)
private def box30493_0_gram90_run0 : Option (Grid 12) := box30493_0_gram90_run0Rows.map Grid.ofRows
private theorem box30493_0_gram90_run0_eq : (box30493_0_gram89_left.bind (run row30493Orientation.signs 30 0xa194a982983292b6a1859175a5b3a2b3b563b9539753b25381607160a3b876b5b375617576838073b5639563b8538753865382536352605275325032)) = box30493_0_gram90_run0 := by decide +kernel

private theorem box30493_0_gram90_run : box30493_0_gram89_left.bind (run row30493Orientation.signs 30 0xa194a982983292b6a1859175a5b3a2b3b563b9539753b25381607160a3b876b5b375617576838073b5639563b8538753865382536352605275325032) = box30493_0_gram90_run0 :=
  box30493_0_gram90_run0_eq

def box30493_0_gram90 : Tree 12 := .close 30 0xa194a982983292b6a1859175a5b3a2b3b563b9539753b25381607160a3b876b5b375617576838073b5639563b8538753865382536352605275325032
private theorem box30493_0_gram90_checked : box30493_0_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram89_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram90_run (by decide +kernel)

private def box30493_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram89_right.bind (run row30493Orientation.signs 32 0xa194a1b3b153a9829832a261a6803160216021503120a3b8a2b792b6a176a07676b563b5a685b375917561758265b194a194a5b3a2b35093a083b563b953b8538653b253925360529532a761a6807160a3b892b663b5b375917561755093a0838073b563b953b8539753875386537653635290526052953275325032))).map Grid.toRows)
private def box30493_0_gram91_run0 : Option (Grid 12) := box30493_0_gram91_run0Rows.map Grid.ofRows
private theorem box30493_0_gram91_run0_eq : (box30493_0_gram89_right.bind (run row30493Orientation.signs 32 0xa194a1b3b153a9829832a261a6803160216021503120a3b8a2b792b6a176a07676b563b5a685b375917561758265b194a194a5b3a2b35093a083b563b953b8538653b253925360529532a761a6807160a3b892b663b5b375917561755093a0838073b563b953b8539753875386537653635290526052953275325032)) = box30493_0_gram91_run0 := by decide +kernel

private def box30493_0_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram91_run0.bind (run row30493Orientation.signs 30 0xa194a1b3b153a9829832a261a6803160216021503120a3b8a2b792b6a176a07676b563b5a685b375917561758265b194a194a5b3a2b35093a083b563))).map Grid.toRows)
private def box30493_0_gram91_run32 : Option (Grid 12) := box30493_0_gram91_run32Rows.map Grid.ofRows
private theorem box30493_0_gram91_run32_eq : (box30493_0_gram91_run0.bind (run row30493Orientation.signs 30 0xa194a1b3b153a9829832a261a6803160216021503120a3b8a2b792b6a176a07676b563b5a685b375917561758265b194a194a5b3a2b35093a083b563)) = box30493_0_gram91_run32 := by decide +kernel

private theorem box30493_0_gram91_run : box30493_0_gram89_right.bind (run row30493Orientation.signs 62 0xa194a1b3b153a9829832a261a6803160216021503120a3b8a2b792b6a176a07676b563b5a685b375917561758265b194a194a5b3a2b35093a083b563b953b8538653b253925360529532a761a6807160a3b892b663b5b375917561755093a0838073b563b953b8539753875386537653635290526052953275325032) = box30493_0_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0xa194a1b3b153a9829832a261a6803160216021503120a3b8a2b792b6a176a07676b563b5a685b375917561758265b194a194a5b3a2b35093a083b563b953b8538653b253925360529532a761a6807160a3b892b663b5b375917561755093a0838073b563b953b8539753875386537653635290526052953275325032 box30493_0_gram91_run0_eq (box30493_0_gram91_run32_eq)

def box30493_0_gram91 : Tree 12 := .close 62 0xa194a1b3b153a9829832a261a6803160216021503120a3b8a2b792b6a176a07676b563b5a685b375917561758265b194a194a5b3a2b35093a083b563b953b8538653b253925360529532a761a6807160a3b892b663b5b375917561755093a0838073b563b953b8539753875386537653635290526052953275325032
private theorem box30493_0_gram91_checked : box30493_0_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram89_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram91_run (by decide +kernel)

def box30493_0_gram89 : Tree 12 := .split 12 0xb8607160b375807386537653b07263526052753270325032 3 5 (-49337523256073) box30493_0_gram90 box30493_0_gram91
private theorem box30493_0_gram89_checked : box30493_0_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram87_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram89_run box30493_0_gram89_left_eq box30493_0_gram89_right_eq box30493_0_gram90_checked box30493_0_gram91_checked

def box30493_0_gram87 : Tree 12 := .split 6 0xa2b7b375a7b3b25342537532 2 3 (73155953377515) box30493_0_gram88 box30493_0_gram89
private theorem box30493_0_gram87_checked : box30493_0_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram86_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram87_run box30493_0_gram87_left_eq box30493_0_gram87_right_eq box30493_0_gram88_checked box30493_0_gram89_checked

private def box30493_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram86_right.bind (run row30493Orientation.signs 32 0xa194a941a976a17676b5a68591756175a7b3a5b39753865376927592539295327160a3b892b663b5b375b865b563b953975386537653b253925375926352605295325032))).map Grid.toRows)
private def box30493_0_gram92_run0 : Option (Grid 12) := box30493_0_gram92_run0Rows.map Grid.ofRows
private theorem box30493_0_gram92_run0_eq : (box30493_0_gram86_right.bind (run row30493Orientation.signs 32 0xa194a941a976a17676b5a68591756175a7b3a5b39753865376927592539295327160a3b892b663b5b375b865b563b953975386537653b253925375926352605295325032)) = box30493_0_gram92_run0 := by decide +kernel

private def box30493_0_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram92_run0.bind (run row30493Orientation.signs 2 0xa194a941))).map Grid.toRows)
private def box30493_0_gram92_run32 : Option (Grid 12) := box30493_0_gram92_run32Rows.map Grid.ofRows
private theorem box30493_0_gram92_run32_eq : (box30493_0_gram92_run0.bind (run row30493Orientation.signs 2 0xa194a941)) = box30493_0_gram92_run32 := by decide +kernel

private theorem box30493_0_gram92_run : box30493_0_gram86_right.bind (run row30493Orientation.signs 34 0xa194a941a976a17676b5a68591756175a7b3a5b39753865376927592539295327160a3b892b663b5b375b865b563b953975386537653b253925375926352605295325032) = box30493_0_gram92_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0xa194a941a976a17676b5a68591756175a7b3a5b39753865376927592539295327160a3b892b663b5b375b865b563b953975386537653b253925375926352605295325032 box30493_0_gram92_run0_eq (box30493_0_gram92_run32_eq)

def box30493_0_gram92 : Tree 12 := .close 34 0xa194a941a976a17676b5a68591756175a7b3a5b39753865376927592539295327160a3b892b663b5b375b865b563b953975386537653b253925375926352605295325032
private theorem box30493_0_gram92_checked : box30493_0_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram86_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram92_run (by decide +kernel)

def box30493_0_gram86 : Tree 12 := .split 4 0x9583879298327032 3 5 (-37428308195352) box30493_0_gram87 box30493_0_gram92
private theorem box30493_0_gram86_checked : box30493_0_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram85_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram86_run box30493_0_gram86_left_eq box30493_0_gram86_right_eq box30493_0_gram87_checked box30493_0_gram92_checked

private def box30493_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram85_right.bind (run row30493Orientation.signs 10 0x8732872080738720807387208073879298327032))).map Grid.toRows)
private def box30493_0_gram93_run0 : Option (Grid 12) := box30493_0_gram93_run0Rows.map Grid.ofRows
private theorem box30493_0_gram93_run0_eq : (box30493_0_gram85_right.bind (run row30493Orientation.signs 10 0x8732872080738720807387208073879298327032)) = box30493_0_gram93_run0 := by decide +kernel

private theorem box30493_0_gram93_run : box30493_0_gram85_right.bind (run row30493Orientation.signs 10 0x8732872080738720807387208073879298327032) = box30493_0_gram93_run0 :=
  box30493_0_gram93_run0_eq

private def box30493_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram93_run0 0 0 3 5 (-37428308195352) false).map Grid.toRows)
private def box30493_0_gram93_left : Option (Grid 12) := box30493_0_gram93_leftRows.map Grid.ofRows
private theorem box30493_0_gram93_left_eq : splitChild? row30493Orientation.signs box30493_0_gram93_run0 0 0 3 5 (-37428308195352) false = box30493_0_gram93_left := by decide +kernel

private def box30493_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram93_run0 0 0 3 5 (-37428308195352) true).map Grid.toRows)
private def box30493_0_gram93_right : Option (Grid 12) := box30493_0_gram93_rightRows.map Grid.ofRows
private theorem box30493_0_gram93_right_eq : splitChild? row30493Orientation.signs box30493_0_gram93_run0 0 0 3 5 (-37428308195352) true = box30493_0_gram93_right := by decide +kernel

private theorem box30493_0_gram94_run : box30493_0_gram93_left.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram93_left :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram93_left

private def box30493_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram93_left 0 0 2 3 (96974383498957) false).map Grid.toRows)
private def box30493_0_gram94_left : Option (Grid 12) := box30493_0_gram94_leftRows.map Grid.ofRows
private theorem box30493_0_gram94_left_eq : splitChild? row30493Orientation.signs box30493_0_gram93_left 0 0 2 3 (96974383498957) false = box30493_0_gram94_left := by decide +kernel

private def box30493_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram93_left 0 0 2 3 (96974383498957) true).map Grid.toRows)
private def box30493_0_gram94_right : Option (Grid 12) := box30493_0_gram94_rightRows.map Grid.ofRows
private theorem box30493_0_gram94_right_eq : splitChild? row30493Orientation.signs box30493_0_gram93_left 0 0 2 3 (96974383498957) true = box30493_0_gram94_right := by decide +kernel

private def box30493_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram94_left.bind (run row30493Orientation.signs 18 0xa2b7a7b3b0724051816031603120b375807395638653b253215363526052753270325032))).map Grid.toRows)
private def box30493_0_gram95_run0 : Option (Grid 12) := box30493_0_gram95_run0Rows.map Grid.ofRows
private theorem box30493_0_gram95_run0_eq : (box30493_0_gram94_left.bind (run row30493Orientation.signs 18 0xa2b7a7b3b0724051816031603120b375807395638653b253215363526052753270325032)) = box30493_0_gram95_run0 := by decide +kernel

private theorem box30493_0_gram95_run : box30493_0_gram94_left.bind (run row30493Orientation.signs 18 0xa2b7a7b3b0724051816031603120b375807395638653b253215363526052753270325032) = box30493_0_gram95_run0 :=
  box30493_0_gram95_run0_eq

private def box30493_0_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram95_run0 0 0 3 5 (-49337523256073) false).map Grid.toRows)
private def box30493_0_gram95_left : Option (Grid 12) := box30493_0_gram95_leftRows.map Grid.ofRows
private theorem box30493_0_gram95_left_eq : splitChild? row30493Orientation.signs box30493_0_gram95_run0 0 0 3 5 (-49337523256073) false = box30493_0_gram95_left := by decide +kernel

private def box30493_0_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram95_run0 0 0 3 5 (-49337523256073) true).map Grid.toRows)
private def box30493_0_gram95_right : Option (Grid 12) := box30493_0_gram95_rightRows.map Grid.ofRows
private theorem box30493_0_gram95_right_eq : splitChild? row30493Orientation.signs box30493_0_gram95_run0 0 0 3 5 (-49337523256073) true = box30493_0_gram95_right := by decide +kernel

private def box30493_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram95_left.bind (run row30493Orientation.signs 32 0xa194a982a28092b6a1859175a5b3a2b3a0b3a0518120a3b8a5b7a076a685a185b375a7b3a5b3a083b563b953b85398539753b860816071602150a3b876b5b375768380739563b8538753865382536352605275325032))).map Grid.toRows)
private def box30493_0_gram96_run0 : Option (Grid 12) := box30493_0_gram96_run0Rows.map Grid.ofRows
private theorem box30493_0_gram96_run0_eq : (box30493_0_gram95_left.bind (run row30493Orientation.signs 32 0xa194a982a28092b6a1859175a5b3a2b3a0b3a0518120a3b8a5b7a076a685a185b375a7b3a5b3a083b563b953b85398539753b860816071602150a3b876b5b375768380739563b8538753865382536352605275325032)) = box30493_0_gram96_run0 := by decide +kernel

private def box30493_0_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram96_run0.bind (run row30493Orientation.signs 11 0xa194a982a28092b6a1859175a5b3a2b3a0b3a0518120))).map Grid.toRows)
private def box30493_0_gram96_run32 : Option (Grid 12) := box30493_0_gram96_run32Rows.map Grid.ofRows
private theorem box30493_0_gram96_run32_eq : (box30493_0_gram96_run0.bind (run row30493Orientation.signs 11 0xa194a982a28092b6a1859175a5b3a2b3a0b3a0518120)) = box30493_0_gram96_run32 := by decide +kernel

private theorem box30493_0_gram96_run : box30493_0_gram95_left.bind (run row30493Orientation.signs 43 0xa194a982a28092b6a1859175a5b3a2b3a0b3a0518120a3b8a5b7a076a685a185b375a7b3a5b3a083b563b953b85398539753b860816071602150a3b876b5b375768380739563b8538753865382536352605275325032) = box30493_0_gram96_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xa194a982a28092b6a1859175a5b3a2b3a0b3a0518120a3b8a5b7a076a685a185b375a7b3a5b3a083b563b953b85398539753b860816071602150a3b876b5b375768380739563b8538753865382536352605275325032 box30493_0_gram96_run0_eq (box30493_0_gram96_run32_eq)

def box30493_0_gram96 : Tree 12 := .close 43 0xa194a982a28092b6a1859175a5b3a2b3a0b3a0518120a3b8a5b7a076a685a185b375a7b3a5b3a083b563b953b85398539753b860816071602150a3b876b5b375768380739563b8538753865382536352605275325032
private theorem box30493_0_gram96_checked : box30493_0_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram95_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram96_run (by decide +kernel)

private def box30493_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram95_right.bind (run row30493Orientation.signs 32 0x321021b771b531b5b194b953b480b86071606185b3759175b5639753b1538492b072405181607160421092b676b56185b37582658073b5639563b953b8539853875386537653b2534253215363526052953275325032))).map Grid.toRows)
private def box30493_0_gram97_run0 : Option (Grid 12) := box30493_0_gram97_run0Rows.map Grid.ofRows
private theorem box30493_0_gram97_run0_eq : (box30493_0_gram95_right.bind (run row30493Orientation.signs 32 0x321021b771b531b5b194b953b480b86071606185b3759175b5639753b1538492b072405181607160421092b676b56185b37582658073b5639563b953b8539853875386537653b2534253215363526052953275325032)) = box30493_0_gram97_run0 := by decide +kernel

private def box30493_0_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram97_run0.bind (run row30493Orientation.signs 11 0x321021b771b531b5b194b953b480b86071606185b375))).map Grid.toRows)
private def box30493_0_gram97_run32 : Option (Grid 12) := box30493_0_gram97_run32Rows.map Grid.ofRows
private theorem box30493_0_gram97_run32_eq : (box30493_0_gram97_run0.bind (run row30493Orientation.signs 11 0x321021b771b531b5b194b953b480b86071606185b375)) = box30493_0_gram97_run32 := by decide +kernel

private theorem box30493_0_gram97_run : box30493_0_gram95_right.bind (run row30493Orientation.signs 43 0x321021b771b531b5b194b953b480b86071606185b3759175b5639753b1538492b072405181607160421092b676b56185b37582658073b5639563b953b8539853875386537653b2534253215363526052953275325032) = box30493_0_gram97_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x321021b771b531b5b194b953b480b86071606185b3759175b5639753b1538492b072405181607160421092b676b56185b37582658073b5639563b953b8539853875386537653b2534253215363526052953275325032 box30493_0_gram97_run0_eq (box30493_0_gram97_run32_eq)

def box30493_0_gram97 : Tree 12 := .close 43 0x321021b771b531b5b194b953b480b86071606185b3759175b5639753b1538492b072405181607160421092b676b56185b37582658073b5639563b953b8539853875386537653b2534253215363526052953275325032
private theorem box30493_0_gram97_checked : box30493_0_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram95_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram97_run (by decide +kernel)

def box30493_0_gram95 : Tree 12 := .split 18 0xa2b7a7b3b0724051816031603120b375807395638653b253215363526052753270325032 3 5 (-49337523256073) box30493_0_gram96 box30493_0_gram97
private theorem box30493_0_gram95_checked : box30493_0_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram94_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram95_run box30493_0_gram95_left_eq box30493_0_gram95_right_eq box30493_0_gram96_checked box30493_0_gram97_checked

private def box30493_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram94_right.bind (run row30493Orientation.signs 25 0x81208073849242102153403171203120a7b3b07221604051a3b8b37550738653b25382534253635260529832753270325032))).map Grid.toRows)
private def box30493_0_gram98_run0 : Option (Grid 12) := box30493_0_gram98_run0Rows.map Grid.ofRows
private theorem box30493_0_gram98_run0_eq : (box30493_0_gram94_right.bind (run row30493Orientation.signs 25 0x81208073849242102153403171203120a7b3b07221604051a3b8b37550738653b25382534253635260529832753270325032)) = box30493_0_gram98_run0 := by decide +kernel

private theorem box30493_0_gram98_run : box30493_0_gram94_right.bind (run row30493Orientation.signs 25 0x81208073849242102153403171203120a7b3b07221604051a3b8b37550738653b25382534253635260529832753270325032) = box30493_0_gram98_run0 :=
  box30493_0_gram98_run0_eq

private def box30493_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram98_run0 0 0 3 5 (-49337523256073) false).map Grid.toRows)
private def box30493_0_gram98_left : Option (Grid 12) := box30493_0_gram98_leftRows.map Grid.ofRows
private theorem box30493_0_gram98_left_eq : splitChild? row30493Orientation.signs box30493_0_gram98_run0 0 0 3 5 (-49337523256073) false = box30493_0_gram98_left := by decide +kernel

private def box30493_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram98_run0 0 0 3 5 (-49337523256073) true).map Grid.toRows)
private def box30493_0_gram98_right : Option (Grid 12) := box30493_0_gram98_rightRows.map Grid.ofRows
private theorem box30493_0_gram98_right_eq : splitChild? row30493Orientation.signs box30493_0_gram98_run0 0 0 3 5 (-49337523256073) true = box30493_0_gram98_right := by decide +kernel

private def box30493_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram98_left.bind (run row30493Orientation.signs 32 0xb1a4a194a953b1539153a581b4818451b4803180b4508120312081baa3b8b1a8a185a5b3b853b15321538492b0725481816031608120a3b86185b375b075807350739563b85387538653b25382534253815363526052753250328160))).map Grid.toRows)
private def box30493_0_gram99_run0 : Option (Grid 12) := box30493_0_gram99_run0Rows.map Grid.ofRows
private theorem box30493_0_gram99_run0_eq : (box30493_0_gram98_left.bind (run row30493Orientation.signs 32 0xb1a4a194a953b1539153a581b4818451b4803180b4508120312081baa3b8b1a8a185a5b3b853b15321538492b0725481816031608120a3b86185b375b075807350739563b85387538653b25382534253815363526052753250328160)) = box30493_0_gram99_run0 := by decide +kernel

private def box30493_0_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram99_run0.bind (run row30493Orientation.signs 14 0xb1a4a194a953b1539153a581b4818451b4803180b4508120312081ba))).map Grid.toRows)
private def box30493_0_gram99_run32 : Option (Grid 12) := box30493_0_gram99_run32Rows.map Grid.ofRows
private theorem box30493_0_gram99_run32_eq : (box30493_0_gram99_run0.bind (run row30493Orientation.signs 14 0xb1a4a194a953b1539153a581b4818451b4803180b4508120312081ba)) = box30493_0_gram99_run32 := by decide +kernel

private theorem box30493_0_gram99_run : box30493_0_gram98_left.bind (run row30493Orientation.signs 46 0xb1a4a194a953b1539153a581b4818451b4803180b4508120312081baa3b8b1a8a185a5b3b853b15321538492b0725481816031608120a3b86185b375b075807350739563b85387538653b25382534253815363526052753250328160) = box30493_0_gram99_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xb1a4a194a953b1539153a581b4818451b4803180b4508120312081baa3b8b1a8a185a5b3b853b15321538492b0725481816031608120a3b86185b375b075807350739563b85387538653b25382534253815363526052753250328160 box30493_0_gram99_run0_eq (box30493_0_gram99_run32_eq)

def box30493_0_gram99 : Tree 12 := .close 46 0xb1a4a194a953b1539153a581b4818451b4803180b4508120312081baa3b8b1a8a185a5b3b853b15321538492b0725481816031608120a3b86185b375b075807350739563b85387538653b25382534253815363526052753250328160
private theorem box30493_0_gram99_checked : box30493_0_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram98_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram99_run (by decide +kernel)

private def box30493_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram98_right.bind (run row30493Orientation.signs 32 0x41baa1b7b49671b5b194b953b1539153a7616431a680b4804380b860716031206185b3759175a0838073b5639563b063b85387538653765381537153215363526052753250328160))).map Grid.toRows)
private def box30493_0_gram100_run0 : Option (Grid 12) := box30493_0_gram100_run0Rows.map Grid.ofRows
private theorem box30493_0_gram100_run0_eq : (box30493_0_gram98_right.bind (run row30493Orientation.signs 32 0x41baa1b7b49671b5b194b953b1539153a7616431a680b4804380b860716031206185b3759175a0838073b5639563b063b85387538653765381537153215363526052753250328160)) = box30493_0_gram100_run0 := by decide +kernel

private def box30493_0_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram100_run0.bind (run row30493Orientation.signs 4 0x41baa1b7b49671b5))).map Grid.toRows)
private def box30493_0_gram100_run32 : Option (Grid 12) := box30493_0_gram100_run32Rows.map Grid.ofRows
private theorem box30493_0_gram100_run32_eq : (box30493_0_gram100_run0.bind (run row30493Orientation.signs 4 0x41baa1b7b49671b5)) = box30493_0_gram100_run32 := by decide +kernel

private theorem box30493_0_gram100_run : box30493_0_gram98_right.bind (run row30493Orientation.signs 36 0x41baa1b7b49671b5b194b953b1539153a7616431a680b4804380b860716031206185b3759175a0838073b5639563b063b85387538653765381537153215363526052753250328160) = box30493_0_gram100_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x41baa1b7b49671b5b194b953b1539153a7616431a680b4804380b860716031206185b3759175a0838073b5639563b063b85387538653765381537153215363526052753250328160 box30493_0_gram100_run0_eq (box30493_0_gram100_run32_eq)

def box30493_0_gram100 : Tree 12 := .close 36 0x41baa1b7b49671b5b194b953b1539153a7616431a680b4804380b860716031206185b3759175a0838073b5639563b063b85387538653765381537153215363526052753250328160
private theorem box30493_0_gram100_checked : box30493_0_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram98_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram100_run (by decide +kernel)

def box30493_0_gram98 : Tree 12 := .split 25 0x81208073849242102153403171203120a7b3b07221604051a3b8b37550738653b25382534253635260529832753270325032 3 5 (-49337523256073) box30493_0_gram99 box30493_0_gram100
private theorem box30493_0_gram98_checked : box30493_0_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram94_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram98_run box30493_0_gram98_left_eq box30493_0_gram98_right_eq box30493_0_gram99_checked box30493_0_gram100_checked

def box30493_0_gram94 : Tree 12 := .split 0 0x0 2 3 (96974383498957) box30493_0_gram95 box30493_0_gram98
private theorem box30493_0_gram94_checked : box30493_0_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram93_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram94_run box30493_0_gram94_left_eq box30493_0_gram94_right_eq box30493_0_gram95_checked box30493_0_gram98_checked

private def box30493_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram93_right.bind (run row30493Orientation.signs 27 0xb375a7b3b563b253849271602160421063b5b563215340513120a3b87120b3759563b853985387537653425321536352605275325032))).map Grid.toRows)
private def box30493_0_gram101_run0 : Option (Grid 12) := box30493_0_gram101_run0Rows.map Grid.ofRows
private theorem box30493_0_gram101_run0_eq : (box30493_0_gram93_right.bind (run row30493Orientation.signs 27 0xb375a7b3b563b253849271602160421063b5b563215340513120a3b87120b3759563b853985387537653425321536352605275325032)) = box30493_0_gram101_run0 := by decide +kernel

private theorem box30493_0_gram101_run : box30493_0_gram93_right.bind (run row30493Orientation.signs 27 0xb375a7b3b563b253849271602160421063b5b563215340513120a3b87120b3759563b853985387537653425321536352605275325032) = box30493_0_gram101_run0 :=
  box30493_0_gram101_run0_eq

private def box30493_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram101_run0 0 0 2 3 (96974383498957) false).map Grid.toRows)
private def box30493_0_gram101_left : Option (Grid 12) := box30493_0_gram101_leftRows.map Grid.ofRows
private theorem box30493_0_gram101_left_eq : splitChild? row30493Orientation.signs box30493_0_gram101_run0 0 0 2 3 (96974383498957) false = box30493_0_gram101_left := by decide +kernel

private def box30493_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram101_run0 0 0 2 3 (96974383498957) true).map Grid.toRows)
private def box30493_0_gram101_right : Option (Grid 12) := box30493_0_gram101_rightRows.map Grid.ofRows
private theorem box30493_0_gram101_right_eq : splitChild? row30493Orientation.signs box30493_0_gram101_run0 0 0 2 3 (96974383498957) true = box30493_0_gram101_right := by decide +kernel

private def box30493_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram101_left.bind (run row30493Orientation.signs 32 0xb31031b5b375b194b563b9537592b0729532b481b4808160812092b6b375917561758265b194b563b95397538653b2539253b153759284929532405186b0b480b8607160316021507620421092b676b563b5b37591758073b563b9539753865392532153b07263526052873295327532703250323120))).map Grid.toRows)
private def box30493_0_gram102_run0 : Option (Grid 12) := box30493_0_gram102_run0Rows.map Grid.ofRows
private theorem box30493_0_gram102_run0_eq : (box30493_0_gram101_left.bind (run row30493Orientation.signs 32 0xb31031b5b375b194b563b9537592b0729532b481b4808160812092b6b375917561758265b194b563b95397538653b2539253b153759284929532405186b0b480b8607160316021507620421092b676b563b5b37591758073b563b9539753865392532153b07263526052873295327532703250323120)) = box30493_0_gram102_run0 := by decide +kernel

private def box30493_0_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram102_run0.bind (run row30493Orientation.signs 27 0xb31031b5b375b194b563b9537592b0729532b481b4808160812092b6b375917561758265b194b563b95397538653b2539253b1537592))).map Grid.toRows)
private def box30493_0_gram102_run32 : Option (Grid 12) := box30493_0_gram102_run32Rows.map Grid.ofRows
private theorem box30493_0_gram102_run32_eq : (box30493_0_gram102_run0.bind (run row30493Orientation.signs 27 0xb31031b5b375b194b563b9537592b0729532b481b4808160812092b6b375917561758265b194b563b95397538653b2539253b1537592)) = box30493_0_gram102_run32 := by decide +kernel

private theorem box30493_0_gram102_run : box30493_0_gram101_left.bind (run row30493Orientation.signs 59 0xb31031b5b375b194b563b9537592b0729532b481b4808160812092b6b375917561758265b194b563b95397538653b2539253b153759284929532405186b0b480b8607160316021507620421092b676b563b5b37591758073b563b9539753865392532153b07263526052873295327532703250323120) = box30493_0_gram102_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0xb31031b5b375b194b563b9537592b0729532b481b4808160812092b6b375917561758265b194b563b95397538653b2539253b153759284929532405186b0b480b8607160316021507620421092b676b563b5b37591758073b563b9539753865392532153b07263526052873295327532703250323120 box30493_0_gram102_run0_eq (box30493_0_gram102_run32_eq)

def box30493_0_gram102 : Tree 12 := .close 59 0xb31031b5b375b194b563b9537592b0729532b481b4808160812092b6b375917561758265b194b563b95397538653b2539253b153759284929532405186b0b480b8607160316021507620421092b676b563b5b37591758073b563b9539753865392532153b07263526052873295327532703250323120
private theorem box30493_0_gram102_checked : box30493_0_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram101_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram102_run (by decide +kernel)

private def box30493_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram101_right.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4b4807160a17676b56185b853b15384926052a761405186b0a6808160716081204210b375a08380735073b5638653765342532153b0726352605287327532703250323120))).map Grid.toRows)
private def box30493_0_gram103_run0 : Option (Grid 12) := box30493_0_gram103_run0Rows.map Grid.ofRows
private theorem box30493_0_gram103_run0_eq : (box30493_0_gram101_right.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4b4807160a17676b56185b853b15384926052a761405186b0a6808160716081204210b375a08380735073b5638653765342532153b0726352605287327532703250323120)) = box30493_0_gram103_run0 := by decide +kernel

private def box30493_0_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram103_run0.bind (run row30493Orientation.signs 7 0x321021b771b531b5b1a4b4807160))).map Grid.toRows)
private def box30493_0_gram103_run32 : Option (Grid 12) := box30493_0_gram103_run32Rows.map Grid.ofRows
private theorem box30493_0_gram103_run32_eq : (box30493_0_gram103_run0.bind (run row30493Orientation.signs 7 0x321021b771b531b5b1a4b4807160)) = box30493_0_gram103_run32 := by decide +kernel

private theorem box30493_0_gram103_run : box30493_0_gram101_right.bind (run row30493Orientation.signs 39 0x321021b771b531b5b1a4b4807160a17676b56185b853b15384926052a761405186b0a6808160716081204210b375a08380735073b5638653765342532153b0726352605287327532703250323120) = box30493_0_gram103_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x321021b771b531b5b1a4b4807160a17676b56185b853b15384926052a761405186b0a6808160716081204210b375a08380735073b5638653765342532153b0726352605287327532703250323120 box30493_0_gram103_run0_eq (box30493_0_gram103_run32_eq)

def box30493_0_gram103 : Tree 12 := .close 39 0x321021b771b531b5b1a4b4807160a17676b56185b853b15384926052a761405186b0a6808160716081204210b375a08380735073b5638653765342532153b0726352605287327532703250323120
private theorem box30493_0_gram103_checked : box30493_0_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram101_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram103_run (by decide +kernel)

def box30493_0_gram101 : Tree 12 := .split 27 0xb375a7b3b563b253849271602160421063b5b563215340513120a3b87120b3759563b853985387537653425321536352605275325032 2 3 (96974383498957) box30493_0_gram102 box30493_0_gram103
private theorem box30493_0_gram101_checked : box30493_0_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram93_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram101_run box30493_0_gram101_left_eq box30493_0_gram101_right_eq box30493_0_gram102_checked box30493_0_gram103_checked

def box30493_0_gram93 : Tree 12 := .split 10 0x8732872080738720807387208073879298327032 3 5 (-37428308195352) box30493_0_gram94 box30493_0_gram101
private theorem box30493_0_gram93_checked : box30493_0_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram93_run box30493_0_gram93_left_eq box30493_0_gram93_right_eq box30493_0_gram94_checked box30493_0_gram101_checked

def box30493_0_gram85 : Tree 12 := .split 2 0xb3755073 2 3 (85065168438236) box30493_0_gram86 box30493_0_gram93
theorem box30493_0_gram85_checked : box30493_0_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram45_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram85_run box30493_0_gram85_left_eq box30493_0_gram85_right_eq box30493_0_gram86_checked box30493_0_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
