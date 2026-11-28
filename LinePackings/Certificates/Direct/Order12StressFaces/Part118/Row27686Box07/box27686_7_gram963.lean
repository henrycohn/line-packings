module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram962_left.bind (run row27686Orientation.signs 12 0x7183817387a17381817387a173817183817387a1718387a1))).map Grid.toRows)
private def box27686_7_gram963_run0 : Option (Grid 12) := box27686_7_gram963_run0Rows.map Grid.ofRows
private theorem box27686_7_gram963_run0_eq : (box27686_7_gram962_left.bind (run row27686Orientation.signs 12 0x7183817387a17381817387a173817183817387a1718387a1)) = box27686_7_gram963_run0 := by decide +kernel

private theorem box27686_7_gram963_run : box27686_7_gram962_left.bind (run row27686Orientation.signs 12 0x7183817387a17381817387a173817183817387a1718387a1) = box27686_7_gram963_run0 :=
  box27686_7_gram963_run0_eq

private def box27686_7_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram963_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram963_left : Option (Grid 12) := box27686_7_gram963_leftRows.map Grid.ofRows
private theorem box27686_7_gram963_left_eq : splitChild? row27686Orientation.signs box27686_7_gram963_run0 0 0 1 10 (40853768433245) false = box27686_7_gram963_left := by decide +kernel

private def box27686_7_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram963_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram963_right : Option (Grid 12) := box27686_7_gram963_rightRows.map Grid.ofRows
private theorem box27686_7_gram963_right_eq : splitChild? row27686Orientation.signs box27686_7_gram963_run0 0 0 1 10 (40853768433245) true = box27686_7_gram963_right := by decide +kernel

private def box27686_7_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram963_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a764a5b193b783b1839183718381738073607287a175a1738170819871a47154717651973187318031b3a8a38761a5718381738073914387a175a1738143718731))).map Grid.toRows)
private def box27686_7_gram964_run0 : Option (Grid 12) := box27686_7_gram964_run0Rows.map Grid.ofRows
private theorem box27686_7_gram964_run0_eq : (box27686_7_gram963_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a764a5b193b783b1839183718381738073607287a175a1738170819871a47154717651973187318031b3a8a38761a5718381738073914387a175a1738143718731)) = box27686_7_gram964_run0 := by decide +kernel

private def box27686_7_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram964_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7))).map Grid.toRows)
private def box27686_7_gram964_run32 : Option (Grid 12) := box27686_7_gram964_run32Rows.map Grid.ofRows
private theorem box27686_7_gram964_run32_eq : (box27686_7_gram964_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7)) = box27686_7_gram964_run32 := by decide +kernel

private def box27686_7_gram964_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram964_run32.bind (run row27686Orientation.signs 8 0x32103287218782b67183217387a1b2a1))).map Grid.toRows)
private def box27686_7_gram964_run64 : Option (Grid 12) := box27686_7_gram964_run64Rows.map Grid.ofRows
private theorem box27686_7_gram964_run64_eq : (box27686_7_gram964_run32.bind (run row27686Orientation.signs 8 0x32103287218782b67183217387a1b2a1)) = box27686_7_gram964_run64 := by decide +kernel

private theorem box27686_7_gram964_run : box27686_7_gram963_left.bind (run row27686Orientation.signs 72 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a764a5b193b783b1839183718381738073607287a175a1738170819871a47154717651973187318031b3a8a38761a5718381738073914387a175a1738143718731) = box27686_7_gram964_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a764a5b193b783b1839183718381738073607287a175a1738170819871a47154717651973187318031b3a8a38761a5718381738073914387a175a1738143718731 box27686_7_gram964_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a7 box27686_7_gram964_run32_eq (box27686_7_gram964_run64_eq))

def box27686_7_gram964 : Tree 12 := .close 72 0x32103287218782b67183217387a1b2a1ba817381ba71a2718731b18032708640b098b19791837183b083817321736072b06287a1b78173817081408176519831973187319031803184909780327084a764a5b193b783b1839183718381738073607287a175a1738170819871a47154717651973187318031b3a8a38761a5718381738073914387a175a1738143718731
private theorem box27686_7_gram964_checked : box27686_7_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram963_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram964_run (by decide +kernel)

private def box27686_7_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram963_right.bind (run row27686Orientation.signs 3 0xa387718387a1))).map Grid.toRows)
private def box27686_7_gram965_run0 : Option (Grid 12) := box27686_7_gram965_run0Rows.map Grid.ofRows
private theorem box27686_7_gram965_run0_eq : (box27686_7_gram963_right.bind (run row27686Orientation.signs 3 0xa387718387a1)) = box27686_7_gram965_run0 := by decide +kernel

private theorem box27686_7_gram965_run : box27686_7_gram963_right.bind (run row27686Orientation.signs 3 0xa387718387a1) = box27686_7_gram965_run0 :=
  box27686_7_gram965_run0_eq

private def box27686_7_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram965_run0 0 0 3 7 (130216916738000) false).map Grid.toRows)
private def box27686_7_gram965_left : Option (Grid 12) := box27686_7_gram965_leftRows.map Grid.ofRows
private theorem box27686_7_gram965_left_eq : splitChild? row27686Orientation.signs box27686_7_gram965_run0 0 0 3 7 (130216916738000) false = box27686_7_gram965_left := by decide +kernel

private def box27686_7_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram965_run0 0 0 3 7 (130216916738000) true).map Grid.toRows)
private def box27686_7_gram965_right : Option (Grid 12) := box27686_7_gram965_rightRows.map Grid.ofRows
private theorem box27686_7_gram965_right_eq : splitChild? row27686Orientation.signs box27686_7_gram965_run0 0 0 3 7 (130216916738000) true = box27686_7_gram965_right := by decide +kernel

private def box27686_7_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram965_left.bind (run row27686Orientation.signs 20 0xb180b398b09898319031b0a8b783918384739273a08198718031978091808173a073807397317031))).map Grid.toRows)
private def box27686_7_gram966_run0 : Option (Grid 12) := box27686_7_gram966_run0Rows.map Grid.ofRows
private theorem box27686_7_gram966_run0_eq : (box27686_7_gram965_left.bind (run row27686Orientation.signs 20 0xb180b398b09898319031b0a8b783918384739273a08198718031978091808173a073807397317031)) = box27686_7_gram966_run0 := by decide +kernel

private theorem box27686_7_gram966_run : box27686_7_gram965_left.bind (run row27686Orientation.signs 20 0xb180b398b09898319031b0a8b783918384739273a08198718031978091808173a073807397317031) = box27686_7_gram966_run0 :=
  box27686_7_gram966_run0_eq

private def box27686_7_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram966_run0 0 0 1 7 (-30997729653830) false).map Grid.toRows)
private def box27686_7_gram966_left : Option (Grid 12) := box27686_7_gram966_leftRows.map Grid.ofRows
private theorem box27686_7_gram966_left_eq : splitChild? row27686Orientation.signs box27686_7_gram966_run0 0 0 1 7 (-30997729653830) false = box27686_7_gram966_left := by decide +kernel

private def box27686_7_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram966_run0 0 0 1 7 (-30997729653830) true).map Grid.toRows)
private def box27686_7_gram966_right : Option (Grid 12) := box27686_7_gram966_rightRows.map Grid.ofRows
private theorem box27686_7_gram966_right_eq : splitChild? row27686Orientation.signs box27686_7_gram966_run0 0 0 1 7 (-30997729653830) true = box27686_7_gram966_right := by decide +kernel

private def box27686_7_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram966_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490))).map Grid.toRows)
private def box27686_7_gram967_run0 : Option (Grid 12) := box27686_7_gram967_run0Rows.map Grid.ofRows
private theorem box27686_7_gram967_run0_eq : (box27686_7_gram966_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490)) = box27686_7_gram967_run0 := by decide +kernel

private theorem box27686_7_gram967_run : box27686_7_gram966_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490) = box27686_7_gram967_run0 :=
  box27686_7_gram967_run0_eq

def box27686_7_gram967 : Tree 12 := .close 5 0x8174817384a1a4718490
private theorem box27686_7_gram967_checked : box27686_7_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram966_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram967_run (by decide +kernel)

private def box27686_7_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram966_right.bind (run row27686Orientation.signs 18 0x607264724273217340818571765184904390327075a184a17081a4716371437187317031))).map Grid.toRows)
private def box27686_7_gram968_run0 : Option (Grid 12) := box27686_7_gram968_run0Rows.map Grid.ofRows
private theorem box27686_7_gram968_run0_eq : (box27686_7_gram966_right.bind (run row27686Orientation.signs 18 0x607264724273217340818571765184904390327075a184a17081a4716371437187317031)) = box27686_7_gram968_run0 := by decide +kernel

private theorem box27686_7_gram968_run : box27686_7_gram966_right.bind (run row27686Orientation.signs 18 0x607264724273217340818571765184904390327075a184a17081a4716371437187317031) = box27686_7_gram968_run0 :=
  box27686_7_gram968_run0_eq

private def box27686_7_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram968_run0 0 0 1 10 (52597472599888) false).map Grid.toRows)
private def box27686_7_gram968_left : Option (Grid 12) := box27686_7_gram968_leftRows.map Grid.ofRows
private theorem box27686_7_gram968_left_eq : splitChild? row27686Orientation.signs box27686_7_gram968_run0 0 0 1 10 (52597472599888) false = box27686_7_gram968_left := by decide +kernel

private def box27686_7_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram968_run0 0 0 1 10 (52597472599888) true).map Grid.toRows)
private def box27686_7_gram968_right : Option (Grid 12) := box27686_7_gram968_rightRows.map Grid.ofRows
private theorem box27686_7_gram968_right_eq : splitChild? row27686Orientation.signs box27686_7_gram968_run0 0 0 1 10 (52597472599888) true = box27686_7_gram968_right := by decide +kernel

private def box27686_7_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram968_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a081a971983197319031803197808640a387b193a98391838173807376536453b06287a175a184a154a1a471a2716320))).map Grid.toRows)
private def box27686_7_gram969_run0 : Option (Grid 12) := box27686_7_gram969_run0Rows.map Grid.ofRows
private theorem box27686_7_gram969_run0_eq : (box27686_7_gram968_left.bind (run row27686Orientation.signs 32 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a081a971983197319031803197808640a387b193a98391838173807376536453b06287a175a184a154a1a471a2716320)) = box27686_7_gram969_run0 := by decide +kernel

private def box27686_7_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram969_run0.bind (run row27686Orientation.signs 16 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685))).map Grid.toRows)
private def box27686_7_gram969_run32 : Option (Grid 12) := box27686_7_gram969_run32Rows.map Grid.ofRows
private theorem box27686_7_gram969_run32_eq : (box27686_7_gram969_run0.bind (run row27686Orientation.signs 16 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685)) = box27686_7_gram969_run32 := by decide +kernel

private theorem box27686_7_gram969_run : box27686_7_gram968_left.bind (run row27686Orientation.signs 48 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a081a971983197319031803197808640a387b193a98391838173807376536453b06287a175a184a154a1a471a2716320) = box27686_7_gram969_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a081a971983197319031803197808640a387b193a98391838173807376536453b06287a175a184a154a1a471a2716320 box27686_7_gram969_run0_eq (box27686_7_gram969_run32_eq)

def box27686_7_gram969 : Tree 12 := .close 48 0x80b990b8b062b2a1ba81ba71a2719831803121a0b18060a996b8b098b197a685a98391838173607287a185a1b781a381a081a971983197319031803197808640a387b193a98391838173807376536453b06287a175a184a154a1a471a2716320
private theorem box27686_7_gram969_checked : box27686_7_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram968_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram969_run (by decide +kernel)

private def box27686_7_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram968_right.bind (run row27686Orientation.signs 32 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640b398b19761a5a685a983b18387a185a184a1b781a081708140816451a97154719831973190318031a387a98391838173765387a175a184a1a471a371a2716320))).map Grid.toRows)
private def box27686_7_gram970_run0 : Option (Grid 12) := box27686_7_gram970_run0Rows.map Grid.ofRows
private theorem box27686_7_gram970_run0_eq : (box27686_7_gram968_right.bind (run row27686Orientation.signs 32 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640b398b19761a5a685a983b18387a185a184a1b781a081708140816451a97154719831973190318031a387a98391838173765387a175a184a1a471a371a2716320)) = box27686_7_gram970_run0 := by decide +kernel

private def box27686_7_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram970_run0.bind (run row27686Orientation.signs 32 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640))).map Grid.toRows)
private def box27686_7_gram970_run32 : Option (Grid 12) := box27686_7_gram970_run32Rows.map Grid.ofRows
private theorem box27686_7_gram970_run32_eq : (box27686_7_gram970_run0.bind (run row27686Orientation.signs 32 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640)) = box27686_7_gram970_run32 := by decide +kernel

private def box27686_7_gram970_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram970_run32.bind (run row27686Orientation.signs 4 0x61a560727651a690))).map Grid.toRows)
private def box27686_7_gram970_run64 : Option (Grid 12) := box27686_7_gram970_run64Rows.map Grid.ofRows
private theorem box27686_7_gram970_run64_eq : (box27686_7_gram970_run32.bind (run row27686Orientation.signs 4 0x61a560727651a690)) = box27686_7_gram970_run64 := by decide +kernel

private theorem box27686_7_gram970_run : box27686_7_gram968_right.bind (run row27686Orientation.signs 68 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640b398b19761a5a685a983b18387a185a184a1b781a081708140816451a97154719831973190318031a387a98391838173765387a175a184a1a471a371a2716320) = box27686_7_gram970_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640b398b19761a5a685a983b18387a185a184a1b781a081708140816451a97154719831973190318031a387a98391838173765387a175a184a1a471a371a2716320 box27686_7_gram970_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640 box27686_7_gram970_run32_eq (box27686_7_gram970_run64_eq))

private def box27686_7_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram970_run64 0 0 3 7 (119489724119535) false).map Grid.toRows)
private def box27686_7_gram970_left : Option (Grid 12) := box27686_7_gram970_leftRows.map Grid.ofRows
private theorem box27686_7_gram970_left_eq : splitChild? row27686Orientation.signs box27686_7_gram970_run64 0 0 3 7 (119489724119535) false = box27686_7_gram970_left := by decide +kernel

private def box27686_7_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram970_run64 0 0 3 7 (119489724119535) true).map Grid.toRows)
private def box27686_7_gram970_right : Option (Grid 12) := box27686_7_gram970_rightRows.map Grid.ofRows
private theorem box27686_7_gram970_right_eq : splitChild? row27686Orientation.signs box27686_7_gram970_run64 0 0 3 7 (119489724119535) true = box27686_7_gram970_right := by decide +kernel

private def box27686_7_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram970_left.bind (run row27686Orientation.signs 32 0x87608730762086b980b996b890b860b8807396726072b06287a170819831973192a08640762060a996b8b098b297a685a9839783918385738173a073807364536072b781a37153717651703186406320))).map Grid.toRows)
private def box27686_7_gram971_run0 : Option (Grid 12) := box27686_7_gram971_run0Rows.map Grid.ofRows
private theorem box27686_7_gram971_run0_eq : (box27686_7_gram970_left.bind (run row27686Orientation.signs 32 0x87608730762086b980b996b890b860b8807396726072b06287a170819831973192a08640762060a996b8b098b297a685a9839783918385738173a073807364536072b781a37153717651703186406320)) = box27686_7_gram971_run0 := by decide +kernel

private def box27686_7_gram971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram971_run0.bind (run row27686Orientation.signs 8 0x87608730762086b980b996b890b860b8))).map Grid.toRows)
private def box27686_7_gram971_run32 : Option (Grid 12) := box27686_7_gram971_run32Rows.map Grid.ofRows
private theorem box27686_7_gram971_run32_eq : (box27686_7_gram971_run0.bind (run row27686Orientation.signs 8 0x87608730762086b980b996b890b860b8)) = box27686_7_gram971_run32 := by decide +kernel

private theorem box27686_7_gram971_run : box27686_7_gram970_left.bind (run row27686Orientation.signs 40 0x87608730762086b980b996b890b860b8807396726072b06287a170819831973192a08640762060a996b8b098b297a685a9839783918385738173a073807364536072b781a37153717651703186406320) = box27686_7_gram971_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x87608730762086b980b996b890b860b8807396726072b06287a170819831973192a08640762060a996b8b098b297a685a9839783918385738173a073807364536072b781a37153717651703186406320 box27686_7_gram971_run0_eq (box27686_7_gram971_run32_eq)

def box27686_7_gram971 : Tree 12 := .close 40 0x87608730762086b980b996b890b860b8807396726072b06287a170819831973192a08640762060a996b8b098b297a685a9839783918385738173a073807364536072b781a37153717651703186406320
private theorem box27686_7_gram971_checked : box27686_7_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram970_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram971_run (by decide +kernel)

private def box27686_7_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram970_right.bind (run row27686Orientation.signs 23 0xb072b781b281b08182718731b1802180b198b098b19782b691837183827381738073b062b7819871973187317031))).map Grid.toRows)
private def box27686_7_gram972_run0 : Option (Grid 12) := box27686_7_gram972_run0Rows.map Grid.ofRows
private theorem box27686_7_gram972_run0_eq : (box27686_7_gram970_right.bind (run row27686Orientation.signs 23 0xb072b781b281b08182718731b1802180b198b098b19782b691837183827381738073b062b7819871973187317031)) = box27686_7_gram972_run0 := by decide +kernel

private theorem box27686_7_gram972_run : box27686_7_gram970_right.bind (run row27686Orientation.signs 23 0xb072b781b281b08182718731b1802180b198b098b19782b691837183827381738073b062b7819871973187317031) = box27686_7_gram972_run0 :=
  box27686_7_gram972_run0_eq

def box27686_7_gram972 : Tree 12 := .close 23 0xb072b781b281b08182718731b1802180b198b098b19782b691837183827381738073b062b7819871973187317031
private theorem box27686_7_gram972_checked : box27686_7_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram970_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram972_run (by decide +kernel)

def box27686_7_gram970 : Tree 12 := .split 68 0x61a560727651a69060a996b861a5a69086406072765161a5a69063b996b8b297b197b7818640b19764a5b781a69096b8b197b1836072b7814081645192a084904390978032708640b398b19761a5a685a983b18387a185a184a1b781a081708140816451a97154719831973190318031a387a98391838173765387a175a184a1a471a371a2716320 3 7 (119489724119535) box27686_7_gram971 box27686_7_gram972
private theorem box27686_7_gram970_checked : box27686_7_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram968_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram970_run box27686_7_gram970_left_eq box27686_7_gram970_right_eq box27686_7_gram971_checked box27686_7_gram972_checked

def box27686_7_gram968 : Tree 12 := .split 18 0x607264724273217340818571765184904390327075a184a17081a4716371437187317031 1 10 (52597472599888) box27686_7_gram969 box27686_7_gram970
private theorem box27686_7_gram968_checked : box27686_7_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram966_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram968_run box27686_7_gram968_left_eq box27686_7_gram968_right_eq box27686_7_gram969_checked box27686_7_gram970_checked

def box27686_7_gram966 : Tree 12 := .split 20 0xb180b398b09898319031b0a8b783918384739273a08198718031978091808173a073807397317031 1 7 (-30997729653830) box27686_7_gram967 box27686_7_gram968
private theorem box27686_7_gram966_checked : box27686_7_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram965_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram966_run box27686_7_gram966_left_eq box27686_7_gram966_right_eq box27686_7_gram967_checked box27686_7_gram968_checked

private def box27686_7_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram965_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_7_gram973_run0 : Option (Grid 12) := box27686_7_gram973_run0Rows.map Grid.ofRows
private theorem box27686_7_gram973_run0_eq : (box27686_7_gram965_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_7_gram973_run0 := by decide +kernel

private theorem box27686_7_gram973_run : box27686_7_gram965_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_7_gram973_run0 :=
  box27686_7_gram973_run0_eq

def box27686_7_gram973 : Tree 12 := .close 1 0x8731
private theorem box27686_7_gram973_checked : box27686_7_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram965_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram973_run (by decide +kernel)

def box27686_7_gram965 : Tree 12 := .split 3 0xa387718387a1 3 7 (130216916738000) box27686_7_gram966 box27686_7_gram973
private theorem box27686_7_gram965_checked : box27686_7_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram963_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram965_run box27686_7_gram965_left_eq box27686_7_gram965_right_eq box27686_7_gram966_checked box27686_7_gram973_checked

def box27686_7_gram963 : Tree 12 := .split 12 0x7183817387a17381817387a173817183817387a1718387a1 1 10 (40853768433245) box27686_7_gram964 box27686_7_gram965
theorem box27686_7_gram963_checked : box27686_7_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram962_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram963_run box27686_7_gram963_left_eq box27686_7_gram963_right_eq box27686_7_gram964_checked box27686_7_gram965_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
