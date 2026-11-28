module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram466_run : box27686_8_gram465_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram465_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram465_left

private def box27686_8_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram465_left 0 0 3 7 (36761313329966) false).map Grid.toRows)
private def box27686_8_gram466_left : Option (Grid 12) := box27686_8_gram466_leftRows.map Grid.ofRows
private theorem box27686_8_gram466_left_eq : splitChild? row27686Orientation.signs box27686_8_gram465_left 0 0 3 7 (36761313329966) false = box27686_8_gram466_left := by decide +kernel

private def box27686_8_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram465_left 0 0 3 7 (36761313329966) true).map Grid.toRows)
private def box27686_8_gram466_right : Option (Grid 12) := box27686_8_gram466_rightRows.map Grid.ofRows
private theorem box27686_8_gram466_right_eq : splitChild? row27686Orientation.signs box27686_8_gram465_left 0 0 3 7 (36761313329966) true = box27686_8_gram466_right := by decide +kernel

private def box27686_8_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram466_left.bind (run row27686Orientation.signs 18 0x21738073213032102173213032108273217321303210217387a1321081732173703287a1))).map Grid.toRows)
private def box27686_8_gram467_run0 : Option (Grid 12) := box27686_8_gram467_run0Rows.map Grid.ofRows
private theorem box27686_8_gram467_run0_eq : (box27686_8_gram466_left.bind (run row27686Orientation.signs 18 0x21738073213032102173213032108273217321303210217387a1321081732173703287a1)) = box27686_8_gram467_run0 := by decide +kernel

private theorem box27686_8_gram467_run : box27686_8_gram466_left.bind (run row27686Orientation.signs 18 0x21738073213032102173213032108273217321303210217387a1321081732173703287a1) = box27686_8_gram467_run0 :=
  box27686_8_gram467_run0_eq

private def box27686_8_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram467_run0 0 0 1 7 (-41348115526886) false).map Grid.toRows)
private def box27686_8_gram467_left : Option (Grid 12) := box27686_8_gram467_leftRows.map Grid.ofRows
private theorem box27686_8_gram467_left_eq : splitChild? row27686Orientation.signs box27686_8_gram467_run0 0 0 1 7 (-41348115526886) false = box27686_8_gram467_left := by decide +kernel

private def box27686_8_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram467_run0 0 0 1 7 (-41348115526886) true).map Grid.toRows)
private def box27686_8_gram467_right : Option (Grid 12) := box27686_8_gram467_rightRows.map Grid.ofRows
private theorem box27686_8_gram467_right_eq : splitChild? row27686Orientation.signs box27686_8_gram467_run0 0 0 1 7 (-41348115526886) true = box27686_8_gram467_right := by decide +kernel

private def box27686_8_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram467_left.bind (run row27686Orientation.signs 32 0x917491737391978198719731819091809810719480949084987491749783807387a140818471974184909180981084a79174978381738073703287a1a4718471703198303210))).map Grid.toRows)
private def box27686_8_gram468_run0 : Option (Grid 12) := box27686_8_gram468_run0Rows.map Grid.ofRows
private theorem box27686_8_gram468_run0_eq : (box27686_8_gram467_left.bind (run row27686Orientation.signs 32 0x917491737391978198719731819091809810719480949084987491749783807387a140818471974184909180981084a79174978381738073703287a1a4718471703198303210)) = box27686_8_gram468_run0 := by decide +kernel

private def box27686_8_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram468_run0.bind (run row27686Orientation.signs 3 0x917491737391))).map Grid.toRows)
private def box27686_8_gram468_run32 : Option (Grid 12) := box27686_8_gram468_run32Rows.map Grid.ofRows
private theorem box27686_8_gram468_run32_eq : (box27686_8_gram468_run0.bind (run row27686Orientation.signs 3 0x917491737391)) = box27686_8_gram468_run32 := by decide +kernel

private theorem box27686_8_gram468_run : box27686_8_gram467_left.bind (run row27686Orientation.signs 35 0x917491737391978198719731819091809810719480949084987491749783807387a140818471974184909180981084a79174978381738073703287a1a4718471703198303210) = box27686_8_gram468_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x917491737391978198719731819091809810719480949084987491749783807387a140818471974184909180981084a79174978381738073703287a1a4718471703198303210 box27686_8_gram468_run0_eq (box27686_8_gram468_run32_eq)

def box27686_8_gram468 : Tree 12 := .close 35 0x917491737391978198719731819091809810719480949084987491749783807387a140818471974184909180981084a79174978381738073703287a1a4718471703198303210
private theorem box27686_8_gram468_checked : box27686_8_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram468_run (by decide +kernel)

private def box27686_8_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram467_right.bind (run row27686Orientation.signs 32 0xb983b36298103210b398b2976387b786b794917497838673217380736372b7627632713292317321632191802130981032109174978321736182637298327132803287a1827192318621732191809830923021303210817321738073703287a13271703121303210))).map Grid.toRows)
private def box27686_8_gram469_run0 : Option (Grid 12) := box27686_8_gram469_run0Rows.map Grid.ofRows
private theorem box27686_8_gram469_run0_eq : (box27686_8_gram467_right.bind (run row27686Orientation.signs 32 0xb983b36298103210b398b2976387b786b794917497838673217380736372b7627632713292317321632191802130981032109174978321736182637298327132803287a1827192318621732191809830923021303210817321738073703287a13271703121303210)) = box27686_8_gram469_run0 := by decide +kernel

private def box27686_8_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram469_run0.bind (run row27686Orientation.signs 20 0xb983b36298103210b398b2976387b786b794917497838673217380736372b7627632713292317321))).map Grid.toRows)
private def box27686_8_gram469_run32 : Option (Grid 12) := box27686_8_gram469_run32Rows.map Grid.ofRows
private theorem box27686_8_gram469_run32_eq : (box27686_8_gram469_run0.bind (run row27686Orientation.signs 20 0xb983b36298103210b398b2976387b786b794917497838673217380736372b7627632713292317321)) = box27686_8_gram469_run32 := by decide +kernel

private theorem box27686_8_gram469_run : box27686_8_gram467_right.bind (run row27686Orientation.signs 52 0xb983b36298103210b398b2976387b786b794917497838673217380736372b7627632713292317321632191802130981032109174978321736182637298327132803287a1827192318621732191809830923021303210817321738073703287a13271703121303210) = box27686_8_gram469_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb983b36298103210b398b2976387b786b794917497838673217380736372b7627632713292317321632191802130981032109174978321736182637298327132803287a1827192318621732191809830923021303210817321738073703287a13271703121303210 box27686_8_gram469_run0_eq (box27686_8_gram469_run32_eq)

def box27686_8_gram469 : Tree 12 := .close 52 0xb983b36298103210b398b2976387b786b794917497838673217380736372b7627632713292317321632191802130981032109174978321736182637298327132803287a1827192318621732191809830923021303210817321738073703287a13271703121303210
private theorem box27686_8_gram469_checked : box27686_8_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram467_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram469_run (by decide +kernel)

def box27686_8_gram467 : Tree 12 := .split 18 0x21738073213032102173213032108273217321303210217387a1321081732173703287a1 1 7 (-41348115526886) box27686_8_gram468 box27686_8_gram469
private theorem box27686_8_gram467_checked : box27686_8_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram466_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram467_run box27686_8_gram467_left_eq box27686_8_gram467_right_eq box27686_8_gram468_checked box27686_8_gram469_checked

private def box27686_8_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram466_right.bind (run row27686Orientation.signs 6 0x81738073703287a132707031))).map Grid.toRows)
private def box27686_8_gram470_run0 : Option (Grid 12) := box27686_8_gram470_run0Rows.map Grid.ofRows
private theorem box27686_8_gram470_run0_eq : (box27686_8_gram466_right.bind (run row27686Orientation.signs 6 0x81738073703287a132707031)) = box27686_8_gram470_run0 := by decide +kernel

private theorem box27686_8_gram470_run : box27686_8_gram466_right.bind (run row27686Orientation.signs 6 0x81738073703287a132707031) = box27686_8_gram470_run0 :=
  box27686_8_gram470_run0_eq

private def box27686_8_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram470_run0 0 0 1 7 (-41348115526886) false).map Grid.toRows)
private def box27686_8_gram470_left : Option (Grid 12) := box27686_8_gram470_leftRows.map Grid.ofRows
private theorem box27686_8_gram470_left_eq : splitChild? row27686Orientation.signs box27686_8_gram470_run0 0 0 1 7 (-41348115526886) false = box27686_8_gram470_left := by decide +kernel

private def box27686_8_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram470_run0 0 0 1 7 (-41348115526886) true).map Grid.toRows)
private def box27686_8_gram470_right : Option (Grid 12) := box27686_8_gram470_rightRows.map Grid.ofRows
private theorem box27686_8_gram470_right_eq : splitChild? row27686Orientation.signs box27686_8_gram470_run0 0 0 1 7 (-41348115526886) true = box27686_8_gram470_right := by decide +kernel

private def box27686_8_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram470_left.bind (run row27686Orientation.signs 32 0x9187718491748174978387a18741973184908190981080947184917481749783807387a1408198718471974184909180981084a7917497838173807387a1a471847170319830))).map Grid.toRows)
private def box27686_8_gram471_run0 : Option (Grid 12) := box27686_8_gram471_run0Rows.map Grid.ofRows
private theorem box27686_8_gram471_run0_eq : (box27686_8_gram470_left.bind (run row27686Orientation.signs 32 0x9187718491748174978387a18741973184908190981080947184917481749783807387a1408198718471974184909180981084a7917497838173807387a1a471847170319830)) = box27686_8_gram471_run0 := by decide +kernel

private def box27686_8_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram471_run0.bind (run row27686Orientation.signs 3 0x918771849174))).map Grid.toRows)
private def box27686_8_gram471_run32 : Option (Grid 12) := box27686_8_gram471_run32Rows.map Grid.ofRows
private theorem box27686_8_gram471_run32_eq : (box27686_8_gram471_run0.bind (run row27686Orientation.signs 3 0x918771849174)) = box27686_8_gram471_run32 := by decide +kernel

private theorem box27686_8_gram471_run : box27686_8_gram470_left.bind (run row27686Orientation.signs 35 0x9187718491748174978387a18741973184908190981080947184917481749783807387a1408198718471974184909180981084a7917497838173807387a1a471847170319830) = box27686_8_gram471_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9187718491748174978387a18741973184908190981080947184917481749783807387a1408198718471974184909180981084a7917497838173807387a1a471847170319830 box27686_8_gram471_run0_eq (box27686_8_gram471_run32_eq)

def box27686_8_gram471 : Tree 12 := .close 35 0x9187718491748174978387a18741973184908190981080947184917481749783807387a1408198718471974184909180981084a7917497838173807387a1a471847170319830
private theorem box27686_8_gram471_checked : box27686_8_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram470_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram471_run (by decide +kernel)

private def box27686_8_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram470_right.bind (run row27686Orientation.signs 15 0x63727032213032102173213032108173217387a121303210817321738471))).map Grid.toRows)
private def box27686_8_gram472_run0 : Option (Grid 12) := box27686_8_gram472_run0Rows.map Grid.ofRows
private theorem box27686_8_gram472_run0_eq : (box27686_8_gram470_right.bind (run row27686Orientation.signs 15 0x63727032213032102173213032108173217387a121303210817321738471)) = box27686_8_gram472_run0 := by decide +kernel

private theorem box27686_8_gram472_run : box27686_8_gram470_right.bind (run row27686Orientation.signs 15 0x63727032213032102173213032108173217387a121303210817321738471) = box27686_8_gram472_run0 :=
  box27686_8_gram472_run0_eq

private def box27686_8_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram472_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram472_left : Option (Grid 12) := box27686_8_gram472_leftRows.map Grid.ofRows
private theorem box27686_8_gram472_left_eq : splitChild? row27686Orientation.signs box27686_8_gram472_run0 0 0 1 10 (41348115526885) false = box27686_8_gram472_left := by decide +kernel

private def box27686_8_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram472_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram472_right : Option (Grid 12) := box27686_8_gram472_rightRows.map Grid.ofRows
private theorem box27686_8_gram472_right_eq : splitChild? row27686Orientation.signs box27686_8_gram472_run0 0 0 1 10 (41348115526885) true = box27686_8_gram472_right := by decide +kernel

private def box27686_8_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram472_left.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686737632b7816387b794b184978386737632637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471))).map Grid.toRows)
private def box27686_8_gram473_run0 : Option (Grid 12) := box27686_8_gram473_run0Rows.map Grid.ofRows
private theorem box27686_8_gram473_run0_eq : (box27686_8_gram472_left.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686737632b7816387b794b184978386737632637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471)) = box27686_8_gram473_run0 := by decide +kernel

private def box27686_8_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram473_run0.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_8_gram473_run32 : Option (Grid 12) := box27686_8_gram473_run32Rows.map Grid.ofRows
private theorem box27686_8_gram473_run32_eq : (box27686_8_gram473_run0.bind (run row27686Orientation.signs 1 0x3210)) = box27686_8_gram473_run32 := by decide +kernel

private theorem box27686_8_gram473_run : box27686_8_gram472_left.bind (run row27686Orientation.signs 33 0x32103287218782b6b27686737632b7816387b794b184978386737632637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471) = box27686_8_gram473_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x32103287218782b6b27686737632b7816387b794b184978386737632637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471 box27686_8_gram473_run0_eq (box27686_8_gram473_run32_eq)

def box27686_8_gram473 : Tree 12 := .close 33 0x32103287218782b6b27686737632b7816387b794b184978386737632637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471
private theorem box27686_8_gram473_checked : box27686_8_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram473_run (by decide +kernel)

private def box27686_8_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram472_right.bind (run row27686Orientation.signs 2 0x765375a1))).map Grid.toRows)
private def box27686_8_gram474_run0 : Option (Grid 12) := box27686_8_gram474_run0Rows.map Grid.ofRows
private theorem box27686_8_gram474_run0_eq : (box27686_8_gram472_right.bind (run row27686Orientation.signs 2 0x765375a1)) = box27686_8_gram474_run0 := by decide +kernel

private theorem box27686_8_gram474_run : box27686_8_gram472_right.bind (run row27686Orientation.signs 2 0x765375a1) = box27686_8_gram474_run0 :=
  box27686_8_gram474_run0_eq

private def box27686_8_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram474_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram474_left : Option (Grid 12) := box27686_8_gram474_leftRows.map Grid.ofRows
private theorem box27686_8_gram474_left_eq : splitChild? row27686Orientation.signs box27686_8_gram474_run0 0 0 3 7 (48810529857805) false = box27686_8_gram474_left := by decide +kernel

private def box27686_8_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram474_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram474_right : Option (Grid 12) := box27686_8_gram474_rightRows.map Grid.ofRows
private theorem box27686_8_gram474_right_eq : splitChild? row27686Orientation.signs box27686_8_gram474_run0 0 0 3 7 (48810529857805) true = box27686_8_gram474_right := by decide +kernel

private def box27686_8_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram474_left.bind (run row27686Orientation.signs 32 0x6251618752862186617586736182635261527632321063a8a68582735273a653635287a185a186218670213032108573827352738173217380737653637260727032a37153717031))).map Grid.toRows)
private def box27686_8_gram475_run0 : Option (Grid 12) := box27686_8_gram475_run0Rows.map Grid.ofRows
private theorem box27686_8_gram475_run0_eq : (box27686_8_gram474_left.bind (run row27686Orientation.signs 32 0x6251618752862186617586736182635261527632321063a8a68582735273a653635287a185a186218670213032108573827352738173217380737653637260727032a37153717031)) = box27686_8_gram475_run0 := by decide +kernel

private def box27686_8_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram475_run0.bind (run row27686Orientation.signs 4 0x6251618752862186))).map Grid.toRows)
private def box27686_8_gram475_run32 : Option (Grid 12) := box27686_8_gram475_run32Rows.map Grid.ofRows
private theorem box27686_8_gram475_run32_eq : (box27686_8_gram475_run0.bind (run row27686Orientation.signs 4 0x6251618752862186)) = box27686_8_gram475_run32 := by decide +kernel

private theorem box27686_8_gram475_run : box27686_8_gram474_left.bind (run row27686Orientation.signs 36 0x6251618752862186617586736182635261527632321063a8a68582735273a653635287a185a186218670213032108573827352738173217380737653637260727032a37153717031) = box27686_8_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x6251618752862186617586736182635261527632321063a8a68582735273a653635287a185a186218670213032108573827352738173217380737653637260727032a37153717031 box27686_8_gram475_run0_eq (box27686_8_gram475_run32_eq)

def box27686_8_gram475 : Tree 12 := .close 36 0x6251618752862186617586736182635261527632321063a8a68582735273a653635287a185a186218670213032108573827352738173217380737653637260727032a37153717031
private theorem box27686_8_gram475_checked : box27686_8_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram475_run (by decide +kernel)

private def box27686_8_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram474_right.bind (run row27686Orientation.signs 23 0x917497839173987191749783987191749783917386729871917497838273983032107653637287a1817321738073))).map Grid.toRows)
private def box27686_8_gram476_run0 : Option (Grid 12) := box27686_8_gram476_run0Rows.map Grid.ofRows
private theorem box27686_8_gram476_run0_eq : (box27686_8_gram474_right.bind (run row27686Orientation.signs 23 0x917497839173987191749783987191749783917386729871917497838273983032107653637287a1817321738073)) = box27686_8_gram476_run0 := by decide +kernel

private theorem box27686_8_gram476_run : box27686_8_gram474_right.bind (run row27686Orientation.signs 23 0x917497839173987191749783987191749783917386729871917497838273983032107653637287a1817321738073) = box27686_8_gram476_run0 :=
  box27686_8_gram476_run0_eq

private def box27686_8_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram476_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram476_left : Option (Grid 12) := box27686_8_gram476_leftRows.map Grid.ofRows
private theorem box27686_8_gram476_left_eq : splitChild? row27686Orientation.signs box27686_8_gram476_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram476_left := by decide +kernel

private def box27686_8_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram476_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram476_right : Option (Grid 12) := box27686_8_gram476_rightRows.map Grid.ofRows
private theorem box27686_8_gram476_right_eq : splitChild? row27686Orientation.signs box27686_8_gram476_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram476_right := by decide +kernel

private def box27686_8_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram476_left.bind (run row27686Orientation.signs 32 0x98b696a586739573a6536352763287a18791a981a97198719571a37163715371973161a5a6857194917497838573527391738173765387a175a19871857153719741))).map Grid.toRows)
private def box27686_8_gram477_run0 : Option (Grid 12) := box27686_8_gram477_run0Rows.map Grid.ofRows
private theorem box27686_8_gram477_run0_eq : (box27686_8_gram476_left.bind (run row27686Orientation.signs 32 0x98b696a586739573a6536352763287a18791a981a97198719571a37163715371973161a5a6857194917497838573527391738173765387a175a19871857153719741)) = box27686_8_gram477_run0 := by decide +kernel

private def box27686_8_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram477_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_8_gram477_run32 : Option (Grid 12) := box27686_8_gram477_run32Rows.map Grid.ofRows
private theorem box27686_8_gram477_run32_eq : (box27686_8_gram477_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_8_gram477_run32 := by decide +kernel

private theorem box27686_8_gram477_run : box27686_8_gram476_left.bind (run row27686Orientation.signs 33 0x98b696a586739573a6536352763287a18791a981a97198719571a37163715371973161a5a6857194917497838573527391738173765387a175a19871857153719741) = box27686_8_gram477_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b696a586739573a6536352763287a18791a981a97198719571a37163715371973161a5a6857194917497838573527391738173765387a175a19871857153719741 box27686_8_gram477_run0_eq (box27686_8_gram477_run32_eq)

def box27686_8_gram477 : Tree 12 := .close 33 0x98b696a586739573a6536352763287a18791a981a97198719571a37163715371973161a5a6857194917497838573527391738173765387a175a19871857153719741
private theorem box27686_8_gram477_checked : box27686_8_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram477_run (by decide +kernel)

private def box27686_8_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram476_right.bind (run row27686Orientation.signs 27 0x87538562753286717621528686a58265857382735273a65361826352615287a18571537186212130321052738173217375a1a3715371))).map Grid.toRows)
private def box27686_8_gram478_run0 : Option (Grid 12) := box27686_8_gram478_run0Rows.map Grid.ofRows
private theorem box27686_8_gram478_run0_eq : (box27686_8_gram476_right.bind (run row27686Orientation.signs 27 0x87538562753286717621528686a58265857382735273a65361826352615287a18571537186212130321052738173217375a1a3715371)) = box27686_8_gram478_run0 := by decide +kernel

private theorem box27686_8_gram478_run : box27686_8_gram476_right.bind (run row27686Orientation.signs 27 0x87538562753286717621528686a58265857382735273a65361826352615287a18571537186212130321052738173217375a1a3715371) = box27686_8_gram478_run0 :=
  box27686_8_gram478_run0_eq

def box27686_8_gram478 : Tree 12 := .close 27 0x87538562753286717621528686a58265857382735273a65361826352615287a18571537186212130321052738173217375a1a3715371
private theorem box27686_8_gram478_checked : box27686_8_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram478_run (by decide +kernel)

def box27686_8_gram476 : Tree 12 := .split 23 0x917497839173987191749783987191749783917386729871917497838273983032107653637287a1817321738073 1 7 (-29626527727398) box27686_8_gram477 box27686_8_gram478
private theorem box27686_8_gram476_checked : box27686_8_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram474_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram476_run box27686_8_gram476_left_eq box27686_8_gram476_right_eq box27686_8_gram477_checked box27686_8_gram478_checked

def box27686_8_gram474 : Tree 12 := .split 2 0x765375a1 3 7 (48810529857805) box27686_8_gram475 box27686_8_gram476
private theorem box27686_8_gram474_checked : box27686_8_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram474_run box27686_8_gram474_left_eq box27686_8_gram474_right_eq box27686_8_gram475_checked box27686_8_gram476_checked

def box27686_8_gram472 : Tree 12 := .split 15 0x63727032213032102173213032108173217387a121303210817321738471 1 10 (41348115526885) box27686_8_gram473 box27686_8_gram474
private theorem box27686_8_gram472_checked : box27686_8_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram472_run box27686_8_gram472_left_eq box27686_8_gram472_right_eq box27686_8_gram473_checked box27686_8_gram474_checked

def box27686_8_gram470 : Tree 12 := .split 6 0x81738073703287a132707031 1 7 (-41348115526886) box27686_8_gram471 box27686_8_gram472
private theorem box27686_8_gram470_checked : box27686_8_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram466_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram470_run box27686_8_gram470_left_eq box27686_8_gram470_right_eq box27686_8_gram471_checked box27686_8_gram472_checked

def box27686_8_gram466 : Tree 12 := .split 0 0x0 3 7 (36761313329966) box27686_8_gram467 box27686_8_gram470
theorem box27686_8_gram466_checked : box27686_8_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram465_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram466_run box27686_8_gram466_left_eq box27686_8_gram466_right_eq box27686_8_gram467_checked box27686_8_gram470_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
