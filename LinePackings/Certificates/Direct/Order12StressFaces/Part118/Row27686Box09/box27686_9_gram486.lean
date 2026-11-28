module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram486_run : box27686_9_gram485_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram485_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram485_left

private def box27686_9_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram485_left 0 0 3 7 (37138344233359) false).map Grid.toRows)
private def box27686_9_gram486_left : Option (Grid 12) := box27686_9_gram486_leftRows.map Grid.ofRows
private theorem box27686_9_gram486_left_eq : splitChild? row27686Orientation.signs box27686_9_gram485_left 0 0 3 7 (37138344233359) false = box27686_9_gram486_left := by decide +kernel

private def box27686_9_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram485_left 0 0 3 7 (37138344233359) true).map Grid.toRows)
private def box27686_9_gram486_right : Option (Grid 12) := box27686_9_gram486_rightRows.map Grid.ofRows
private theorem box27686_9_gram486_right_eq : splitChild? row27686Orientation.signs box27686_9_gram485_left 0 0 3 7 (37138344233359) true = box27686_9_gram486_right := by decide +kernel

private def box27686_9_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram486_left.bind (run row27686Orientation.signs 23 0x217321303210217380732130321082732173703221303210217321303210217332108173217387a1213032102173))).map Grid.toRows)
private def box27686_9_gram487_run0 : Option (Grid 12) := box27686_9_gram487_run0Rows.map Grid.ofRows
private theorem box27686_9_gram487_run0_eq : (box27686_9_gram486_left.bind (run row27686Orientation.signs 23 0x217321303210217380732130321082732173703221303210217321303210217332108173217387a1213032102173)) = box27686_9_gram487_run0 := by decide +kernel

private theorem box27686_9_gram487_run : box27686_9_gram486_left.bind (run row27686Orientation.signs 23 0x217321303210217380732130321082732173703221303210217321303210217332108173217387a1213032102173) = box27686_9_gram487_run0 :=
  box27686_9_gram487_run0_eq

private def box27686_9_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram487_run0 0 0 1 7 (-41842886894571) false).map Grid.toRows)
private def box27686_9_gram487_left : Option (Grid 12) := box27686_9_gram487_leftRows.map Grid.ofRows
private theorem box27686_9_gram487_left_eq : splitChild? row27686Orientation.signs box27686_9_gram487_run0 0 0 1 7 (-41842886894571) false = box27686_9_gram487_left := by decide +kernel

private def box27686_9_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram487_run0 0 0 1 7 (-41842886894571) true).map Grid.toRows)
private def box27686_9_gram487_right : Option (Grid 12) := box27686_9_gram487_rightRows.map Grid.ofRows
private theorem box27686_9_gram487_right_eq : splitChild? row27686Orientation.signs box27686_9_gram487_run0 0 0 1 7 (-41842886894571) true = box27686_9_gram487_right := by decide +kernel

private def box27686_9_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram487_left.bind (run row27686Orientation.signs 32 0x81a78197a18771949174917387a18791978197318190918098107194809491749783807387a1847197419180981084a79174978381738073703287a1a4719830))).map Grid.toRows)
private def box27686_9_gram488_run0 : Option (Grid 12) := box27686_9_gram488_run0Rows.map Grid.ofRows
private theorem box27686_9_gram488_run0_eq : (box27686_9_gram487_left.bind (run row27686Orientation.signs 32 0x81a78197a18771949174917387a18791978197318190918098107194809491749783807387a1847197419180981084a79174978381738073703287a1a4719830)) = box27686_9_gram488_run0 := by decide +kernel

private theorem box27686_9_gram488_run : box27686_9_gram487_left.bind (run row27686Orientation.signs 32 0x81a78197a18771949174917387a18791978197318190918098107194809491749783807387a1847197419180981084a79174978381738073703287a1a4719830) = box27686_9_gram488_run0 :=
  box27686_9_gram488_run0_eq

def box27686_9_gram488 : Tree 12 := .close 32 0x81a78197a18771949174917387a18791978197318190918098107194809491749783807387a1847197419180981084a79174978381738073703287a1a4719830
private theorem box27686_9_gram488_checked : box27686_9_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram488_run (by decide +kernel)

private def box27686_9_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram487_right.bind (run row27686Orientation.signs 32 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a18271973192317031862173219180213061209810321091749783827381732173807376536372607298327132803287a15471827192317031732191809830923021303210817321738073703287a175a1703121303210))).map Grid.toRows)
private def box27686_9_gram489_run0 : Option (Grid 12) := box27686_9_gram489_run0Rows.map Grid.ofRows
private theorem box27686_9_gram489_run0_eq : (box27686_9_gram487_right.bind (run row27686Orientation.signs 32 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a18271973192317031862173219180213061209810321091749783827381732173807376536372607298327132803287a15471827192317031732191809830923021303210817321738073703287a175a1703121303210)) = box27686_9_gram489_run0 := by decide +kernel

private def box27686_9_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram489_run0.bind (run row27686Orientation.signs 32 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a182719731923170318621732191802130612098103210))).map Grid.toRows)
private def box27686_9_gram489_run32 : Option (Grid 12) := box27686_9_gram489_run32Rows.map Grid.ofRows
private theorem box27686_9_gram489_run32_eq : (box27686_9_gram489_run0.bind (run row27686Orientation.signs 32 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a182719731923170318621732191802130612098103210)) = box27686_9_gram489_run32 := by decide +kernel

private def box27686_9_gram489_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram489_run32.bind (run row27686Orientation.signs 19 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a18271))).map Grid.toRows)
private def box27686_9_gram489_run64 : Option (Grid 12) := box27686_9_gram489_run64Rows.map Grid.ofRows
private theorem box27686_9_gram489_run64_eq : (box27686_9_gram489_run32.bind (run row27686Orientation.signs 19 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a18271)) = box27686_9_gram489_run64 := by decide +kernel

private theorem box27686_9_gram489_run : box27686_9_gram487_right.bind (run row27686Orientation.signs 83 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a18271973192317031862173219180213061209810321091749783827381732173807376536372607298327132803287a15471827192317031732191809830923021303210817321738073703287a175a1703121303210) = box27686_9_gram489_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a18271973192317031862173219180213061209810321091749783827381732173807376536372607298327132803287a15471827192317031732191809830923021303210817321738073703287a175a1703121303210 box27686_9_gram489_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a182719731923170318621732191802130612098103210 box27686_9_gram489_run32_eq (box27686_9_gram489_run64_eq))

def box27686_9_gram489 : Tree 12 := .close 83 0x21b8b298b198b29798b682b6b786b276b794b19496749783867381736372b762763287a1827164519731732163219180213061209810321096b8917497838173217380736182637260727132803287a18271973192317031862173219180213061209810321091749783827381732173807376536372607298327132803287a15471827192317031732191809830923021303210817321738073703287a175a1703121303210
private theorem box27686_9_gram489_checked : box27686_9_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram487_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram489_run (by decide +kernel)

def box27686_9_gram487 : Tree 12 := .split 23 0x217321303210217380732130321082732173703221303210217321303210217332108173217387a1213032102173 1 7 (-41842886894571) box27686_9_gram488 box27686_9_gram489
private theorem box27686_9_gram487_checked : box27686_9_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram486_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram487_run box27686_9_gram487_left_eq box27686_9_gram487_right_eq box27686_9_gram488_checked box27686_9_gram489_checked

private def box27686_9_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram486_right.bind (run row27686Orientation.signs 7 0x81738073703287a1327070327031))).map Grid.toRows)
private def box27686_9_gram490_run0 : Option (Grid 12) := box27686_9_gram490_run0Rows.map Grid.ofRows
private theorem box27686_9_gram490_run0_eq : (box27686_9_gram486_right.bind (run row27686Orientation.signs 7 0x81738073703287a1327070327031)) = box27686_9_gram490_run0 := by decide +kernel

private theorem box27686_9_gram490_run : box27686_9_gram486_right.bind (run row27686Orientation.signs 7 0x81738073703287a1327070327031) = box27686_9_gram490_run0 :=
  box27686_9_gram490_run0_eq

private def box27686_9_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram490_run0 0 0 1 7 (-41842886894571) false).map Grid.toRows)
private def box27686_9_gram490_left : Option (Grid 12) := box27686_9_gram490_leftRows.map Grid.ofRows
private theorem box27686_9_gram490_left_eq : splitChild? row27686Orientation.signs box27686_9_gram490_run0 0 0 1 7 (-41842886894571) false = box27686_9_gram490_left := by decide +kernel

private def box27686_9_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram490_run0 0 0 1 7 (-41842886894571) true).map Grid.toRows)
private def box27686_9_gram490_right : Option (Grid 12) := box27686_9_gram490_rightRows.map Grid.ofRows
private theorem box27686_9_gram490_right_eq : splitChild? row27686Orientation.signs box27686_9_gram490_run0 0 0 1 7 (-41842886894571) true = box27686_9_gram490_right := by decide +kernel

private def box27686_9_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram490_left.bind (run row27686Orientation.signs 29 0x81a78197a18791877194917481939783917387a18791973181909180981091749783807387a1987197419180917497838173807387a170319830))).map Grid.toRows)
private def box27686_9_gram491_run0 : Option (Grid 12) := box27686_9_gram491_run0Rows.map Grid.ofRows
private theorem box27686_9_gram491_run0_eq : (box27686_9_gram490_left.bind (run row27686Orientation.signs 29 0x81a78197a18791877194917481939783917387a18791973181909180981091749783807387a1987197419180917497838173807387a170319830)) = box27686_9_gram491_run0 := by decide +kernel

private theorem box27686_9_gram491_run : box27686_9_gram490_left.bind (run row27686Orientation.signs 29 0x81a78197a18791877194917481939783917387a18791973181909180981091749783807387a1987197419180917497838173807387a170319830) = box27686_9_gram491_run0 :=
  box27686_9_gram491_run0_eq

def box27686_9_gram491 : Tree 12 := .close 29 0x81a78197a18791877194917481939783917387a18791973181909180981091749783807387a1987197419180917497838173807387a170319830
private theorem box27686_9_gram491_checked : box27686_9_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram490_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram491_run (by decide +kernel)

private def box27686_9_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram490_right.bind (run row27686Orientation.signs 28 0x63723210849098302130321021303210703221303210817321737653637287a1213032108173217387a1213032108173217375a184712130))).map Grid.toRows)
private def box27686_9_gram492_run0 : Option (Grid 12) := box27686_9_gram492_run0Rows.map Grid.ofRows
private theorem box27686_9_gram492_run0_eq : (box27686_9_gram490_right.bind (run row27686Orientation.signs 28 0x63723210849098302130321021303210703221303210817321737653637287a1213032108173217387a1213032108173217375a184712130)) = box27686_9_gram492_run0 := by decide +kernel

private theorem box27686_9_gram492_run : box27686_9_gram490_right.bind (run row27686Orientation.signs 28 0x63723210849098302130321021303210703221303210817321737653637287a1213032108173217387a1213032108173217375a184712130) = box27686_9_gram492_run0 :=
  box27686_9_gram492_run0_eq

private def box27686_9_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram492_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram492_left : Option (Grid 12) := box27686_9_gram492_leftRows.map Grid.ofRows
private theorem box27686_9_gram492_left_eq : splitChild? row27686Orientation.signs box27686_9_gram492_run0 0 0 1 10 (41842886894570) false = box27686_9_gram492_left := by decide +kernel

private def box27686_9_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram492_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram492_right : Option (Grid 12) := box27686_9_gram492_rightRows.map Grid.ofRows
private theorem box27686_9_gram492_right_eq : splitChild? row27686Orientation.signs box27686_9_gram492_run0 0 0 1 10 (41842886894570) true = box27686_9_gram492_right := by decide +kernel

private def box27686_9_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram492_left.bind (run row27686Orientation.signs 32 0x536252415421532121303210638742873287218782b6b276867352636372763254a1b78184906387b794b18497838673637276324081637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471))).map Grid.toRows)
private def box27686_9_gram493_run0 : Option (Grid 12) := box27686_9_gram493_run0Rows.map Grid.ofRows
private theorem box27686_9_gram493_run0_eq : (box27686_9_gram492_left.bind (run row27686Orientation.signs 32 0x536252415421532121303210638742873287218782b6b276867352636372763254a1b78184906387b794b18497838673637276324081637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471)) = box27686_9_gram493_run0 := by decide +kernel

private def box27686_9_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram493_run0.bind (run row27686Orientation.signs 14 0x536252415421532121303210638742873287218782b6b27686735263))).map Grid.toRows)
private def box27686_9_gram493_run32 : Option (Grid 12) := box27686_9_gram493_run32Rows.map Grid.ofRows
private theorem box27686_9_gram493_run32_eq : (box27686_9_gram493_run0.bind (run row27686Orientation.signs 14 0x536252415421532121303210638742873287218782b6b27686735263)) = box27686_9_gram493_run32 := by decide +kernel

private theorem box27686_9_gram493_run : box27686_9_gram492_left.bind (run row27686Orientation.signs 46 0x536252415421532121303210638742873287218782b6b276867352636372763254a1b78184906387b794b18497838673637276324081637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471) = box27686_9_gram493_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x536252415421532121303210638742873287218782b6b276867352636372763254a1b78184906387b794b18497838673637276324081637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471 box27686_9_gram493_run0_eq (box27686_9_gram493_run32_eq)

def box27686_9_gram493 : Tree 12 := .close 46 0x536252415421532121303210638742873287218782b6b276867352636372763254a1b78184906387b794b18497838673637276324081637184909840b18361828672637284a140818490984084a7618782738073765387a175a1a471
private theorem box27686_9_gram493_checked : box27686_9_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram492_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram493_run (by decide +kernel)

private def box27686_9_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram492_right.bind (run row27686Orientation.signs 5 0x86728273765387a175a1))).map Grid.toRows)
private def box27686_9_gram494_run0 : Option (Grid 12) := box27686_9_gram494_run0Rows.map Grid.ofRows
private theorem box27686_9_gram494_run0_eq : (box27686_9_gram492_right.bind (run row27686Orientation.signs 5 0x86728273765387a175a1)) = box27686_9_gram494_run0 := by decide +kernel

private theorem box27686_9_gram494_run : box27686_9_gram492_right.bind (run row27686Orientation.signs 5 0x86728273765387a175a1) = box27686_9_gram494_run0 :=
  box27686_9_gram494_run0_eq

private def box27686_9_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram494_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram494_left : Option (Grid 12) := box27686_9_gram494_leftRows.map Grid.ofRows
private theorem box27686_9_gram494_left_eq : splitChild? row27686Orientation.signs box27686_9_gram494_run0 0 0 3 7 (49173824121917) false = box27686_9_gram494_left := by decide +kernel

private def box27686_9_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram494_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram494_right : Option (Grid 12) := box27686_9_gram494_rightRows.map Grid.ofRows
private theorem box27686_9_gram494_right_eq : splitChild? row27686Orientation.signs box27686_9_gram494_run0 0 0 3 7 (49173824121917) true = box27686_9_gram494_right := by decide +kernel

private def box27686_9_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram494_left.bind (run row27686Orientation.signs 26 0xa1626152a632a271a2615261a6516387618761756152763287a16371213032106182635286212130321082735273817321735371))).map Grid.toRows)
private def box27686_9_gram495_run0 : Option (Grid 12) := box27686_9_gram495_run0Rows.map Grid.ofRows
private theorem box27686_9_gram495_run0_eq : (box27686_9_gram494_left.bind (run row27686Orientation.signs 26 0xa1626152a632a271a2615261a6516387618761756152763287a16371213032106182635286212130321082735273817321735371)) = box27686_9_gram495_run0 := by decide +kernel

private theorem box27686_9_gram495_run : box27686_9_gram494_left.bind (run row27686Orientation.signs 26 0xa1626152a632a271a2615261a6516387618761756152763287a16371213032106182635286212130321082735273817321735371) = box27686_9_gram495_run0 :=
  box27686_9_gram495_run0_eq

def box27686_9_gram495 : Tree 12 := .close 26 0xa1626152a632a271a2615261a6516387618761756152763287a16371213032106182635286212130321082735273817321735371
private theorem box27686_9_gram495_checked : box27686_9_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram495_run (by decide +kernel)

private def box27686_9_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram494_right.bind (run row27686Orientation.signs 22 0x9174978391739871917497839173987191749783917398719174978398719174978387a19180983081738073))).map Grid.toRows)
private def box27686_9_gram496_run0 : Option (Grid 12) := box27686_9_gram496_run0Rows.map Grid.ofRows
private theorem box27686_9_gram496_run0_eq : (box27686_9_gram494_right.bind (run row27686Orientation.signs 22 0x9174978391739871917497839173987191749783917398719174978398719174978387a19180983081738073)) = box27686_9_gram496_run0 := by decide +kernel

private theorem box27686_9_gram496_run : box27686_9_gram494_right.bind (run row27686Orientation.signs 22 0x9174978391739871917497839173987191749783917398719174978398719174978387a19180983081738073) = box27686_9_gram496_run0 :=
  box27686_9_gram496_run0_eq

private def box27686_9_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram496_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram496_left : Option (Grid 12) := box27686_9_gram496_leftRows.map Grid.ofRows
private theorem box27686_9_gram496_left_eq : splitChild? row27686Orientation.signs box27686_9_gram496_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram496_left := by decide +kernel

private def box27686_9_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram496_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram496_right : Option (Grid 12) := box27686_9_gram496_rightRows.map Grid.ofRows
private theorem box27686_9_gram496_right_eq : splitChild? row27686Orientation.signs box27686_9_gram496_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram496_right := by decide +kernel

private def box27686_9_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram496_left.bind (run row27686Orientation.signs 23 0xa198a18771949174819397839173817387a18791a9819781a971987197317194917497839173817387a198719741))).map Grid.toRows)
private def box27686_9_gram497_run0 : Option (Grid 12) := box27686_9_gram497_run0Rows.map Grid.ofRows
private theorem box27686_9_gram497_run0_eq : (box27686_9_gram496_left.bind (run row27686Orientation.signs 23 0xa198a18771949174819397839173817387a18791a9819781a971987197317194917497839173817387a198719741)) = box27686_9_gram497_run0 := by decide +kernel

private theorem box27686_9_gram497_run : box27686_9_gram496_left.bind (run row27686Orientation.signs 23 0xa198a18771949174819397839173817387a18791a9819781a971987197317194917497839173817387a198719741) = box27686_9_gram497_run0 :=
  box27686_9_gram497_run0_eq

def box27686_9_gram497 : Tree 12 := .close 23 0xa198a18771949174819397839173817387a18791a9819781a971987197317194917497839173817387a198719741
private theorem box27686_9_gram497_checked : box27686_9_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram496_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram497_run (by decide +kernel)

private def box27686_9_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram496_right.bind (run row27686Orientation.signs 23 0x82658673526385627632862163a8528686a5a68585738273a653635261528571321052738173217375a1a3715371))).map Grid.toRows)
private def box27686_9_gram498_run0 : Option (Grid 12) := box27686_9_gram498_run0Rows.map Grid.ofRows
private theorem box27686_9_gram498_run0_eq : (box27686_9_gram496_right.bind (run row27686Orientation.signs 23 0x82658673526385627632862163a8528686a5a68585738273a653635261528571321052738173217375a1a3715371)) = box27686_9_gram498_run0 := by decide +kernel

private theorem box27686_9_gram498_run : box27686_9_gram496_right.bind (run row27686Orientation.signs 23 0x82658673526385627632862163a8528686a5a68585738273a653635261528571321052738173217375a1a3715371) = box27686_9_gram498_run0 :=
  box27686_9_gram498_run0_eq

def box27686_9_gram498 : Tree 12 := .close 23 0x82658673526385627632862163a8528686a5a68585738273a653635261528571321052738173217375a1a3715371
private theorem box27686_9_gram498_checked : box27686_9_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram496_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram498_run (by decide +kernel)

def box27686_9_gram496 : Tree 12 := .split 22 0x9174978391739871917497839173987191749783917398719174978398719174978387a19180983081738073 1 7 (-30143445767528) box27686_9_gram497 box27686_9_gram498
private theorem box27686_9_gram496_checked : box27686_9_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram496_run box27686_9_gram496_left_eq box27686_9_gram496_right_eq box27686_9_gram497_checked box27686_9_gram498_checked

def box27686_9_gram494 : Tree 12 := .split 5 0x86728273765387a175a1 3 7 (49173824121917) box27686_9_gram495 box27686_9_gram496
private theorem box27686_9_gram494_checked : box27686_9_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram492_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram494_run box27686_9_gram494_left_eq box27686_9_gram494_right_eq box27686_9_gram495_checked box27686_9_gram496_checked

def box27686_9_gram492 : Tree 12 := .split 28 0x63723210849098302130321021303210703221303210817321737653637287a1213032108173217387a1213032108173217375a184712130 1 10 (41842886894570) box27686_9_gram493 box27686_9_gram494
private theorem box27686_9_gram492_checked : box27686_9_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram492_run box27686_9_gram492_left_eq box27686_9_gram492_right_eq box27686_9_gram493_checked box27686_9_gram494_checked

def box27686_9_gram490 : Tree 12 := .split 7 0x81738073703287a1327070327031 1 7 (-41842886894571) box27686_9_gram491 box27686_9_gram492
private theorem box27686_9_gram490_checked : box27686_9_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram490_run box27686_9_gram490_left_eq box27686_9_gram490_right_eq box27686_9_gram491_checked box27686_9_gram492_checked

def box27686_9_gram486 : Tree 12 := .split 0 0x0 3 7 (37138344233359) box27686_9_gram487 box27686_9_gram490
theorem box27686_9_gram486_checked : box27686_9_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram485_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram486_run box27686_9_gram486_left_eq box27686_9_gram486_right_eq box27686_9_gram487_checked box27686_9_gram490_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
