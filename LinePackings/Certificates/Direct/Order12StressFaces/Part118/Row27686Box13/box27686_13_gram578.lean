module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram578_run : box27686_13_gram577_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram577_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram577_left

private def box27686_13_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram577_left 0 0 3 7 (38655760805523) false).map Grid.toRows)
private def box27686_13_gram578_left : Option (Grid 12) := box27686_13_gram578_leftRows.map Grid.ofRows
private theorem box27686_13_gram578_left_eq : splitChild? row27686Orientation.signs box27686_13_gram577_left 0 0 3 7 (38655760805523) false = box27686_13_gram578_left := by decide +kernel

private def box27686_13_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram577_left 0 0 3 7 (38655760805523) true).map Grid.toRows)
private def box27686_13_gram578_right : Option (Grid 12) := box27686_13_gram578_rightRows.map Grid.ofRows
private theorem box27686_13_gram578_right_eq : splitChild? row27686Orientation.signs box27686_13_gram577_left 0 0 3 7 (38655760805523) true = box27686_13_gram578_right := by decide +kernel

private def box27686_13_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram578_left.bind (run row27686Orientation.signs 18 0x817321738073703287a121303210213032102173213032108173217387a1327070327031))).map Grid.toRows)
private def box27686_13_gram579_run0 : Option (Grid 12) := box27686_13_gram579_run0Rows.map Grid.ofRows
private theorem box27686_13_gram579_run0_eq : (box27686_13_gram578_left.bind (run row27686Orientation.signs 18 0x817321738073703287a121303210213032102173213032108173217387a1327070327031)) = box27686_13_gram579_run0 := by decide +kernel

private theorem box27686_13_gram579_run : box27686_13_gram578_left.bind (run row27686Orientation.signs 18 0x817321738073703287a121303210213032102173213032108173217387a1327070327031) = box27686_13_gram579_run0 :=
  box27686_13_gram579_run0_eq

private def box27686_13_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram579_run0 0 0 1 7 (-43826215105810) false).map Grid.toRows)
private def box27686_13_gram579_left : Option (Grid 12) := box27686_13_gram579_leftRows.map Grid.ofRows
private theorem box27686_13_gram579_left_eq : splitChild? row27686Orientation.signs box27686_13_gram579_run0 0 0 1 7 (-43826215105810) false = box27686_13_gram579_left := by decide +kernel

private def box27686_13_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram579_run0 0 0 1 7 (-43826215105810) true).map Grid.toRows)
private def box27686_13_gram579_right : Option (Grid 12) := box27686_13_gram579_rightRows.map Grid.ofRows
private theorem box27686_13_gram579_right_eq : splitChild? row27686Orientation.signs box27686_13_gram579_run0 0 0 1 7 (-43826215105810) true = box27686_13_gram579_right := by decide +kernel

private def box27686_13_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram579_left.bind (run row27686Orientation.signs 32 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174b19381939783908370838273917387a180919810927491749783974191802130981032109174978381732173807376536372703287a175a17031983021303210))).map Grid.toRows)
private def box27686_13_gram580_run0 : Option (Grid 12) := box27686_13_gram580_run0Rows.map Grid.ofRows
private theorem box27686_13_gram580_run0_eq : (box27686_13_gram579_left.bind (run row27686Orientation.signs 32 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174b19381939783908370838273917387a180919810927491749783974191802130981032109174978381732173807376536372703287a175a17031983021303210)) = box27686_13_gram580_run0 := by decide +kernel

private def box27686_13_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram580_run0.bind (run row27686Orientation.signs 32 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174))).map Grid.toRows)
private def box27686_13_gram580_run32 : Option (Grid 12) := box27686_13_gram580_run32Rows.map Grid.ofRows
private theorem box27686_13_gram580_run32_eq : (box27686_13_gram580_run0.bind (run row27686Orientation.signs 32 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174)) = box27686_13_gram580_run32 := by decide +kernel

private def box27686_13_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram580_run32.bind (run row27686Orientation.signs 15 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b184))).map Grid.toRows)
private def box27686_13_gram580_run64 : Option (Grid 12) := box27686_13_gram580_run64Rows.map Grid.ofRows
private theorem box27686_13_gram580_run64_eq : (box27686_13_gram580_run32.bind (run row27686Orientation.signs 15 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b184)) = box27686_13_gram580_run64 := by decide +kernel

private theorem box27686_13_gram580_run : box27686_13_gram579_left.bind (run row27686Orientation.signs 79 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174b19381939783908370838273917387a180919810927491749783974191802130981032109174978381732173807376536372703287a175a17031983021303210) = box27686_13_gram580_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174b19381939783908370838273917387a180919810927491749783974191802130981032109174978381732173807376536372703287a175a17031983021303210 box27686_13_gram580_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174 box27686_13_gram580_run32_eq (box27686_13_gram580_run64_eq))

def box27686_13_gram580 : Tree 12 := .close 79 0xb763b73276327391b78197816320321063b996b8b398b1982187b284b1847184917481938673b27382739173967263726072763287a18791b7819781b481928142819871847197318490823021309810321063b8b398b198b79471949174b19381939783908370838273917387a180919810927491749783974191802130981032109174978381732173807376536372703287a175a17031983021303210
private theorem box27686_13_gram580_checked : box27686_13_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram579_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram580_run (by decide +kernel)

private def box27686_13_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram579_right.bind (run row27686Orientation.signs 32 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173618298327132803287a182719231862191809830213032108173217380738672703287a182719230213032108273817321737653637287a175a1703121303210))).map Grid.toRows)
private def box27686_13_gram581_run0 : Option (Grid 12) := box27686_13_gram581_run0Rows.map Grid.ofRows
private theorem box27686_13_gram581_run0_eq : (box27686_13_gram579_right.bind (run row27686Orientation.signs 32 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173618298327132803287a182719231862191809830213032108173217380738672703287a182719230213032108273817321737653637287a175a1703121303210)) = box27686_13_gram581_run0 := by decide +kernel

private def box27686_13_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram581_run0.bind (run row27686Orientation.signs 32 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173))).map Grid.toRows)
private def box27686_13_gram581_run32 : Option (Grid 12) := box27686_13_gram581_run32Rows.map Grid.ofRows
private theorem box27686_13_gram581_run32_eq : (box27686_13_gram581_run0.bind (run row27686Orientation.signs 32 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173)) = box27686_13_gram581_run32 := by decide +kernel

private def box27686_13_gram581_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram581_run32.bind (run row27686Orientation.signs 32 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132))).map Grid.toRows)
private def box27686_13_gram581_run64 : Option (Grid 12) := box27686_13_gram581_run64Rows.map Grid.ofRows
private theorem box27686_13_gram581_run64_eq : (box27686_13_gram581_run32.bind (run row27686Orientation.signs 32 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132)) = box27686_13_gram581_run64 := by decide +kernel

private def box27686_13_gram581_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram581_run64.bind (run row27686Orientation.signs 5 0x21b8b19898b682b6b276))).map Grid.toRows)
private def box27686_13_gram581_run96 : Option (Grid 12) := box27686_13_gram581_run96Rows.map Grid.ofRows
private theorem box27686_13_gram581_run96_eq : (box27686_13_gram581_run64.bind (run row27686Orientation.signs 5 0x21b8b19898b682b6b276)) = box27686_13_gram581_run96 := by decide +kernel

private theorem box27686_13_gram581_run : box27686_13_gram579_right.bind (run row27686Orientation.signs 101 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173618298327132803287a182719231862191809830213032108173217380738672703287a182719230213032108273817321737653637287a175a1703121303210) = box27686_13_gram581_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173618298327132803287a182719231862191809830213032108173217380738672703287a182719230213032108273817321737653637287a175a1703121303210 box27686_13_gram581_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173 box27686_13_gram581_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132 box27686_13_gram581_run64_eq (box27686_13_gram581_run96_eq)))

def box27686_13_gram581 : Tree 12 := .close 101 0x21b8b19898b682b6b276b17696749174b783978386738273b17361736372b762b3627632713287a16451973121309810321096b863876187b276b7949174978386738173637276327132803287a15471973121309810321063879174978382738173217380736372983276327132803287a1827197319231703163219180213032109174978381732173618298327132803287a182719231862191809830213032108173217380738672703287a182719230213032108273817321737653637287a175a1703121303210
private theorem box27686_13_gram581_checked : box27686_13_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram579_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram581_run (by decide +kernel)

def box27686_13_gram579 : Tree 12 := .split 18 0x817321738073703287a121303210213032102173213032108173217387a1327070327031 1 7 (-43826215105810) box27686_13_gram580 box27686_13_gram581
private theorem box27686_13_gram579_checked : box27686_13_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram578_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram579_run box27686_13_gram579_left_eq box27686_13_gram579_right_eq box27686_13_gram580_checked box27686_13_gram581_checked

private def box27686_13_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram578_right.bind (run row27686Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box27686_13_gram582_run0 : Option (Grid 12) := box27686_13_gram582_run0Rows.map Grid.ofRows
private theorem box27686_13_gram582_run0_eq : (box27686_13_gram578_right.bind (run row27686Orientation.signs 2 0x817387a1)) = box27686_13_gram582_run0 := by decide +kernel

private theorem box27686_13_gram582_run : box27686_13_gram578_right.bind (run row27686Orientation.signs 2 0x817387a1) = box27686_13_gram582_run0 :=
  box27686_13_gram582_run0_eq

private def box27686_13_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram582_run0 0 0 1 7 (-43826215105810) false).map Grid.toRows)
private def box27686_13_gram582_left : Option (Grid 12) := box27686_13_gram582_leftRows.map Grid.ofRows
private theorem box27686_13_gram582_left_eq : splitChild? row27686Orientation.signs box27686_13_gram582_run0 0 0 1 7 (-43826215105810) false = box27686_13_gram582_left := by decide +kernel

private def box27686_13_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram582_run0 0 0 1 7 (-43826215105810) true).map Grid.toRows)
private def box27686_13_gram582_right : Option (Grid 12) := box27686_13_gram582_rightRows.map Grid.ofRows
private theorem box27686_13_gram582_right_eq : splitChild? row27686Orientation.signs box27686_13_gram582_run0 0 0 1 7 (-43826215105810) true = box27686_13_gram582_right := by decide +kernel

private def box27686_13_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram582_left.bind (run row27686Orientation.signs 32 0xa1877184817487a187418490981071949174819397839173807387a1809140818471903184908190918098109174978387a184a1a4818490984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_13_gram583_run0 : Option (Grid 12) := box27686_13_gram583_run0Rows.map Grid.ofRows
private theorem box27686_13_gram583_run0_eq : (box27686_13_gram582_left.bind (run row27686Orientation.signs 32 0xa1877184817487a187418490981071949174819397839173807387a1809140818471903184908190918098109174978387a184a1a4818490984084a78173807387a1a47184717031)) = box27686_13_gram583_run0 := by decide +kernel

private def box27686_13_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram583_run0.bind (run row27686Orientation.signs 4 0xa1877184817487a1))).map Grid.toRows)
private def box27686_13_gram583_run32 : Option (Grid 12) := box27686_13_gram583_run32Rows.map Grid.ofRows
private theorem box27686_13_gram583_run32_eq : (box27686_13_gram583_run0.bind (run row27686Orientation.signs 4 0xa1877184817487a1)) = box27686_13_gram583_run32 := by decide +kernel

private theorem box27686_13_gram583_run : box27686_13_gram582_left.bind (run row27686Orientation.signs 36 0xa1877184817487a187418490981071949174819397839173807387a1809140818471903184908190918098109174978387a184a1a4818490984084a78173807387a1a47184717031) = box27686_13_gram583_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa1877184817487a187418490981071949174819397839173807387a1809140818471903184908190918098109174978387a184a1a4818490984084a78173807387a1a47184717031 box27686_13_gram583_run0_eq (box27686_13_gram583_run32_eq)

def box27686_13_gram583 : Tree 12 := .close 36 0xa1877184817487a187418490981071949174819397839173807387a1809140818471903184908190918098109174978387a184a1a4818490984084a78173807387a1a47184717031
private theorem box27686_13_gram583_checked : box27686_13_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram582_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram583_run (by decide +kernel)

private def box27686_13_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram582_right.bind (run row27686Orientation.signs 13 0x2130321021737032213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_13_gram584_run0 : Option (Grid 12) := box27686_13_gram584_run0Rows.map Grid.ofRows
private theorem box27686_13_gram584_run0_eq : (box27686_13_gram582_right.bind (run row27686Orientation.signs 13 0x2130321021737032213032102173213032102173213032102173)) = box27686_13_gram584_run0 := by decide +kernel

private theorem box27686_13_gram584_run : box27686_13_gram582_right.bind (run row27686Orientation.signs 13 0x2130321021737032213032102173213032102173213032102173) = box27686_13_gram584_run0 :=
  box27686_13_gram584_run0_eq

private def box27686_13_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram584_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram584_left : Option (Grid 12) := box27686_13_gram584_leftRows.map Grid.ofRows
private theorem box27686_13_gram584_left_eq : splitChild? row27686Orientation.signs box27686_13_gram584_run0 0 0 1 10 (43826215105809) false = box27686_13_gram584_left := by decide +kernel

private def box27686_13_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram584_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram584_right : Option (Grid 12) := box27686_13_gram584_rightRows.map Grid.ofRows
private theorem box27686_13_gram584_right_eq : splitChild? row27686Orientation.signs box27686_13_gram584_run0 0 0 1 10 (43826215105809) true = box27686_13_gram584_right := by decide +kernel

private def box27686_13_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram584_left.bind (run row27686Orientation.signs 12 0x8672984084a7827380737653637287a1817387a175a1a471))).map Grid.toRows)
private def box27686_13_gram585_run0 : Option (Grid 12) := box27686_13_gram585_run0Rows.map Grid.ofRows
private theorem box27686_13_gram585_run0_eq : (box27686_13_gram584_left.bind (run row27686Orientation.signs 12 0x8672984084a7827380737653637287a1817387a175a1a471)) = box27686_13_gram585_run0 := by decide +kernel

private theorem box27686_13_gram585_run : box27686_13_gram584_left.bind (run row27686Orientation.signs 12 0x8672984084a7827380737653637287a1817387a175a1a471) = box27686_13_gram585_run0 :=
  box27686_13_gram585_run0_eq

private def box27686_13_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram585_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram585_left : Option (Grid 12) := box27686_13_gram585_leftRows.map Grid.ofRows
private theorem box27686_13_gram585_left_eq : splitChild? row27686Orientation.signs box27686_13_gram585_run0 0 0 3 7 (50635630354203) false = box27686_13_gram585_left := by decide +kernel

private def box27686_13_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram585_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram585_right : Option (Grid 12) := box27686_13_gram585_rightRows.map Grid.ofRows
private theorem box27686_13_gram585_right_eq : splitChild? row27686Orientation.signs box27686_13_gram585_run0 0 0 3 7 (50635630354203) true = box27686_13_gram585_right := by decide +kernel

private def box27686_13_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram585_left.bind (run row27686Orientation.signs 31 0x82b6b27686738273763287a1b7816387b184b1836372763284a16371618263728490983021303210b3a86187b7949783827381732173807376537032a371))).map Grid.toRows)
private def box27686_13_gram586_run0 : Option (Grid 12) := box27686_13_gram586_run0Rows.map Grid.ofRows
private theorem box27686_13_gram586_run0_eq : (box27686_13_gram585_left.bind (run row27686Orientation.signs 31 0x82b6b27686738273763287a1b7816387b184b1836372763284a16371618263728490983021303210b3a86187b7949783827381732173807376537032a371)) = box27686_13_gram586_run0 := by decide +kernel

private theorem box27686_13_gram586_run : box27686_13_gram585_left.bind (run row27686Orientation.signs 31 0x82b6b27686738273763287a1b7816387b184b1836372763284a16371618263728490983021303210b3a86187b7949783827381732173807376537032a371) = box27686_13_gram586_run0 :=
  box27686_13_gram586_run0_eq

def box27686_13_gram586 : Tree 12 := .close 31 0x82b6b27686738273763287a1b7816387b184b1836372763284a16371618263728490983021303210b3a86187b7949783827381732173807376537032a371
private theorem box27686_13_gram586_checked : box27686_13_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram585_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram586_run (by decide +kernel)

private def box27686_13_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram585_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b7816387b18486736372763287a184a163718490321084a7b783817380736182637287a1408184909830213032106187b18386738273817321738073765363726371))).map Grid.toRows)
private def box27686_13_gram587_run0 : Option (Grid 12) := box27686_13_gram587_run0Rows.map Grid.ofRows
private theorem box27686_13_gram587_run0_eq : (box27686_13_gram585_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b276867363727632b7816387b18486736372763287a184a163718490321084a7b783817380736182637287a1408184909830213032106187b18386738273817321738073765363726371)) = box27686_13_gram587_run0 := by decide +kernel

private def box27686_13_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram587_run0.bind (run row27686Orientation.signs 9 0x31203287218782b6b276867363727632b781))).map Grid.toRows)
private def box27686_13_gram587_run32 : Option (Grid 12) := box27686_13_gram587_run32Rows.map Grid.ofRows
private theorem box27686_13_gram587_run32_eq : (box27686_13_gram587_run0.bind (run row27686Orientation.signs 9 0x31203287218782b6b276867363727632b781)) = box27686_13_gram587_run32 := by decide +kernel

private theorem box27686_13_gram587_run : box27686_13_gram585_right.bind (run row27686Orientation.signs 41 0x31203287218782b6b276867363727632b7816387b18486736372763287a184a163718490321084a7b783817380736182637287a1408184909830213032106187b18386738273817321738073765363726371) = box27686_13_gram587_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x31203287218782b6b276867363727632b7816387b18486736372763287a184a163718490321084a7b783817380736182637287a1408184909830213032106187b18386738273817321738073765363726371 box27686_13_gram587_run0_eq (box27686_13_gram587_run32_eq)

def box27686_13_gram587 : Tree 12 := .close 41 0x31203287218782b6b276867363727632b7816387b18486736372763287a184a163718490321084a7b783817380736182637287a1408184909830213032106187b18386738273817321738073765363726371
private theorem box27686_13_gram587_checked : box27686_13_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram585_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram587_run (by decide +kernel)

def box27686_13_gram585 : Tree 12 := .split 12 0x8672984084a7827380737653637287a1817387a175a1a471 3 7 (50635630354203) box27686_13_gram586 box27686_13_gram587
private theorem box27686_13_gram585_checked : box27686_13_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram584_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram585_run box27686_13_gram585_left_eq box27686_13_gram585_right_eq box27686_13_gram586_checked box27686_13_gram587_checked

private def box27686_13_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram584_right.bind (run row27686Orientation.signs 5 0x7653637287a1817375a1))).map Grid.toRows)
private def box27686_13_gram588_run0 : Option (Grid 12) := box27686_13_gram588_run0Rows.map Grid.ofRows
private theorem box27686_13_gram588_run0_eq : (box27686_13_gram584_right.bind (run row27686Orientation.signs 5 0x7653637287a1817375a1)) = box27686_13_gram588_run0 := by decide +kernel

private theorem box27686_13_gram588_run : box27686_13_gram584_right.bind (run row27686Orientation.signs 5 0x7653637287a1817375a1) = box27686_13_gram588_run0 :=
  box27686_13_gram588_run0_eq

private def box27686_13_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram588_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram588_left : Option (Grid 12) := box27686_13_gram588_leftRows.map Grid.ofRows
private theorem box27686_13_gram588_left_eq : splitChild? row27686Orientation.signs box27686_13_gram588_run0 0 0 3 7 (50635630354203) false = box27686_13_gram588_left := by decide +kernel

private def box27686_13_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram588_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram588_right : Option (Grid 12) := box27686_13_gram588_rightRows.map Grid.ofRows
private theorem box27686_13_gram588_right_eq : splitChild? row27686Orientation.signs box27686_13_gram588_run0 0 0 3 7 (50635630354203) true = box27686_13_gram588_right := by decide +kernel

private def box27686_13_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram588_left.bind (run row27686Orientation.signs 32 0x61a5a685a67561737563a672635276326387528686738573763287a185a16371a2716182637286212130321061a5a6858573827352738173217376538672637287a185a1857121303210827381732173765363725371))).map Grid.toRows)
private def box27686_13_gram589_run0 : Option (Grid 12) := box27686_13_gram589_run0Rows.map Grid.ofRows
private theorem box27686_13_gram589_run0_eq : (box27686_13_gram588_left.bind (run row27686Orientation.signs 32 0x61a5a685a67561737563a672635276326387528686738573763287a185a16371a2716182637286212130321061a5a6858573827352738173217376538672637287a185a1857121303210827381732173765363725371)) = box27686_13_gram589_run0 := by decide +kernel

private def box27686_13_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram589_run0.bind (run row27686Orientation.signs 11 0x61a5a685a67561737563a67263527632638752868673))).map Grid.toRows)
private def box27686_13_gram589_run32 : Option (Grid 12) := box27686_13_gram589_run32Rows.map Grid.ofRows
private theorem box27686_13_gram589_run32_eq : (box27686_13_gram589_run0.bind (run row27686Orientation.signs 11 0x61a5a685a67561737563a67263527632638752868673)) = box27686_13_gram589_run32 := by decide +kernel

private theorem box27686_13_gram589_run : box27686_13_gram588_left.bind (run row27686Orientation.signs 43 0x61a5a685a67561737563a672635276326387528686738573763287a185a16371a2716182637286212130321061a5a6858573827352738173217376538672637287a185a1857121303210827381732173765363725371) = box27686_13_gram589_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a685a67561737563a672635276326387528686738573763287a185a16371a2716182637286212130321061a5a6858573827352738173217376538672637287a185a1857121303210827381732173765363725371 box27686_13_gram589_run0_eq (box27686_13_gram589_run32_eq)

def box27686_13_gram589 : Tree 12 := .close 43 0x61a5a685a67561737563a672635276326387528686738573763287a185a16371a2716182637286212130321061a5a6858573827352738173217376538672637287a185a1857121303210827381732173765363725371
private theorem box27686_13_gram589_checked : box27686_13_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram588_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram589_run (by decide +kernel)

private def box27686_13_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram588_right.bind (run row27686Orientation.signs 15 0x867232109174978398302130321082738073637287a19180817321738073))).map Grid.toRows)
private def box27686_13_gram590_run0 : Option (Grid 12) := box27686_13_gram590_run0Rows.map Grid.ofRows
private theorem box27686_13_gram590_run0_eq : (box27686_13_gram588_right.bind (run row27686Orientation.signs 15 0x867232109174978398302130321082738073637287a19180817321738073)) = box27686_13_gram590_run0 := by decide +kernel

private theorem box27686_13_gram590_run : box27686_13_gram588_right.bind (run row27686Orientation.signs 15 0x867232109174978398302130321082738073637287a19180817321738073) = box27686_13_gram590_run0 :=
  box27686_13_gram590_run0_eq

private def box27686_13_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram590_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram590_left : Option (Grid 12) := box27686_13_gram590_leftRows.map Grid.ofRows
private theorem box27686_13_gram590_left_eq : splitChild? row27686Orientation.signs box27686_13_gram590_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram590_left := by decide +kernel

private def box27686_13_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram590_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram590_right : Option (Grid 12) := box27686_13_gram590_rightRows.map Grid.ofRows
private theorem box27686_13_gram590_right_eq : splitChild? row27686Orientation.signs box27686_13_gram590_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram590_right := by decide +kernel

private def box27686_13_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram590_left.bind (run row27686Orientation.signs 32 0xb5939573b563b562b3626352b2a1ba81a2719541534163b996b8b398b198b18491748493b1938193978352739173867298715471537143719731b3a843a791749783827391738173765387a175a19871a471a3715371))).map Grid.toRows)
private def box27686_13_gram591_run0 : Option (Grid 12) := box27686_13_gram591_run0Rows.map Grid.ofRows
private theorem box27686_13_gram591_run0_eq : (box27686_13_gram590_left.bind (run row27686Orientation.signs 32 0xb5939573b563b562b3626352b2a1ba81a2719541534163b996b8b398b198b18491748493b1938193978352739173867298715471537143719731b3a843a791749783827391738173765387a175a19871a471a3715371)) = box27686_13_gram591_run0 := by decide +kernel

private def box27686_13_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram591_run0.bind (run row27686Orientation.signs 11 0xb5939573b563b562b3626352b2a1ba81a27195415341))).map Grid.toRows)
private def box27686_13_gram591_run32 : Option (Grid 12) := box27686_13_gram591_run32Rows.map Grid.ofRows
private theorem box27686_13_gram591_run32_eq : (box27686_13_gram591_run0.bind (run row27686Orientation.signs 11 0xb5939573b563b562b3626352b2a1ba81a27195415341)) = box27686_13_gram591_run32 := by decide +kernel

private theorem box27686_13_gram591_run : box27686_13_gram590_left.bind (run row27686Orientation.signs 43 0xb5939573b563b562b3626352b2a1ba81a2719541534163b996b8b398b198b18491748493b1938193978352739173867298715471537143719731b3a843a791749783827391738173765387a175a19871a471a3715371) = box27686_13_gram591_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb5939573b563b562b3626352b2a1ba81a2719541534163b996b8b398b198b18491748493b1938193978352739173867298715471537143719731b3a843a791749783827391738173765387a175a19871a471a3715371 box27686_13_gram591_run0_eq (box27686_13_gram591_run32_eq)

def box27686_13_gram591 : Tree 12 := .close 43 0xb5939573b563b562b3626352b2a1ba81a2719541534163b996b8b398b198b18491748493b1938193978352739173867298715471537143719731b3a843a791749783827391738173765387a175a19871a471a3715371
private theorem box27686_13_gram591_checked : box27686_13_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram591_run (by decide +kernel)

private def box27686_13_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram590_right.bind (run row27686Orientation.signs 27 0x736276516387618761756152763287a1321063a886a5a68585738173a653635287a1857153712130321052738173217375a1a3715371))).map Grid.toRows)
private def box27686_13_gram592_run0 : Option (Grid 12) := box27686_13_gram592_run0Rows.map Grid.ofRows
private theorem box27686_13_gram592_run0_eq : (box27686_13_gram590_right.bind (run row27686Orientation.signs 27 0x736276516387618761756152763287a1321063a886a5a68585738173a653635287a1857153712130321052738173217375a1a3715371)) = box27686_13_gram592_run0 := by decide +kernel

private theorem box27686_13_gram592_run : box27686_13_gram590_right.bind (run row27686Orientation.signs 27 0x736276516387618761756152763287a1321063a886a5a68585738173a653635287a1857153712130321052738173217375a1a3715371) = box27686_13_gram592_run0 :=
  box27686_13_gram592_run0_eq

def box27686_13_gram592 : Tree 12 := .close 27 0x736276516387618761756152763287a1321063a886a5a68585738173a653635287a1857153712130321052738173217375a1a3715371
private theorem box27686_13_gram592_checked : box27686_13_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram592_run (by decide +kernel)

def box27686_13_gram590 : Tree 12 := .split 15 0x867232109174978398302130321082738073637287a19180817321738073 1 7 (-32215663721436) box27686_13_gram591 box27686_13_gram592
private theorem box27686_13_gram590_checked : box27686_13_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram588_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram590_run box27686_13_gram590_left_eq box27686_13_gram590_right_eq box27686_13_gram591_checked box27686_13_gram592_checked

def box27686_13_gram588 : Tree 12 := .split 5 0x7653637287a1817375a1 3 7 (50635630354203) box27686_13_gram589 box27686_13_gram590
private theorem box27686_13_gram588_checked : box27686_13_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram588_run box27686_13_gram588_left_eq box27686_13_gram588_right_eq box27686_13_gram589_checked box27686_13_gram590_checked

def box27686_13_gram584 : Tree 12 := .split 13 0x2130321021737032213032102173213032102173213032102173 1 10 (43826215105809) box27686_13_gram585 box27686_13_gram588
private theorem box27686_13_gram584_checked : box27686_13_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram582_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram584_run box27686_13_gram584_left_eq box27686_13_gram584_right_eq box27686_13_gram585_checked box27686_13_gram588_checked

def box27686_13_gram582 : Tree 12 := .split 2 0x817387a1 1 7 (-43826215105810) box27686_13_gram583 box27686_13_gram584
private theorem box27686_13_gram582_checked : box27686_13_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram582_run box27686_13_gram582_left_eq box27686_13_gram582_right_eq box27686_13_gram583_checked box27686_13_gram584_checked

def box27686_13_gram578 : Tree 12 := .split 0 0x0 3 7 (38655760805523) box27686_13_gram579 box27686_13_gram582
theorem box27686_13_gram578_checked : box27686_13_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram577_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram578_run box27686_13_gram578_left_eq box27686_13_gram578_right_eq box27686_13_gram579_checked box27686_13_gram582_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
