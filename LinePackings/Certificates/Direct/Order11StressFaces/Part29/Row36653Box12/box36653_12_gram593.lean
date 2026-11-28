module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_12_gram593_run : box36653_12_gram547_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram547_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram547_right

private def box36653_12_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram547_right 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram593_left : Option (Grid 11) := box36653_12_gram593_leftRows.map Grid.ofRows
private theorem box36653_12_gram593_left_eq : splitChild? row36653Orientation.signs box36653_12_gram547_right 0 0 0 5 (174951694146125) false = box36653_12_gram593_left := by decide +kernel

private def box36653_12_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram547_right 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram593_right : Option (Grid 11) := box36653_12_gram593_rightRows.map Grid.ofRows
private theorem box36653_12_gram593_right_eq : splitChild? row36653Orientation.signs box36653_12_gram547_right 0 0 0 5 (174951694146125) true = box36653_12_gram593_right := by decide +kernel

private def box36653_12_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram593_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram594_run0 : Option (Grid 11) := box36653_12_gram594_run0Rows.map Grid.ofRows
private theorem box36653_12_gram594_run0_eq : (box36653_12_gram593_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram594_run0 := by decide +kernel

private theorem box36653_12_gram594_run : box36653_12_gram593_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram594_run0 :=
  box36653_12_gram594_run0_eq

private def box36653_12_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram594_run0 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram594_left : Option (Grid 11) := box36653_12_gram594_leftRows.map Grid.ofRows
private theorem box36653_12_gram594_left_eq : splitChild? row36653Orientation.signs box36653_12_gram594_run0 0 0 5 8 (-25825980293136) false = box36653_12_gram594_left := by decide +kernel

private def box36653_12_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram594_run0 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram594_right : Option (Grid 11) := box36653_12_gram594_rightRows.map Grid.ofRows
private theorem box36653_12_gram594_right_eq : splitChild? row36653Orientation.signs box36653_12_gram594_run0 0 0 5 8 (-25825980293136) true = box36653_12_gram594_right := by decide +kernel

private theorem box36653_12_gram595_run : box36653_12_gram594_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram594_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram594_left

private def box36653_12_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram594_left 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram595_left : Option (Grid 11) := box36653_12_gram595_leftRows.map Grid.ofRows
private theorem box36653_12_gram595_left_eq : splitChild? row36653Orientation.signs box36653_12_gram594_left 0 0 0 8 (125243122861795) false = box36653_12_gram595_left := by decide +kernel

private def box36653_12_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram594_left 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram595_right : Option (Grid 11) := box36653_12_gram595_rightRows.map Grid.ofRows
private theorem box36653_12_gram595_right_eq : splitChild? row36653Orientation.signs box36653_12_gram594_left 0 0 0 8 (125243122861795) true = box36653_12_gram595_right := by decide +kernel

private def box36653_12_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram595_left.bind (run row36653Orientation.signs 8 0x53a84385a38453a84385a384a05254a1538043805310421053a8a285a185a38440814380318082508150))).map Grid.toRows)
private def box36653_12_gram596_run0 : Option (Grid 11) := box36653_12_gram596_run0Rows.map Grid.ofRows
private theorem box36653_12_gram596_run0_eq : (box36653_12_gram595_left.bind (run row36653Orientation.signs 8 0x53a84385a38453a84385a384a05254a1538043805310421053a8a285a185a38440814380318082508150)) = box36653_12_gram596_run0 := by decide +kernel

private def box36653_12_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram596_run0.bind (run row36653Orientation.signs 8 0x53a84385a38453a84385a384a05254a1538043805310421053a8))).map Grid.toRows)
private def box36653_12_gram596_run8 : Option (Grid 11) := box36653_12_gram596_run8Rows.map Grid.ofRows
private theorem box36653_12_gram596_run8_eq : (box36653_12_gram596_run0.bind (run row36653Orientation.signs 8 0x53a84385a38453a84385a384a05254a1538043805310421053a8)) = box36653_12_gram596_run8 := by decide +kernel

private def box36653_12_gram596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram596_run8.bind (run row36653Orientation.signs 5 0x53a84385a38453a84385))).map Grid.toRows)
private def box36653_12_gram596_run16 : Option (Grid 11) := box36653_12_gram596_run16Rows.map Grid.ofRows
private theorem box36653_12_gram596_run16_eq : (box36653_12_gram596_run8.bind (run row36653Orientation.signs 5 0x53a84385a38453a84385)) = box36653_12_gram596_run16 := by decide +kernel

private theorem box36653_12_gram596_run : box36653_12_gram595_left.bind (run row36653Orientation.signs 21 0x53a84385a38453a84385a384a05254a1538043805310421053a8a285a185a38440814380318082508150) = box36653_12_gram596_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x53a84385a38453a84385a384a05254a1538043805310421053a8a285a185a38440814380318082508150 box36653_12_gram596_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x53a84385a38453a84385a384a05254a1538043805310421053a8 box36653_12_gram596_run8_eq (box36653_12_gram596_run16_eq))

private def box36653_12_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram596_run16 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram596_left : Option (Grid 11) := box36653_12_gram596_leftRows.map Grid.ofRows
private theorem box36653_12_gram596_left_eq : splitChild? row36653Orientation.signs box36653_12_gram596_run16 0 0 0 5 (162524551325042) false = box36653_12_gram596_left := by decide +kernel

private def box36653_12_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram596_run16 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram596_right : Option (Grid 11) := box36653_12_gram596_rightRows.map Grid.ofRows
private theorem box36653_12_gram596_right_eq : splitChild? row36653Orientation.signs box36653_12_gram596_run16 0 0 0 5 (162524551325042) true = box36653_12_gram596_right := by decide +kernel

private def box36653_12_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram596_left.bind (run row36653Orientation.signs 8 0x421042866453658240524051824142313240542032104286645365824081825081502150))).map Grid.toRows)
private def box36653_12_gram597_run0 : Option (Grid 11) := box36653_12_gram597_run0Rows.map Grid.ofRows
private theorem box36653_12_gram597_run0_eq : (box36653_12_gram596_left.bind (run row36653Orientation.signs 8 0x421042866453658240524051824142313240542032104286645365824081825081502150)) = box36653_12_gram597_run0 := by decide +kernel

private def box36653_12_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram597_run0.bind (run row36653Orientation.signs 8 0x4210428664536582405240518241423132405420))).map Grid.toRows)
private def box36653_12_gram597_run8 : Option (Grid 11) := box36653_12_gram597_run8Rows.map Grid.ofRows
private theorem box36653_12_gram597_run8_eq : (box36653_12_gram597_run0.bind (run row36653Orientation.signs 8 0x4210428664536582405240518241423132405420)) = box36653_12_gram597_run8 := by decide +kernel

private def box36653_12_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram597_run8.bind (run row36653Orientation.signs 2 0x42104286))).map Grid.toRows)
private def box36653_12_gram597_run16 : Option (Grid 11) := box36653_12_gram597_run16Rows.map Grid.ofRows
private theorem box36653_12_gram597_run16_eq : (box36653_12_gram597_run8.bind (run row36653Orientation.signs 2 0x42104286)) = box36653_12_gram597_run16 := by decide +kernel

private theorem box36653_12_gram597_run : box36653_12_gram596_left.bind (run row36653Orientation.signs 18 0x421042866453658240524051824142313240542032104286645365824081825081502150) = box36653_12_gram597_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x421042866453658240524051824142313240542032104286645365824081825081502150 box36653_12_gram597_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4210428664536582405240518241423132405420 box36653_12_gram597_run8_eq (box36653_12_gram597_run16_eq))

def box36653_12_gram597 : Tree 11 := .close 18 0x421042866453658240524051824142313240542032104286645365824081825081502150
private theorem box36653_12_gram597_checked : box36653_12_gram597.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram596_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram597_run (by decide +kernel)

private def box36653_12_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram596_right.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a18564536582408153803180825081502150))).map Grid.toRows)
private def box36653_12_gram598_run0 : Option (Grid 11) := box36653_12_gram598_run0Rows.map Grid.ofRows
private theorem box36653_12_gram598_run0_eq : (box36653_12_gram596_right.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a18564536582408153803180825081502150)) = box36653_12_gram598_run0 := by decide +kernel

private def box36653_12_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram598_run0.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a185))).map Grid.toRows)
private def box36653_12_gram598_run8 : Option (Grid 11) := box36653_12_gram598_run8Rows.map Grid.ofRows
private theorem box36653_12_gram598_run8_eq : (box36653_12_gram598_run0.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a185)) = box36653_12_gram598_run8 := by decide +kernel

private def box36653_12_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram598_run8.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a42132405420428664536582a152a241824153a8428664536582))).map Grid.toRows)
private def box36653_12_gram598_run16 : Option (Grid 11) := box36653_12_gram598_run16Rows.map Grid.ofRows
private theorem box36653_12_gram598_run16_eq : (box36653_12_gram598_run8.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a42132405420428664536582a152a241824153a8428664536582)) = box36653_12_gram598_run16 := by decide +kernel

private def box36653_12_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram598_run16.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a4213240542042866453))).map Grid.toRows)
private def box36653_12_gram598_run24 : Option (Grid 11) := box36653_12_gram598_run24Rows.map Grid.ofRows
private theorem box36653_12_gram598_run24_eq : (box36653_12_gram598_run16.bind (run row36653Orientation.signs 8 0x403242a14051a2413241a4213240542042866453)) = box36653_12_gram598_run24 := by decide +kernel

private def box36653_12_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram598_run24.bind (run row36653Orientation.signs 2 0x403242a1))).map Grid.toRows)
private def box36653_12_gram598_run32 : Option (Grid 11) := box36653_12_gram598_run32Rows.map Grid.ofRows
private theorem box36653_12_gram598_run32_eq : (box36653_12_gram598_run24.bind (run row36653Orientation.signs 2 0x403242a1)) = box36653_12_gram598_run32 := by decide +kernel

private theorem box36653_12_gram598_run : box36653_12_gram596_right.bind (run row36653Orientation.signs 34 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a18564536582408153803180825081502150) = box36653_12_gram598_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a18564536582408153803180825081502150 box36653_12_gram598_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a185 box36653_12_gram598_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x403242a14051a2413241a42132405420428664536582a152a241824153a8428664536582 box36653_12_gram598_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x403242a14051a2413241a4213240542042866453 box36653_12_gram598_run24_eq (box36653_12_gram598_run32_eq))))

def box36653_12_gram598 : Tree 11 := .close 34 0x403242a14051a2413241a42132405420428664536582a152a241824153a842866453658254a1824142314380a34032104286a18564536582408153803180825081502150
private theorem box36653_12_gram598_checked : box36653_12_gram598.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram596_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram598_run (by decide +kernel)

def box36653_12_gram596 : Tree 11 := .split 21 0x53a84385a38453a84385a384a05254a1538043805310421053a8a285a185a38440814380318082508150 0 5 (162524551325042) box36653_12_gram597 box36653_12_gram598
private theorem box36653_12_gram596_checked : box36653_12_gram596.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram595_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram596_run box36653_12_gram596_left_eq box36653_12_gram596_right_eq box36653_12_gram597_checked box36653_12_gram598_checked

private def box36653_12_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram595_right.bind (run row36653Orientation.signs 8 0x53a8a384438053203210608340833180))).map Grid.toRows)
private def box36653_12_gram599_run0 : Option (Grid 11) := box36653_12_gram599_run0Rows.map Grid.ofRows
private theorem box36653_12_gram599_run0_eq : (box36653_12_gram595_right.bind (run row36653Orientation.signs 8 0x53a8a384438053203210608340833180)) = box36653_12_gram599_run0 := by decide +kernel

private theorem box36653_12_gram599_run : box36653_12_gram595_right.bind (run row36653Orientation.signs 8 0x53a8a384438053203210608340833180) = box36653_12_gram599_run0 :=
  box36653_12_gram599_run0_eq

private def box36653_12_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram599_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram599_left : Option (Grid 11) := box36653_12_gram599_leftRows.map Grid.ofRows
private theorem box36653_12_gram599_left_eq : splitChild? row36653Orientation.signs box36653_12_gram599_run0 0 0 0 5 (162524551325042) false = box36653_12_gram599_left := by decide +kernel

private def box36653_12_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram599_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram599_right : Option (Grid 11) := box36653_12_gram599_rightRows.map Grid.ofRows
private theorem box36653_12_gram599_right_eq : splitChild? row36653Orientation.signs box36653_12_gram599_run0 0 0 0 5 (162524551325042) true = box36653_12_gram599_right := by decide +kernel

private def box36653_12_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram599_left.bind (run row36653Orientation.signs 8 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a18561846453658253803180825081502150))).map Grid.toRows)
private def box36653_12_gram600_run0 : Option (Grid 11) := box36653_12_gram600_run0Rows.map Grid.ofRows
private theorem box36653_12_gram600_run0_eq : (box36653_12_gram599_left.bind (run row36653Orientation.signs 8 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a18561846453658253803180825081502150)) = box36653_12_gram600_run0 := by decide +kernel

private def box36653_12_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram600_run0.bind (run row36653Orientation.signs 8 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a185))).map Grid.toRows)
private def box36653_12_gram600_run8 : Option (Grid 11) := box36653_12_gram600_run8Rows.map Grid.ofRows
private theorem box36653_12_gram600_run8_eq : (box36653_12_gram600_run0.bind (run row36653Orientation.signs 8 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a185)) = box36653_12_gram600_run8 := by decide +kernel

private def box36653_12_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram600_run8.bind (run row36653Orientation.signs 8 0x504240515431432153a842865463645365828241a3404286))).map Grid.toRows)
private def box36653_12_gram600_run16 : Option (Grid 11) := box36653_12_gram600_run16Rows.map Grid.ofRows
private theorem box36653_12_gram600_run16_eq : (box36653_12_gram600_run8.bind (run row36653Orientation.signs 8 0x504240515431432153a842865463645365828241a3404286)) = box36653_12_gram600_run16 := by decide +kernel

private def box36653_12_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram600_run16.bind (run row36653Orientation.signs 4 0x5042405154314321))).map Grid.toRows)
private def box36653_12_gram600_run24 : Option (Grid 11) := box36653_12_gram600_run24Rows.map Grid.ofRows
private theorem box36653_12_gram600_run24_eq : (box36653_12_gram600_run16.bind (run row36653Orientation.signs 4 0x5042405154314321)) = box36653_12_gram600_run24 := by decide +kernel

private theorem box36653_12_gram600_run : box36653_12_gram599_left.bind (run row36653Orientation.signs 28 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a18561846453658253803180825081502150) = box36653_12_gram600_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a18561846453658253803180825081502150 box36653_12_gram600_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a185 box36653_12_gram600_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x504240515431432153a842865463645365828241a3404286 box36653_12_gram600_run16_eq (box36653_12_gram600_run24_eq)))

def box36653_12_gram600 : Tree 11 := .close 28 0x504240515431432153a842865463645365828241a3404286a05242a16431612042104385a285a18561846453658253803180825081502150
private theorem box36653_12_gram600_checked : box36653_12_gram600.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram599_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram600_run (by decide +kernel)

private def box36653_12_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram599_right.bind (run row36653Orientation.signs 2 0x42102150))).map Grid.toRows)
private def box36653_12_gram601_run0 : Option (Grid 11) := box36653_12_gram601_run0Rows.map Grid.ofRows
private theorem box36653_12_gram601_run0_eq : (box36653_12_gram599_right.bind (run row36653Orientation.signs 2 0x42102150)) = box36653_12_gram601_run0 := by decide +kernel

private theorem box36653_12_gram601_run : box36653_12_gram599_right.bind (run row36653Orientation.signs 2 0x42102150) = box36653_12_gram601_run0 :=
  box36653_12_gram601_run0_eq

private def box36653_12_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram601_run0 0 0 0 8 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram601_left : Option (Grid 11) := box36653_12_gram601_leftRows.map Grid.ofRows
private theorem box36653_12_gram601_left_eq : splitChild? row36653Orientation.signs box36653_12_gram601_run0 0 0 0 8 (137670265682877) false = box36653_12_gram601_left := by decide +kernel

private def box36653_12_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram601_run0 0 0 0 8 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram601_right : Option (Grid 11) := box36653_12_gram601_rightRows.map Grid.ofRows
private theorem box36653_12_gram601_right_eq : splitChild? row36653Orientation.signs box36653_12_gram601_run0 0 0 0 8 (137670265682877) true = box36653_12_gram601_right := by decide +kernel

private def box36653_12_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram601_left.bind (run row36653Orientation.signs 8 0x3241432132404286438564536582408154315380318082508150))).map Grid.toRows)
private def box36653_12_gram602_run0 : Option (Grid 11) := box36653_12_gram602_run0Rows.map Grid.ofRows
private theorem box36653_12_gram602_run0_eq : (box36653_12_gram601_left.bind (run row36653Orientation.signs 8 0x3241432132404286438564536582408154315380318082508150)) = box36653_12_gram602_run0 := by decide +kernel

private def box36653_12_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram602_run0.bind (run row36653Orientation.signs 5 0x32414321324042864385))).map Grid.toRows)
private def box36653_12_gram602_run8 : Option (Grid 11) := box36653_12_gram602_run8Rows.map Grid.ofRows
private theorem box36653_12_gram602_run8_eq : (box36653_12_gram602_run0.bind (run row36653Orientation.signs 5 0x32414321324042864385)) = box36653_12_gram602_run8 := by decide +kernel

private theorem box36653_12_gram602_run : box36653_12_gram601_left.bind (run row36653Orientation.signs 13 0x3241432132404286438564536582408154315380318082508150) = box36653_12_gram602_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3241432132404286438564536582408154315380318082508150 box36653_12_gram602_run0_eq (box36653_12_gram602_run8_eq)

def box36653_12_gram602 : Tree 11 := .close 13 0x3241432132404286438564536582408154315380318082508150
private theorem box36653_12_gram602_checked : box36653_12_gram602.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram601_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram602_run (by decide +kernel)

private def box36653_12_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram601_right.bind (run row36653Orientation.signs 8 0x8542824154314231432153a842864385a35464536582543153804380318082508150))).map Grid.toRows)
private def box36653_12_gram603_run0 : Option (Grid 11) := box36653_12_gram603_run0Rows.map Grid.ofRows
private theorem box36653_12_gram603_run0_eq : (box36653_12_gram601_right.bind (run row36653Orientation.signs 8 0x8542824154314231432153a842864385a35464536582543153804380318082508150)) = box36653_12_gram603_run0 := by decide +kernel

private def box36653_12_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram603_run0.bind (run row36653Orientation.signs 8 0x8542824154314231432153a842864385a354))).map Grid.toRows)
private def box36653_12_gram603_run8 : Option (Grid 11) := box36653_12_gram603_run8Rows.map Grid.ofRows
private theorem box36653_12_gram603_run8_eq : (box36653_12_gram603_run0.bind (run row36653Orientation.signs 8 0x8542824154314231432153a842864385a354)) = box36653_12_gram603_run8 := by decide +kernel

private def box36653_12_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram603_run8.bind (run row36653Orientation.signs 1 0x8542))).map Grid.toRows)
private def box36653_12_gram603_run16 : Option (Grid 11) := box36653_12_gram603_run16Rows.map Grid.ofRows
private theorem box36653_12_gram603_run16_eq : (box36653_12_gram603_run8.bind (run row36653Orientation.signs 1 0x8542)) = box36653_12_gram603_run16 := by decide +kernel

private theorem box36653_12_gram603_run : box36653_12_gram601_right.bind (run row36653Orientation.signs 17 0x8542824154314231432153a842864385a35464536582543153804380318082508150) = box36653_12_gram603_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x8542824154314231432153a842864385a35464536582543153804380318082508150 box36653_12_gram603_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x8542824154314231432153a842864385a354 box36653_12_gram603_run8_eq (box36653_12_gram603_run16_eq))

def box36653_12_gram603 : Tree 11 := .close 17 0x8542824154314231432153a842864385a35464536582543153804380318082508150
private theorem box36653_12_gram603_checked : box36653_12_gram603.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram601_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram603_run (by decide +kernel)

def box36653_12_gram601 : Tree 11 := .split 2 0x42102150 0 8 (137670265682877) box36653_12_gram602 box36653_12_gram603
private theorem box36653_12_gram601_checked : box36653_12_gram601.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram599_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram601_run box36653_12_gram601_left_eq box36653_12_gram601_right_eq box36653_12_gram602_checked box36653_12_gram603_checked

def box36653_12_gram599 : Tree 11 := .split 8 0x53a8a384438053203210608340833180 0 5 (162524551325042) box36653_12_gram600 box36653_12_gram601
private theorem box36653_12_gram599_checked : box36653_12_gram599.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram595_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram599_run box36653_12_gram599_left_eq box36653_12_gram599_right_eq box36653_12_gram600_checked box36653_12_gram601_checked

def box36653_12_gram595 : Tree 11 := .split 0 0x0 0 8 (125243122861795) box36653_12_gram596 box36653_12_gram599
private theorem box36653_12_gram595_checked : box36653_12_gram595.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram594_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram595_run box36653_12_gram595_left_eq box36653_12_gram595_right_eq box36653_12_gram596_checked box36653_12_gram599_checked

private def box36653_12_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram594_right.bind (run row36653Orientation.signs 8 0x60526051652061206584618460434051548664856453534065205310604343803140405154a88150))).map Grid.toRows)
private def box36653_12_gram604_run0 : Option (Grid 11) := box36653_12_gram604_run0Rows.map Grid.ofRows
private theorem box36653_12_gram604_run0_eq : (box36653_12_gram594_right.bind (run row36653Orientation.signs 8 0x60526051652061206584618460434051548664856453534065205310604343803140405154a88150)) = box36653_12_gram604_run0 := by decide +kernel

private def box36653_12_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram604_run0.bind (run row36653Orientation.signs 8 0x605260516520612065846184604340515486648564535340))).map Grid.toRows)
private def box36653_12_gram604_run8 : Option (Grid 11) := box36653_12_gram604_run8Rows.map Grid.ofRows
private theorem box36653_12_gram604_run8_eq : (box36653_12_gram604_run0.bind (run row36653Orientation.signs 8 0x605260516520612065846184604340515486648564535340)) = box36653_12_gram604_run8 := by decide +kernel

private def box36653_12_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram604_run8.bind (run row36653Orientation.signs 4 0x6052605165206120))).map Grid.toRows)
private def box36653_12_gram604_run16 : Option (Grid 11) := box36653_12_gram604_run16Rows.map Grid.ofRows
private theorem box36653_12_gram604_run16_eq : (box36653_12_gram604_run8.bind (run row36653Orientation.signs 4 0x6052605165206120)) = box36653_12_gram604_run16 := by decide +kernel

private theorem box36653_12_gram604_run : box36653_12_gram594_right.bind (run row36653Orientation.signs 20 0x60526051652061206584618460434051548664856453534065205310604343803140405154a88150) = box36653_12_gram604_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x60526051652061206584618460434051548664856453534065205310604343803140405154a88150 box36653_12_gram604_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x605260516520612065846184604340515486648564535340 box36653_12_gram604_run8_eq (box36653_12_gram604_run16_eq))

def box36653_12_gram604 : Tree 11 := .close 20 0x60526051652061206584618460434051548664856453534065205310604343803140405154a88150
private theorem box36653_12_gram604_checked : box36653_12_gram604.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram594_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram604_run (by decide +kernel)

def box36653_12_gram594 : Tree 11 := .split 1 0x2150 5 8 (-25825980293136) box36653_12_gram595 box36653_12_gram604
private theorem box36653_12_gram594_checked : box36653_12_gram594.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram593_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram594_run box36653_12_gram594_left_eq box36653_12_gram594_right_eq box36653_12_gram595_checked box36653_12_gram604_checked

private def box36653_12_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram593_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram605_run0 : Option (Grid 11) := box36653_12_gram605_run0Rows.map Grid.ofRows
private theorem box36653_12_gram605_run0_eq : (box36653_12_gram593_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram605_run0 := by decide +kernel

private theorem box36653_12_gram605_run : box36653_12_gram593_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram605_run0 :=
  box36653_12_gram605_run0_eq

private def box36653_12_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram605_run0 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram605_left : Option (Grid 11) := box36653_12_gram605_leftRows.map Grid.ofRows
private theorem box36653_12_gram605_left_eq : splitChild? row36653Orientation.signs box36653_12_gram605_run0 0 0 5 8 (-25825980293136) false = box36653_12_gram605_left := by decide +kernel

private def box36653_12_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram605_run0 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram605_right : Option (Grid 11) := box36653_12_gram605_rightRows.map Grid.ofRows
private theorem box36653_12_gram605_right_eq : splitChild? row36653Orientation.signs box36653_12_gram605_run0 0 0 5 8 (-25825980293136) true = box36653_12_gram605_right := by decide +kernel

private theorem box36653_12_gram606_run : box36653_12_gram605_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram605_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram605_left

private def box36653_12_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram605_left 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram606_left : Option (Grid 11) := box36653_12_gram606_leftRows.map Grid.ofRows
private theorem box36653_12_gram606_left_eq : splitChild? row36653Orientation.signs box36653_12_gram605_left 0 0 0 8 (125243122861795) false = box36653_12_gram606_left := by decide +kernel

private def box36653_12_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram605_left 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram606_right : Option (Grid 11) := box36653_12_gram606_rightRows.map Grid.ofRows
private theorem box36653_12_gram606_right_eq : splitChild? row36653Orientation.signs box36653_12_gram605_left 0 0 0 8 (125243122861795) true = box36653_12_gram606_right := by decide +kernel

private def box36653_12_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram606_left.bind (run row36653Orientation.signs 4 0x4251531031808150))).map Grid.toRows)
private def box36653_12_gram607_run0 : Option (Grid 11) := box36653_12_gram607_run0Rows.map Grid.ofRows
private theorem box36653_12_gram607_run0_eq : (box36653_12_gram606_left.bind (run row36653Orientation.signs 4 0x4251531031808150)) = box36653_12_gram607_run0 := by decide +kernel

private theorem box36653_12_gram607_run : box36653_12_gram606_left.bind (run row36653Orientation.signs 4 0x4251531031808150) = box36653_12_gram607_run0 :=
  box36653_12_gram607_run0_eq

private def box36653_12_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram607_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram607_left : Option (Grid 11) := box36653_12_gram607_leftRows.map Grid.ofRows
private theorem box36653_12_gram607_left_eq : splitChild? row36653Orientation.signs box36653_12_gram607_run0 0 0 0 5 (187378836967208) false = box36653_12_gram607_left := by decide +kernel

private def box36653_12_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram607_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram607_right : Option (Grid 11) := box36653_12_gram607_rightRows.map Grid.ofRows
private theorem box36653_12_gram607_right_eq : splitChild? row36653Orientation.signs box36653_12_gram607_run0 0 0 0 5 (187378836967208) true = box36653_12_gram607_right := by decide +kernel

private def box36653_12_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram607_left.bind (run row36653Orientation.signs 8 0x4286645353a8a38454a14380a185658240815380825081502150))).map Grid.toRows)
private def box36653_12_gram608_run0 : Option (Grid 11) := box36653_12_gram608_run0Rows.map Grid.ofRows
private theorem box36653_12_gram608_run0_eq : (box36653_12_gram607_left.bind (run row36653Orientation.signs 8 0x4286645353a8a38454a14380a185658240815380825081502150)) = box36653_12_gram608_run0 := by decide +kernel

private def box36653_12_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram608_run0.bind (run row36653Orientation.signs 5 0x4286645353a8a38454a1))).map Grid.toRows)
private def box36653_12_gram608_run8 : Option (Grid 11) := box36653_12_gram608_run8Rows.map Grid.ofRows
private theorem box36653_12_gram608_run8_eq : (box36653_12_gram608_run0.bind (run row36653Orientation.signs 5 0x4286645353a8a38454a1)) = box36653_12_gram608_run8 := by decide +kernel

private theorem box36653_12_gram608_run : box36653_12_gram607_left.bind (run row36653Orientation.signs 13 0x4286645353a8a38454a14380a185658240815380825081502150) = box36653_12_gram608_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4286645353a8a38454a14380a185658240815380825081502150 box36653_12_gram608_run0_eq (box36653_12_gram608_run8_eq)

private def box36653_12_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram608_run8 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram608_left : Option (Grid 11) := box36653_12_gram608_leftRows.map Grid.ofRows
private theorem box36653_12_gram608_left_eq : splitChild? row36653Orientation.signs box36653_12_gram608_run8 0 0 0 8 (112815980040712) false = box36653_12_gram608_left := by decide +kernel

private def box36653_12_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram608_run8 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram608_right : Option (Grid 11) := box36653_12_gram608_rightRows.map Grid.ofRows
private theorem box36653_12_gram608_right_eq : splitChild? row36653Orientation.signs box36653_12_gram608_run8 0 0 0 8 (112815980040712) true = box36653_12_gram608_right := by decide +kernel

private def box36653_12_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram608_left.bind (run row36653Orientation.signs 8 0x4321438032404286645365824081318082508150))).map Grid.toRows)
private def box36653_12_gram609_run0 : Option (Grid 11) := box36653_12_gram609_run0Rows.map Grid.ofRows
private theorem box36653_12_gram609_run0_eq : (box36653_12_gram608_left.bind (run row36653Orientation.signs 8 0x4321438032404286645365824081318082508150)) = box36653_12_gram609_run0 := by decide +kernel

private def box36653_12_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram609_run0.bind (run row36653Orientation.signs 2 0x43214380))).map Grid.toRows)
private def box36653_12_gram609_run8 : Option (Grid 11) := box36653_12_gram609_run8Rows.map Grid.ofRows
private theorem box36653_12_gram609_run8_eq : (box36653_12_gram609_run0.bind (run row36653Orientation.signs 2 0x43214380)) = box36653_12_gram609_run8 := by decide +kernel

private theorem box36653_12_gram609_run : box36653_12_gram608_left.bind (run row36653Orientation.signs 10 0x4321438032404286645365824081318082508150) = box36653_12_gram609_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4321438032404286645365824081318082508150 box36653_12_gram609_run0_eq (box36653_12_gram609_run8_eq)

def box36653_12_gram609 : Tree 11 := .close 10 0x4321438032404286645365824081318082508150
private theorem box36653_12_gram609_checked : box36653_12_gram609.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram608_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram609_run (by decide +kernel)

private def box36653_12_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram608_right.bind (run row36653Orientation.signs 8 0x43214380324042866453658240818241423153804380318082508150))).map Grid.toRows)
private def box36653_12_gram610_run0 : Option (Grid 11) := box36653_12_gram610_run0Rows.map Grid.ofRows
private theorem box36653_12_gram610_run0_eq : (box36653_12_gram608_right.bind (run row36653Orientation.signs 8 0x43214380324042866453658240818241423153804380318082508150)) = box36653_12_gram610_run0 := by decide +kernel

private def box36653_12_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram610_run0.bind (run row36653Orientation.signs 6 0x432143803240428664536582))).map Grid.toRows)
private def box36653_12_gram610_run8 : Option (Grid 11) := box36653_12_gram610_run8Rows.map Grid.ofRows
private theorem box36653_12_gram610_run8_eq : (box36653_12_gram610_run0.bind (run row36653Orientation.signs 6 0x432143803240428664536582)) = box36653_12_gram610_run8 := by decide +kernel

private theorem box36653_12_gram610_run : box36653_12_gram608_right.bind (run row36653Orientation.signs 14 0x43214380324042866453658240818241423153804380318082508150) = box36653_12_gram610_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x43214380324042866453658240818241423153804380318082508150 box36653_12_gram610_run0_eq (box36653_12_gram610_run8_eq)

def box36653_12_gram610 : Tree 11 := .close 14 0x43214380324042866453658240818241423153804380318082508150
private theorem box36653_12_gram610_checked : box36653_12_gram610.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram608_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram610_run (by decide +kernel)

def box36653_12_gram608 : Tree 11 := .split 13 0x4286645353a8a38454a14380a185658240815380825081502150 0 8 (112815980040712) box36653_12_gram609 box36653_12_gram610
private theorem box36653_12_gram608_checked : box36653_12_gram608.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram607_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram608_run box36653_12_gram608_left_eq box36653_12_gram608_right_eq box36653_12_gram609_checked box36653_12_gram610_checked

private def box36653_12_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram607_right.bind (run row36653Orientation.signs 5 0x405154a1a18581502150))).map Grid.toRows)
private def box36653_12_gram611_run0 : Option (Grid 11) := box36653_12_gram611_run0Rows.map Grid.ofRows
private theorem box36653_12_gram611_run0_eq : (box36653_12_gram607_right.bind (run row36653Orientation.signs 5 0x405154a1a18581502150)) = box36653_12_gram611_run0 := by decide +kernel

private theorem box36653_12_gram611_run : box36653_12_gram607_right.bind (run row36653Orientation.signs 5 0x405154a1a18581502150) = box36653_12_gram611_run0 :=
  box36653_12_gram611_run0_eq

private def box36653_12_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram611_run0 0 0 0 8 (112815980040712) false).map Grid.toRows)
private def box36653_12_gram611_left : Option (Grid 11) := box36653_12_gram611_leftRows.map Grid.ofRows
private theorem box36653_12_gram611_left_eq : splitChild? row36653Orientation.signs box36653_12_gram611_run0 0 0 0 8 (112815980040712) false = box36653_12_gram611_left := by decide +kernel

private def box36653_12_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram611_run0 0 0 0 8 (112815980040712) true).map Grid.toRows)
private def box36653_12_gram611_right : Option (Grid 11) := box36653_12_gram611_rightRows.map Grid.ofRows
private theorem box36653_12_gram611_right_eq : splitChild? row36653Orientation.signs box36653_12_gram611_run0 0 0 0 8 (112815980040712) true = box36653_12_gram611_right := by decide +kernel

private def box36653_12_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram611_left.bind (run row36653Orientation.signs 8 0x21a5a28521a421848253a142a2413241423143804286a285a18564536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram612_run0 : Option (Grid 11) := box36653_12_gram612_run0Rows.map Grid.ofRows
private theorem box36653_12_gram612_run0_eq : (box36653_12_gram611_left.bind (run row36653Orientation.signs 8 0x21a5a28521a421848253a142a2413241423143804286a285a18564536582408153804380318082508150)) = box36653_12_gram612_run0 := by decide +kernel

private def box36653_12_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram612_run0.bind (run row36653Orientation.signs 8 0x21a5a28521a421848253a142a2413241423143804286a285a185))).map Grid.toRows)
private def box36653_12_gram612_run8 : Option (Grid 11) := box36653_12_gram612_run8Rows.map Grid.ofRows
private theorem box36653_12_gram612_run8_eq : (box36653_12_gram612_run0.bind (run row36653Orientation.signs 8 0x21a5a28521a421848253a142a2413241423143804286a285a185)) = box36653_12_gram612_run8 := by decide +kernel

private def box36653_12_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram612_run8.bind (run row36653Orientation.signs 5 0x21a5a28521a421848253))).map Grid.toRows)
private def box36653_12_gram612_run16 : Option (Grid 11) := box36653_12_gram612_run16Rows.map Grid.ofRows
private theorem box36653_12_gram612_run16_eq : (box36653_12_gram612_run8.bind (run row36653Orientation.signs 5 0x21a5a28521a421848253)) = box36653_12_gram612_run16 := by decide +kernel

private theorem box36653_12_gram612_run : box36653_12_gram611_left.bind (run row36653Orientation.signs 21 0x21a5a28521a421848253a142a2413241423143804286a285a18564536582408153804380318082508150) = box36653_12_gram612_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x21a5a28521a421848253a142a2413241423143804286a285a18564536582408153804380318082508150 box36653_12_gram612_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x21a5a28521a421848253a142a2413241423143804286a285a185 box36653_12_gram612_run8_eq (box36653_12_gram612_run16_eq))

def box36653_12_gram612 : Tree 11 := .close 21 0x21a5a28521a421848253a142a2413241423143804286a285a18564536582408153804380318082508150
private theorem box36653_12_gram612_checked : box36653_12_gram612.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram611_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram612_run (by decide +kernel)

private def box36653_12_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram611_right.bind (run row36653Orientation.signs 8 0x81438142314243213210428664536582543142315380438031808250))).map Grid.toRows)
private def box36653_12_gram613_run0 : Option (Grid 11) := box36653_12_gram613_run0Rows.map Grid.ofRows
private theorem box36653_12_gram613_run0_eq : (box36653_12_gram611_right.bind (run row36653Orientation.signs 8 0x81438142314243213210428664536582543142315380438031808250)) = box36653_12_gram613_run0 := by decide +kernel

private def box36653_12_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram613_run0.bind (run row36653Orientation.signs 6 0x814381423142432132104286))).map Grid.toRows)
private def box36653_12_gram613_run8 : Option (Grid 11) := box36653_12_gram613_run8Rows.map Grid.ofRows
private theorem box36653_12_gram613_run8_eq : (box36653_12_gram613_run0.bind (run row36653Orientation.signs 6 0x814381423142432132104286)) = box36653_12_gram613_run8 := by decide +kernel

private theorem box36653_12_gram613_run : box36653_12_gram611_right.bind (run row36653Orientation.signs 14 0x81438142314243213210428664536582543142315380438031808250) = box36653_12_gram613_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x81438142314243213210428664536582543142315380438031808250 box36653_12_gram613_run0_eq (box36653_12_gram613_run8_eq)

def box36653_12_gram613 : Tree 11 := .close 14 0x81438142314243213210428664536582543142315380438031808250
private theorem box36653_12_gram613_checked : box36653_12_gram613.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram611_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram613_run (by decide +kernel)

def box36653_12_gram611 : Tree 11 := .split 5 0x405154a1a18581502150 0 8 (112815980040712) box36653_12_gram612 box36653_12_gram613
private theorem box36653_12_gram611_checked : box36653_12_gram611.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram607_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram611_run box36653_12_gram611_left_eq box36653_12_gram611_right_eq box36653_12_gram612_checked box36653_12_gram613_checked

def box36653_12_gram607 : Tree 11 := .split 4 0x4251531031808150 0 5 (187378836967208) box36653_12_gram608 box36653_12_gram611
private theorem box36653_12_gram607_checked : box36653_12_gram607.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram606_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram607_run box36653_12_gram607_left_eq box36653_12_gram607_right_eq box36653_12_gram608_checked box36653_12_gram611_checked

private def box36653_12_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram606_right.bind (run row36653Orientation.signs 8 0x81303120648343804210608340833180))).map Grid.toRows)
private def box36653_12_gram614_run0 : Option (Grid 11) := box36653_12_gram614_run0Rows.map Grid.ofRows
private theorem box36653_12_gram614_run0_eq : (box36653_12_gram606_right.bind (run row36653Orientation.signs 8 0x81303120648343804210608340833180)) = box36653_12_gram614_run0 := by decide +kernel

private theorem box36653_12_gram614_run : box36653_12_gram606_right.bind (run row36653Orientation.signs 8 0x81303120648343804210608340833180) = box36653_12_gram614_run0 :=
  box36653_12_gram614_run0_eq

private def box36653_12_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram614_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram614_left : Option (Grid 11) := box36653_12_gram614_leftRows.map Grid.ofRows
private theorem box36653_12_gram614_left_eq : splitChild? row36653Orientation.signs box36653_12_gram614_run0 0 0 0 5 (187378836967208) false = box36653_12_gram614_left := by decide +kernel

private def box36653_12_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram614_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram614_right : Option (Grid 11) := box36653_12_gram614_rightRows.map Grid.ofRows
private theorem box36653_12_gram614_right_eq : splitChild? row36653Orientation.signs box36653_12_gram614_run0 0 0 0 5 (187378836967208) true = box36653_12_gram614_right := by decide +kernel

private def box36653_12_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram614_left.bind (run row36653Orientation.signs 8 0xa3846184405164316184612031208150215054105310))).map Grid.toRows)
private def box36653_12_gram615_run0 : Option (Grid 11) := box36653_12_gram615_run0Rows.map Grid.ofRows
private theorem box36653_12_gram615_run0_eq : (box36653_12_gram614_left.bind (run row36653Orientation.signs 8 0xa3846184405164316184612031208150215054105310)) = box36653_12_gram615_run0 := by decide +kernel

private def box36653_12_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram615_run0.bind (run row36653Orientation.signs 3 0xa38461844051))).map Grid.toRows)
private def box36653_12_gram615_run8 : Option (Grid 11) := box36653_12_gram615_run8Rows.map Grid.ofRows
private theorem box36653_12_gram615_run8_eq : (box36653_12_gram615_run0.bind (run row36653Orientation.signs 3 0xa38461844051)) = box36653_12_gram615_run8 := by decide +kernel

private theorem box36653_12_gram615_run : box36653_12_gram614_left.bind (run row36653Orientation.signs 11 0xa3846184405164316184612031208150215054105310) = box36653_12_gram615_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa3846184405164316184612031208150215054105310 box36653_12_gram615_run0_eq (box36653_12_gram615_run8_eq)

private def box36653_12_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram615_run8 0 0 0 8 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram615_left : Option (Grid 11) := box36653_12_gram615_leftRows.map Grid.ofRows
private theorem box36653_12_gram615_left_eq : splitChild? row36653Orientation.signs box36653_12_gram615_run8 0 0 0 8 (137670265682877) false = box36653_12_gram615_left := by decide +kernel

private def box36653_12_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram615_run8 0 0 0 8 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram615_right : Option (Grid 11) := box36653_12_gram615_rightRows.map Grid.ofRows
private theorem box36653_12_gram615_right_eq : splitChild? row36653Orientation.signs box36653_12_gram615_run8 0 0 0 8 (137670265682877) true = box36653_12_gram615_right := by decide +kernel

private def box36653_12_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram615_left.bind (run row36653Orientation.signs 8 0x108282414231428643856431543153804380318082508150))).map Grid.toRows)
private def box36653_12_gram616_run0 : Option (Grid 11) := box36653_12_gram616_run0Rows.map Grid.ofRows
private theorem box36653_12_gram616_run0_eq : (box36653_12_gram615_left.bind (run row36653Orientation.signs 8 0x108282414231428643856431543153804380318082508150)) = box36653_12_gram616_run0 := by decide +kernel

private def box36653_12_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram616_run0.bind (run row36653Orientation.signs 4 0x1082824142314286))).map Grid.toRows)
private def box36653_12_gram616_run8 : Option (Grid 11) := box36653_12_gram616_run8Rows.map Grid.ofRows
private theorem box36653_12_gram616_run8_eq : (box36653_12_gram616_run0.bind (run row36653Orientation.signs 4 0x1082824142314286)) = box36653_12_gram616_run8 := by decide +kernel

private theorem box36653_12_gram616_run : box36653_12_gram615_left.bind (run row36653Orientation.signs 12 0x108282414231428643856431543153804380318082508150) = box36653_12_gram616_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x108282414231428643856431543153804380318082508150 box36653_12_gram616_run0_eq (box36653_12_gram616_run8_eq)

def box36653_12_gram616 : Tree 11 := .close 12 0x108282414231428643856431543153804380318082508150
private theorem box36653_12_gram616_checked : box36653_12_gram616.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram615_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram616_run (by decide +kernel)

private def box36653_12_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram615_right.bind (run row36653Orientation.signs 8 0x6341432132603160612042864385614360523261653164315431438053a8a3544083614365824051643154315380438031808250))).map Grid.toRows)
private def box36653_12_gram617_run0 : Option (Grid 11) := box36653_12_gram617_run0Rows.map Grid.ofRows
private theorem box36653_12_gram617_run0_eq : (box36653_12_gram615_right.bind (run row36653Orientation.signs 8 0x6341432132603160612042864385614360523261653164315431438053a8a3544083614365824051643154315380438031808250)) = box36653_12_gram617_run0 := by decide +kernel

private def box36653_12_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram617_run0.bind (run row36653Orientation.signs 8 0x6341432132603160612042864385614360523261653164315431438053a8a35440836143))).map Grid.toRows)
private def box36653_12_gram617_run8 : Option (Grid 11) := box36653_12_gram617_run8Rows.map Grid.ofRows
private theorem box36653_12_gram617_run8_eq : (box36653_12_gram617_run0.bind (run row36653Orientation.signs 8 0x6341432132603160612042864385614360523261653164315431438053a8a35440836143)) = box36653_12_gram617_run8 := by decide +kernel

private def box36653_12_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram617_run8.bind (run row36653Orientation.signs 8 0x6341432132603160612042864385614360523261))).map Grid.toRows)
private def box36653_12_gram617_run16 : Option (Grid 11) := box36653_12_gram617_run16Rows.map Grid.ofRows
private theorem box36653_12_gram617_run16_eq : (box36653_12_gram617_run8.bind (run row36653Orientation.signs 8 0x6341432132603160612042864385614360523261)) = box36653_12_gram617_run16 := by decide +kernel

private def box36653_12_gram617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram617_run16.bind (run row36653Orientation.signs 2 0x63414321))).map Grid.toRows)
private def box36653_12_gram617_run24 : Option (Grid 11) := box36653_12_gram617_run24Rows.map Grid.ofRows
private theorem box36653_12_gram617_run24_eq : (box36653_12_gram617_run16.bind (run row36653Orientation.signs 2 0x63414321)) = box36653_12_gram617_run24 := by decide +kernel

private theorem box36653_12_gram617_run : box36653_12_gram615_right.bind (run row36653Orientation.signs 26 0x6341432132603160612042864385614360523261653164315431438053a8a3544083614365824051643154315380438031808250) = box36653_12_gram617_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x6341432132603160612042864385614360523261653164315431438053a8a3544083614365824051643154315380438031808250 box36653_12_gram617_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x6341432132603160612042864385614360523261653164315431438053a8a35440836143 box36653_12_gram617_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6341432132603160612042864385614360523261 box36653_12_gram617_run16_eq (box36653_12_gram617_run24_eq)))

def box36653_12_gram617 : Tree 11 := .close 26 0x6341432132603160612042864385614360523261653164315431438053a8a3544083614365824051643154315380438031808250
private theorem box36653_12_gram617_checked : box36653_12_gram617.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram615_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram617_run (by decide +kernel)

def box36653_12_gram615 : Tree 11 := .split 11 0xa3846184405164316184612031208150215054105310 0 8 (137670265682877) box36653_12_gram616 box36653_12_gram617
private theorem box36653_12_gram615_checked : box36653_12_gram615.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram614_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram615_run box36653_12_gram615_left_eq box36653_12_gram615_right_eq box36653_12_gram616_checked box36653_12_gram617_checked

private def box36653_12_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram614_right.bind (run row36653Orientation.signs 8 0x61846431438061203120618440518150215054105310))).map Grid.toRows)
private def box36653_12_gram618_run0 : Option (Grid 11) := box36653_12_gram618_run0Rows.map Grid.ofRows
private theorem box36653_12_gram618_run0_eq : (box36653_12_gram614_right.bind (run row36653Orientation.signs 8 0x61846431438061203120618440518150215054105310)) = box36653_12_gram618_run0 := by decide +kernel

private def box36653_12_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram618_run0.bind (run row36653Orientation.signs 3 0x618464314380))).map Grid.toRows)
private def box36653_12_gram618_run8 : Option (Grid 11) := box36653_12_gram618_run8Rows.map Grid.ofRows
private theorem box36653_12_gram618_run8_eq : (box36653_12_gram618_run0.bind (run row36653Orientation.signs 3 0x618464314380)) = box36653_12_gram618_run8 := by decide +kernel

private theorem box36653_12_gram618_run : box36653_12_gram614_right.bind (run row36653Orientation.signs 11 0x61846431438061203120618440518150215054105310) = box36653_12_gram618_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846431438061203120618440518150215054105310 box36653_12_gram618_run0_eq (box36653_12_gram618_run8_eq)

private def box36653_12_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram618_run8 0 0 0 8 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram618_left : Option (Grid 11) := box36653_12_gram618_leftRows.map Grid.ofRows
private theorem box36653_12_gram618_left_eq : splitChild? row36653Orientation.signs box36653_12_gram618_run8 0 0 0 8 (137670265682877) false = box36653_12_gram618_left := by decide +kernel

private def box36653_12_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram618_run8 0 0 0 8 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram618_right : Option (Grid 11) := box36653_12_gram618_rightRows.map Grid.ofRows
private theorem box36653_12_gram618_right_eq : splitChild? row36653Orientation.signs box36653_12_gram618_run8 0 0 0 8 (137670265682877) true = box36653_12_gram618_right := by decide +kernel

private def box36653_12_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram618_left.bind (run row36653Orientation.signs 8 0x5041548040834321321042866431438031808250))).map Grid.toRows)
private def box36653_12_gram619_run0 : Option (Grid 11) := box36653_12_gram619_run0Rows.map Grid.ofRows
private theorem box36653_12_gram619_run0_eq : (box36653_12_gram618_left.bind (run row36653Orientation.signs 8 0x5041548040834321321042866431438031808250)) = box36653_12_gram619_run0 := by decide +kernel

private def box36653_12_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram619_run0.bind (run row36653Orientation.signs 2 0x50415480))).map Grid.toRows)
private def box36653_12_gram619_run8 : Option (Grid 11) := box36653_12_gram619_run8Rows.map Grid.ofRows
private theorem box36653_12_gram619_run8_eq : (box36653_12_gram619_run0.bind (run row36653Orientation.signs 2 0x50415480)) = box36653_12_gram619_run8 := by decide +kernel

private theorem box36653_12_gram619_run : box36653_12_gram618_left.bind (run row36653Orientation.signs 10 0x5041548040834321321042866431438031808250) = box36653_12_gram619_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5041548040834321321042866431438031808250 box36653_12_gram619_run0_eq (box36653_12_gram619_run8_eq)

def box36653_12_gram619 : Tree 11 := .close 10 0x5041548040834321321042866431438031808250
private theorem box36653_12_gram619_checked : box36653_12_gram619.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram618_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram619_run (by decide +kernel)

private def box36653_12_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram618_right.bind (run row36653Orientation.signs 8 0x64314380316061204063614360524380652065844083605240516431543165805380438031808150))).map Grid.toRows)
private def box36653_12_gram620_run0 : Option (Grid 11) := box36653_12_gram620_run0Rows.map Grid.ofRows
private theorem box36653_12_gram620_run0_eq : (box36653_12_gram618_right.bind (run row36653Orientation.signs 8 0x64314380316061204063614360524380652065844083605240516431543165805380438031808150)) = box36653_12_gram620_run0 := by decide +kernel

private def box36653_12_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram620_run0.bind (run row36653Orientation.signs 8 0x643143803160612040636143605243806520658440836052))).map Grid.toRows)
private def box36653_12_gram620_run8 : Option (Grid 11) := box36653_12_gram620_run8Rows.map Grid.ofRows
private theorem box36653_12_gram620_run8_eq : (box36653_12_gram620_run0.bind (run row36653Orientation.signs 8 0x643143803160612040636143605243806520658440836052)) = box36653_12_gram620_run8 := by decide +kernel

private def box36653_12_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram620_run8.bind (run row36653Orientation.signs 4 0x6431438031606120))).map Grid.toRows)
private def box36653_12_gram620_run16 : Option (Grid 11) := box36653_12_gram620_run16Rows.map Grid.ofRows
private theorem box36653_12_gram620_run16_eq : (box36653_12_gram620_run8.bind (run row36653Orientation.signs 4 0x6431438031606120)) = box36653_12_gram620_run16 := by decide +kernel

private theorem box36653_12_gram620_run : box36653_12_gram618_right.bind (run row36653Orientation.signs 20 0x64314380316061204063614360524380652065844083605240516431543165805380438031808150) = box36653_12_gram620_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x64314380316061204063614360524380652065844083605240516431543165805380438031808150 box36653_12_gram620_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x643143803160612040636143605243806520658440836052 box36653_12_gram620_run8_eq (box36653_12_gram620_run16_eq))

def box36653_12_gram620 : Tree 11 := .close 20 0x64314380316061204063614360524380652065844083605240516431543165805380438031808150
private theorem box36653_12_gram620_checked : box36653_12_gram620.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram618_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram620_run (by decide +kernel)

def box36653_12_gram618 : Tree 11 := .split 11 0x61846431438061203120618440518150215054105310 0 8 (137670265682877) box36653_12_gram619 box36653_12_gram620
private theorem box36653_12_gram618_checked : box36653_12_gram618.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram614_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram618_run box36653_12_gram618_left_eq box36653_12_gram618_right_eq box36653_12_gram619_checked box36653_12_gram620_checked

def box36653_12_gram614 : Tree 11 := .split 8 0x81303120648343804210608340833180 0 5 (187378836967208) box36653_12_gram615 box36653_12_gram618
private theorem box36653_12_gram614_checked : box36653_12_gram614.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram606_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram614_run box36653_12_gram614_left_eq box36653_12_gram614_right_eq box36653_12_gram615_checked box36653_12_gram618_checked

def box36653_12_gram606 : Tree 11 := .split 0 0x0 0 8 (125243122861795) box36653_12_gram607 box36653_12_gram614
private theorem box36653_12_gram606_checked : box36653_12_gram606.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram605_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram606_run box36653_12_gram606_left_eq box36653_12_gram606_right_eq box36653_12_gram607_checked box36653_12_gram614_checked

private def box36653_12_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram605_right.bind (run row36653Orientation.signs 8 0x50626051652061206584618460436052405154866485645353805340814065205310604343803140405154a8))).map Grid.toRows)
private def box36653_12_gram621_run0 : Option (Grid 11) := box36653_12_gram621_run0Rows.map Grid.ofRows
private theorem box36653_12_gram621_run0_eq : (box36653_12_gram605_right.bind (run row36653Orientation.signs 8 0x50626051652061206584618460436052405154866485645353805340814065205310604343803140405154a8)) = box36653_12_gram621_run0 := by decide +kernel

private def box36653_12_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram621_run0.bind (run row36653Orientation.signs 8 0x50626051652061206584618460436052405154866485645353805340))).map Grid.toRows)
private def box36653_12_gram621_run8 : Option (Grid 11) := box36653_12_gram621_run8Rows.map Grid.ofRows
private theorem box36653_12_gram621_run8_eq : (box36653_12_gram621_run0.bind (run row36653Orientation.signs 8 0x50626051652061206584618460436052405154866485645353805340)) = box36653_12_gram621_run8 := by decide +kernel

private def box36653_12_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram621_run8.bind (run row36653Orientation.signs 6 0x506260516520612065846184))).map Grid.toRows)
private def box36653_12_gram621_run16 : Option (Grid 11) := box36653_12_gram621_run16Rows.map Grid.ofRows
private theorem box36653_12_gram621_run16_eq : (box36653_12_gram621_run8.bind (run row36653Orientation.signs 6 0x506260516520612065846184)) = box36653_12_gram621_run16 := by decide +kernel

private theorem box36653_12_gram621_run : box36653_12_gram605_right.bind (run row36653Orientation.signs 22 0x50626051652061206584618460436052405154866485645353805340814065205310604343803140405154a8) = box36653_12_gram621_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x50626051652061206584618460436052405154866485645353805340814065205310604343803140405154a8 box36653_12_gram621_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x50626051652061206584618460436052405154866485645353805340 box36653_12_gram621_run8_eq (box36653_12_gram621_run16_eq))

def box36653_12_gram621 : Tree 11 := .close 22 0x50626051652061206584618460436052405154866485645353805340814065205310604343803140405154a8
private theorem box36653_12_gram621_checked : box36653_12_gram621.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram605_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram621_run (by decide +kernel)

def box36653_12_gram605 : Tree 11 := .split 1 0x2150 5 8 (-25825980293136) box36653_12_gram606 box36653_12_gram621
private theorem box36653_12_gram605_checked : box36653_12_gram605.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram593_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram605_run box36653_12_gram605_left_eq box36653_12_gram605_right_eq box36653_12_gram606_checked box36653_12_gram621_checked

def box36653_12_gram593 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram594 box36653_12_gram605
theorem box36653_12_gram593_checked : box36653_12_gram593.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram547_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram593_run box36653_12_gram593_left_eq box36653_12_gram593_right_eq box36653_12_gram594_checked box36653_12_gram605_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
