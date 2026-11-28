module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram331_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram332_run0 : Option (Grid 11) := box36653_13_gram332_run0Rows.map Grid.ofRows
private theorem box36653_13_gram332_run0_eq : (box36653_13_gram331_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram332_run0 := by decide +kernel

private theorem box36653_13_gram332_run : box36653_13_gram331_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram332_run0 :=
  box36653_13_gram332_run0_eq

private def box36653_13_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram332_run0 0 0 5 8 (-51702171059240) false).map Grid.toRows)
private def box36653_13_gram332_left : Option (Grid 11) := box36653_13_gram332_leftRows.map Grid.ofRows
private theorem box36653_13_gram332_left_eq : splitChild? row36653Orientation.signs box36653_13_gram332_run0 0 0 5 8 (-51702171059240) false = box36653_13_gram332_left := by decide +kernel

private def box36653_13_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram332_run0 0 0 5 8 (-51702171059240) true).map Grid.toRows)
private def box36653_13_gram332_right : Option (Grid 11) := box36653_13_gram332_rightRows.map Grid.ofRows
private theorem box36653_13_gram332_right_eq : splitChild? row36653Orientation.signs box36653_13_gram332_run0 0 0 5 8 (-51702171059240) true = box36653_13_gram332_right := by decide +kernel

private def box36653_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram332_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram333_run0 : Option (Grid 11) := box36653_13_gram333_run0Rows.map Grid.ofRows
private theorem box36653_13_gram333_run0_eq : (box36653_13_gram332_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram333_run0 := by decide +kernel

private theorem box36653_13_gram333_run : box36653_13_gram332_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram333_run0 :=
  box36653_13_gram333_run0_eq

private def box36653_13_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram333_run0 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram333_left : Option (Grid 11) := box36653_13_gram333_leftRows.map Grid.ofRows
private theorem box36653_13_gram333_left_eq : splitChild? row36653Orientation.signs box36653_13_gram333_run0 0 0 0 8 (51702171059239) false = box36653_13_gram333_left := by decide +kernel

private def box36653_13_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram333_run0 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram333_right : Option (Grid 11) := box36653_13_gram333_rightRows.map Grid.ofRows
private theorem box36653_13_gram333_right_eq : splitChild? row36653Orientation.signs box36653_13_gram333_run0 0 0 0 8 (51702171059239) true = box36653_13_gram333_right := by decide +kernel

private def box36653_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram333_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_13_gram334_run0 : Option (Grid 11) := box36653_13_gram334_run0Rows.map Grid.ofRows
private theorem box36653_13_gram334_run0_eq : (box36653_13_gram333_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_13_gram334_run0 := by decide +kernel

private theorem box36653_13_gram334_run : box36653_13_gram333_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_13_gram334_run0 :=
  box36653_13_gram334_run0_eq

private def box36653_13_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram334_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram334_left : Option (Grid 11) := box36653_13_gram334_leftRows.map Grid.ofRows
private theorem box36653_13_gram334_left_eq : splitChild? row36653Orientation.signs box36653_13_gram334_run0 0 0 0 5 (125969007956762) false = box36653_13_gram334_left := by decide +kernel

private def box36653_13_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram334_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram334_right : Option (Grid 11) := box36653_13_gram334_rightRows.map Grid.ofRows
private theorem box36653_13_gram334_right_eq : splitChild? row36653Orientation.signs box36653_13_gram334_run0 0 0 0 5 (125969007956762) true = box36653_13_gram334_right := by decide +kernel

private def box36653_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram334_left.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210a08560856582a0523180825081502150))).map Grid.toRows)
private def box36653_13_gram335_run0 : Option (Grid 11) := box36653_13_gram335_run0Rows.map Grid.ofRows
private theorem box36653_13_gram335_run0_eq : (box36653_13_gram334_left.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210a08560856582a0523180825081502150)) = box36653_13_gram335_run0 := by decide +kernel

private def box36653_13_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram335_run0.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210))).map Grid.toRows)
private def box36653_13_gram335_run8 : Option (Grid 11) := box36653_13_gram335_run8Rows.map Grid.ofRows
private theorem box36653_13_gram335_run8_eq : (box36653_13_gram335_run0.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210)) = box36653_13_gram335_run8 := by decide +kernel

private def box36653_13_gram335_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram335_run8.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8))).map Grid.toRows)
private def box36653_13_gram335_run16 : Option (Grid 11) := box36653_13_gram335_run16Rows.map Grid.ofRows
private theorem box36653_13_gram335_run16_eq : (box36653_13_gram335_run8.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8)) = box36653_13_gram335_run16 := by decide +kernel

private def box36653_13_gram335_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram335_run16.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152))).map Grid.toRows)
private def box36653_13_gram335_run24 : Option (Grid 11) := box36653_13_gram335_run24Rows.map Grid.ofRows
private theorem box36653_13_gram335_run24_eq : (box36653_13_gram335_run16.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152)) = box36653_13_gram335_run24 := by decide +kernel

private def box36653_13_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram335_run24.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a16561846453605365325320))).map Grid.toRows)
private def box36653_13_gram335_run32 : Option (Grid 11) := box36653_13_gram335_run32Rows.map Grid.ofRows
private theorem box36653_13_gram335_run32_eq : (box36653_13_gram335_run24.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a16561846453605365325320)) = box36653_13_gram335_run32 := by decide +kernel

private def box36653_13_gram335_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram335_run32.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1))).map Grid.toRows)
private def box36653_13_gram335_run40 : Option (Grid 11) := box36653_13_gram335_run40Rows.map Grid.ofRows
private theorem box36653_13_gram335_run40_eq : (box36653_13_gram335_run32.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1)) = box36653_13_gram335_run40 := by decide +kernel

private def box36653_13_gram335_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram335_run40.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a1605121306120))).map Grid.toRows)
private def box36653_13_gram335_run48 : Option (Grid 11) := box36653_13_gram335_run48Rows.map Grid.ofRows
private theorem box36653_13_gram335_run48_eq : (box36653_13_gram335_run40.bind (run row36653Orientation.signs 8 0xa6416120a685a16561a46532603264a1605121306120)) = box36653_13_gram335_run48 := by decide +kernel

private def box36653_13_gram335_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram335_run48.bind (run row36653Orientation.signs 3 0xa6416120a685))).map Grid.toRows)
private def box36653_13_gram335_run56 : Option (Grid 11) := box36653_13_gram335_run56Rows.map Grid.ofRows
private theorem box36653_13_gram335_run56_eq : (box36653_13_gram335_run48.bind (run row36653Orientation.signs 3 0xa6416120a685)) = box36653_13_gram335_run56 := by decide +kernel

private theorem box36653_13_gram335_run : box36653_13_gram334_left.bind (run row36653Orientation.signs 59 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210a08560856582a0523180825081502150) = box36653_13_gram335_run56 :=
  run_from_eq row36653Orientation.signs 8 51 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210a08560856582a0523180825081502150 box36653_13_gram335_run0_eq (run_from_eq row36653Orientation.signs 8 43 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210 box36653_13_gram335_run8_eq (run_from_eq row36653Orientation.signs 8 35 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8 box36653_13_gram335_run16_eq (run_from_eq row36653Orientation.signs 8 27 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152 box36653_13_gram335_run24_eq (run_from_eq row36653Orientation.signs 8 19 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a16561846453605365325320 box36653_13_gram335_run32_eq (run_from_eq row36653Orientation.signs 8 11 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1 box36653_13_gram335_run40_eq (run_from_eq row36653Orientation.signs 8 3 0xa6416120a685a16561a46532603264a1605121306120 box36653_13_gram335_run48_eq (box36653_13_gram335_run56_eq)))))))

def box36653_13_gram335 : Tree 11 := .close 59 0xa6416120a685a16561a46532603264a16051213061203210a6856385a165316561a4653264a1a6856385a1656184645360536532532061203210a6856532315053a8a3653152653253a8a3656520a6856085652053a8608554a1a380a1806520532031203210a08560856582a0523180825081502150
private theorem box36653_13_gram335_checked : box36653_13_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram334_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram335_run (by decide +kernel)

private def box36653_13_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram334_right.bind (run row36653Orientation.signs 8 0x6085652060856582a052405182502150))).map Grid.toRows)
private def box36653_13_gram336_run0 : Option (Grid 11) := box36653_13_gram336_run0Rows.map Grid.ofRows
private theorem box36653_13_gram336_run0_eq : (box36653_13_gram334_right.bind (run row36653Orientation.signs 8 0x6085652060856582a052405182502150)) = box36653_13_gram336_run0 := by decide +kernel

private theorem box36653_13_gram336_run : box36653_13_gram334_right.bind (run row36653Orientation.signs 8 0x6085652060856582a052405182502150) = box36653_13_gram336_run0 :=
  box36653_13_gram336_run0_eq

private def box36653_13_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram336_run0 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram336_left : Option (Grid 11) := box36653_13_gram336_leftRows.map Grid.ofRows
private theorem box36653_13_gram336_left_eq : splitChild? row36653Orientation.signs box36653_13_gram336_run0 0 0 0 8 (26946558760064) false = box36653_13_gram336_left := by decide +kernel

private def box36653_13_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram336_run0 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram336_right : Option (Grid 11) := box36653_13_gram336_rightRows.map Grid.ofRows
private theorem box36653_13_gram336_right_eq : splitChild? row36653Orientation.signs box36653_13_gram336_run0 0 0 0 8 (26946558760064) true = box36653_13_gram336_right := by decide +kernel

private def box36653_13_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram336_left.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806450405154804051658054806520))).map Grid.toRows)
private def box36653_13_gram337_run0 : Option (Grid 11) := box36653_13_gram337_run0Rows.map Grid.ofRows
private theorem box36653_13_gram337_run0_eq : (box36653_13_gram336_left.bind (run row36653Orientation.signs 8 0x542054104286408660844051648054806450405154804051658054806520)) = box36653_13_gram337_run0 := by decide +kernel

private def box36653_13_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram337_run0.bind (run row36653Orientation.signs 7 0x5420541042864086608440516480))).map Grid.toRows)
private def box36653_13_gram337_run8 : Option (Grid 11) := box36653_13_gram337_run8Rows.map Grid.ofRows
private theorem box36653_13_gram337_run8_eq : (box36653_13_gram337_run0.bind (run row36653Orientation.signs 7 0x5420541042864086608440516480)) = box36653_13_gram337_run8 := by decide +kernel

private theorem box36653_13_gram337_run : box36653_13_gram336_left.bind (run row36653Orientation.signs 15 0x542054104286408660844051648054806450405154804051658054806520) = box36653_13_gram337_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x542054104286408660844051648054806450405154804051658054806520 box36653_13_gram337_run0_eq (box36653_13_gram337_run8_eq)

def box36653_13_gram337 : Tree 11 := .close 15 0x542054104286408660844051648054806450405154804051658054806520
private theorem box36653_13_gram337_checked : box36653_13_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram336_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram337_run (by decide +kernel)

private def box36653_13_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram336_right.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a38065203210a0856085a0834081318081506520))).map Grid.toRows)
private def box36653_13_gram338_run0 : Option (Grid 11) := box36653_13_gram338_run0Rows.map Grid.ofRows
private theorem box36653_13_gram338_run0_eq : (box36653_13_gram336_right.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a38065203210a0856085a0834081318081506520)) = box36653_13_gram338_run0 := by decide +kernel

private def box36653_13_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram338_run0.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a3806520))).map Grid.toRows)
private def box36653_13_gram338_run8 : Option (Grid 11) := box36653_13_gram338_run8Rows.map Grid.ofRows
private theorem box36653_13_gram338_run8_eq : (box36653_13_gram338_run0.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a3806520)) = box36653_13_gram338_run8 := by decide +kernel

private def box36653_13_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram338_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a380))).map Grid.toRows)
private def box36653_13_gram338_run16 : Option (Grid 11) := box36653_13_gram338_run16Rows.map Grid.ofRows
private theorem box36653_13_gram338_run16_eq : (box36653_13_gram338_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a380)) = box36653_13_gram338_run16 := by decide +kernel

private def box36653_13_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram338_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480645065205420608442636432405154804380425042864051))).map Grid.toRows)
private def box36653_13_gram338_run24 : Option (Grid 11) := box36653_13_gram338_run24Rows.map Grid.ofRows
private theorem box36653_13_gram338_run24_eq : (box36653_13_gram338_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480645065205420608442636432405154804380425042864051)) = box36653_13_gram338_run24 := by decide +kernel

private def box36653_13_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram338_run24.bind (run row36653Orientation.signs 8 0x54205410428640866084405164806450652054206084))).map Grid.toRows)
private def box36653_13_gram338_run32 : Option (Grid 11) := box36653_13_gram338_run32Rows.map Grid.ofRows
private theorem box36653_13_gram338_run32_eq : (box36653_13_gram338_run24.bind (run row36653Orientation.signs 8 0x54205410428640866084405164806450652054206084)) = box36653_13_gram338_run32 := by decide +kernel

private def box36653_13_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram338_run32.bind (run row36653Orientation.signs 3 0x542054104286))).map Grid.toRows)
private def box36653_13_gram338_run40 : Option (Grid 11) := box36653_13_gram338_run40Rows.map Grid.ofRows
private theorem box36653_13_gram338_run40_eq : (box36653_13_gram338_run32.bind (run row36653Orientation.signs 3 0x542054104286)) = box36653_13_gram338_run40 := by decide +kernel

private theorem box36653_13_gram338_run : box36653_13_gram336_right.bind (run row36653Orientation.signs 43 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a38065203210a0856085a0834081318081506520) = box36653_13_gram338_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a38065203210a0856085a0834081318081506520 box36653_13_gram338_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a3806520 box36653_13_gram338_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a380 box36653_13_gram338_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x5420541042864086608440516480645065205420608442636432405154804380425042864051 box36653_13_gram338_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x54205410428640866084405164806450652054206084 box36653_13_gram338_run32_eq (box36653_13_gram338_run40_eq)))))

def box36653_13_gram338 : Tree 11 := .close 43 0x542054104286408660844051648064506520542060844263643240515480438042504286405164a05480a685a083425140515480a38065206085a083603240515480a38065203210a0856085a0834081318081506520
private theorem box36653_13_gram338_checked : box36653_13_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram336_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram338_run (by decide +kernel)

def box36653_13_gram336 : Tree 11 := .split 8 0x6085652060856582a052405182502150 0 8 (26946558760064) box36653_13_gram337 box36653_13_gram338
private theorem box36653_13_gram336_checked : box36653_13_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram334_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram336_run box36653_13_gram336_left_eq box36653_13_gram336_right_eq box36653_13_gram337_checked box36653_13_gram338_checked

def box36653_13_gram334 : Tree 11 := .split 2 0xa2858250 0 5 (125969007956762) box36653_13_gram335 box36653_13_gram336
private theorem box36653_13_gram334_checked : box36653_13_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram333_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram334_run box36653_13_gram334_left_eq box36653_13_gram334_right_eq box36653_13_gram335_checked box36653_13_gram336_checked

private theorem box36653_13_gram339_run : box36653_13_gram333_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram333_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram333_right

private def box36653_13_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram333_right 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram339_left : Option (Grid 11) := box36653_13_gram339_leftRows.map Grid.ofRows
private theorem box36653_13_gram339_left_eq : splitChild? row36653Orientation.signs box36653_13_gram333_right 0 0 0 5 (125969007956762) false = box36653_13_gram339_left := by decide +kernel

private def box36653_13_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram333_right 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram339_right : Option (Grid 11) := box36653_13_gram339_rightRows.map Grid.ofRows
private theorem box36653_13_gram339_right_eq : splitChild? row36653Orientation.signs box36653_13_gram333_right 0 0 0 5 (125969007956762) true = box36653_13_gram339_right := by decide +kernel

private def box36653_13_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram339_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram340_run0 : Option (Grid 11) := box36653_13_gram340_run0Rows.map Grid.ofRows
private theorem box36653_13_gram340_run0_eq : (box36653_13_gram339_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram340_run0 := by decide +kernel

private theorem box36653_13_gram340_run : box36653_13_gram339_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram340_run0 :=
  box36653_13_gram340_run0_eq

private def box36653_13_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram340_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram340_left : Option (Grid 11) := box36653_13_gram340_leftRows.map Grid.ofRows
private theorem box36653_13_gram340_left_eq : splitChild? row36653Orientation.signs box36653_13_gram340_run0 0 0 0 8 (76457783358413) false = box36653_13_gram340_left := by decide +kernel

private def box36653_13_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram340_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram340_right : Option (Grid 11) := box36653_13_gram340_rightRows.map Grid.ofRows
private theorem box36653_13_gram340_right_eq : splitChild? row36653Orientation.signs box36653_13_gram340_run0 0 0 0 8 (76457783358413) true = box36653_13_gram340_right := by decide +kernel

private def box36653_13_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram340_left.bind (run row36653Orientation.signs 7 0xa0525310a285a083318082508150))).map Grid.toRows)
private def box36653_13_gram341_run0 : Option (Grid 11) := box36653_13_gram341_run0Rows.map Grid.ofRows
private theorem box36653_13_gram341_run0_eq : (box36653_13_gram340_left.bind (run row36653Orientation.signs 7 0xa0525310a285a083318082508150)) = box36653_13_gram341_run0 := by decide +kernel

private theorem box36653_13_gram341_run : box36653_13_gram340_left.bind (run row36653Orientation.signs 7 0xa0525310a285a083318082508150) = box36653_13_gram341_run0 :=
  box36653_13_gram341_run0_eq

private def box36653_13_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram341_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram341_left : Option (Grid 11) := box36653_13_gram341_leftRows.map Grid.ofRows
private theorem box36653_13_gram341_left_eq : splitChild? row36653Orientation.signs box36653_13_gram341_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram341_left := by decide +kernel

private def box36653_13_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram341_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram341_right : Option (Grid 11) := box36653_13_gram341_rightRows.map Grid.ofRows
private theorem box36653_13_gram341_right_eq : splitChild? row36653Orientation.signs box36653_13_gram341_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram341_right := by decide +kernel

private def box36653_13_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram341_left.bind (run row36653Orientation.signs 4 0x80a5a083a380a085))).map Grid.toRows)
private def box36653_13_gram342_run0 : Option (Grid 11) := box36653_13_gram342_run0Rows.map Grid.ofRows
private theorem box36653_13_gram342_run0_eq : (box36653_13_gram341_left.bind (run row36653Orientation.signs 4 0x80a5a083a380a085)) = box36653_13_gram342_run0 := by decide +kernel

private theorem box36653_13_gram342_run : box36653_13_gram341_left.bind (run row36653Orientation.signs 4 0x80a5a083a380a085) = box36653_13_gram342_run0 :=
  box36653_13_gram342_run0_eq

def box36653_13_gram342 : Tree 11 := .close 4 0x80a5a083a380a085
private theorem box36653_13_gram342_checked : box36653_13_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram341_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram342_run (by decide +kernel)

private def box36653_13_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram341_right.bind (run row36653Orientation.signs 8 0xa083a352a380321053a8a385a285a0855380318082508150))).map Grid.toRows)
private def box36653_13_gram343_run0 : Option (Grid 11) := box36653_13_gram343_run0Rows.map Grid.ofRows
private theorem box36653_13_gram343_run0_eq : (box36653_13_gram341_right.bind (run row36653Orientation.signs 8 0xa083a352a380321053a8a385a285a0855380318082508150)) = box36653_13_gram343_run0 := by decide +kernel

private def box36653_13_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram343_run0.bind (run row36653Orientation.signs 4 0xa083a352a3803210))).map Grid.toRows)
private def box36653_13_gram343_run8 : Option (Grid 11) := box36653_13_gram343_run8Rows.map Grid.ofRows
private theorem box36653_13_gram343_run8_eq : (box36653_13_gram343_run0.bind (run row36653Orientation.signs 4 0xa083a352a3803210)) = box36653_13_gram343_run8 := by decide +kernel

private theorem box36653_13_gram343_run : box36653_13_gram341_right.bind (run row36653Orientation.signs 12 0xa083a352a380321053a8a385a285a0855380318082508150) = box36653_13_gram343_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa083a352a380321053a8a385a285a0855380318082508150 box36653_13_gram343_run0_eq (box36653_13_gram343_run8_eq)

def box36653_13_gram343 : Tree 11 := .close 12 0xa083a352a380321053a8a385a285a0855380318082508150
private theorem box36653_13_gram343_checked : box36653_13_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram341_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram343_run (by decide +kernel)

def box36653_13_gram341 : Tree 11 := .split 7 0xa0525310a285a083318082508150 5 8 (-76457783358415) box36653_13_gram342 box36653_13_gram343
private theorem box36653_13_gram341_checked : box36653_13_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram340_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram341_run box36653_13_gram341_left_eq box36653_13_gram341_right_eq box36653_13_gram342_checked box36653_13_gram343_checked

private def box36653_13_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram340_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram344_run0 : Option (Grid 11) := box36653_13_gram344_run0Rows.map Grid.ofRows
private theorem box36653_13_gram344_run0_eq : (box36653_13_gram340_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram344_run0 := by decide +kernel

private theorem box36653_13_gram344_run : box36653_13_gram340_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram344_run0 :=
  box36653_13_gram344_run0_eq

private def box36653_13_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram344_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram344_left : Option (Grid 11) := box36653_13_gram344_leftRows.map Grid.ofRows
private theorem box36653_13_gram344_left_eq : splitChild? row36653Orientation.signs box36653_13_gram344_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram344_left := by decide +kernel

private def box36653_13_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram344_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram344_right : Option (Grid 11) := box36653_13_gram344_rightRows.map Grid.ofRows
private theorem box36653_13_gram344_right_eq : splitChild? row36653Orientation.signs box36653_13_gram344_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram344_right := by decide +kernel

private def box36653_13_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram344_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_13_gram345_run0 : Option (Grid 11) := box36653_13_gram345_run0Rows.map Grid.ofRows
private theorem box36653_13_gram345_run0_eq : (box36653_13_gram344_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_13_gram345_run0 := by decide +kernel

private theorem box36653_13_gram345_run : box36653_13_gram344_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_13_gram345_run0 :=
  box36653_13_gram345_run0_eq

def box36653_13_gram345 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_13_gram345_checked : box36653_13_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram344_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram345_run (by decide +kernel)

private def box36653_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram344_right.bind (run row36653Orientation.signs 8 0xa085a083a352a0523250321053a8a385a2855380318082508150))).map Grid.toRows)
private def box36653_13_gram346_run0 : Option (Grid 11) := box36653_13_gram346_run0Rows.map Grid.ofRows
private theorem box36653_13_gram346_run0_eq : (box36653_13_gram344_right.bind (run row36653Orientation.signs 8 0xa085a083a352a0523250321053a8a385a2855380318082508150)) = box36653_13_gram346_run0 := by decide +kernel

private def box36653_13_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram346_run0.bind (run row36653Orientation.signs 5 0xa085a083a352a0523250))).map Grid.toRows)
private def box36653_13_gram346_run8 : Option (Grid 11) := box36653_13_gram346_run8Rows.map Grid.ofRows
private theorem box36653_13_gram346_run8_eq : (box36653_13_gram346_run0.bind (run row36653Orientation.signs 5 0xa085a083a352a0523250)) = box36653_13_gram346_run8 := by decide +kernel

private theorem box36653_13_gram346_run : box36653_13_gram344_right.bind (run row36653Orientation.signs 13 0xa085a083a352a0523250321053a8a385a2855380318082508150) = box36653_13_gram346_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa085a083a352a0523250321053a8a385a2855380318082508150 box36653_13_gram346_run0_eq (box36653_13_gram346_run8_eq)

def box36653_13_gram346 : Tree 11 := .close 13 0xa085a083a352a0523250321053a8a385a2855380318082508150
private theorem box36653_13_gram346_checked : box36653_13_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram344_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram346_run (by decide +kernel)

def box36653_13_gram344 : Tree 11 := .split 3 0x531031808150 5 8 (-76457783358415) box36653_13_gram345 box36653_13_gram346
private theorem box36653_13_gram344_checked : box36653_13_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram340_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram344_run box36653_13_gram344_left_eq box36653_13_gram344_right_eq box36653_13_gram345_checked box36653_13_gram346_checked

def box36653_13_gram340 : Tree 11 := .split 1 0x2150 0 8 (76457783358413) box36653_13_gram341 box36653_13_gram344
private theorem box36653_13_gram340_checked : box36653_13_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram340_run box36653_13_gram340_left_eq box36653_13_gram340_right_eq box36653_13_gram341_checked box36653_13_gram344_checked

private def box36653_13_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram339_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_13_gram347_run0 : Option (Grid 11) := box36653_13_gram347_run0Rows.map Grid.ofRows
private theorem box36653_13_gram347_run0_eq : (box36653_13_gram339_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram347_run0 := by decide +kernel

private theorem box36653_13_gram347_run : box36653_13_gram339_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_13_gram347_run0 :=
  box36653_13_gram347_run0_eq

private def box36653_13_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram347_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram347_left : Option (Grid 11) := box36653_13_gram347_leftRows.map Grid.ofRows
private theorem box36653_13_gram347_left_eq : splitChild? row36653Orientation.signs box36653_13_gram347_run0 0 0 0 8 (76457783358413) false = box36653_13_gram347_left := by decide +kernel

private def box36653_13_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram347_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram347_right : Option (Grid 11) := box36653_13_gram347_rightRows.map Grid.ofRows
private theorem box36653_13_gram347_right_eq : splitChild? row36653Orientation.signs box36653_13_gram347_run0 0 0 0 8 (76457783358413) true = box36653_13_gram347_right := by decide +kernel

private def box36653_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram347_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_13_gram348_run0 : Option (Grid 11) := box36653_13_gram348_run0Rows.map Grid.ofRows
private theorem box36653_13_gram348_run0_eq : (box36653_13_gram347_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_13_gram348_run0 := by decide +kernel

private theorem box36653_13_gram348_run : box36653_13_gram347_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_13_gram348_run0 :=
  box36653_13_gram348_run0_eq

private def box36653_13_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram348_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram348_left : Option (Grid 11) := box36653_13_gram348_leftRows.map Grid.ofRows
private theorem box36653_13_gram348_left_eq : splitChild? row36653Orientation.signs box36653_13_gram348_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram348_left := by decide +kernel

private def box36653_13_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram348_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram348_right : Option (Grid 11) := box36653_13_gram348_rightRows.map Grid.ofRows
private theorem box36653_13_gram348_right_eq : splitChild? row36653Orientation.signs box36653_13_gram348_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram348_right := by decide +kernel

private def box36653_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram348_left.bind (run row36653Orientation.signs 2 0xa0855380))).map Grid.toRows)
private def box36653_13_gram349_run0 : Option (Grid 11) := box36653_13_gram349_run0Rows.map Grid.ofRows
private theorem box36653_13_gram349_run0_eq : (box36653_13_gram348_left.bind (run row36653Orientation.signs 2 0xa0855380)) = box36653_13_gram349_run0 := by decide +kernel

private theorem box36653_13_gram349_run : box36653_13_gram348_left.bind (run row36653Orientation.signs 2 0xa0855380) = box36653_13_gram349_run0 :=
  box36653_13_gram349_run0_eq

private def box36653_13_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram349_run0 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram349_left : Option (Grid 11) := box36653_13_gram349_leftRows.map Grid.ofRows
private theorem box36653_13_gram349_left_eq : splitChild? row36653Orientation.signs box36653_13_gram349_run0 0 0 0 5 (138346814106349) false = box36653_13_gram349_left := by decide +kernel

private def box36653_13_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram349_run0 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram349_right : Option (Grid 11) := box36653_13_gram349_rightRows.map Grid.ofRows
private theorem box36653_13_gram349_right_eq : splitChild? row36653Orientation.signs box36653_13_gram349_run0 0 0 0 5 (138346814106349) true = box36653_13_gram349_right := by decide +kernel

private def box36653_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram349_left.bind (run row36653Orientation.signs 8 0xa083a352a321a180321053a8a386a685a285a08565823180825081502150))).map Grid.toRows)
private def box36653_13_gram350_run0 : Option (Grid 11) := box36653_13_gram350_run0Rows.map Grid.ofRows
private theorem box36653_13_gram350_run0_eq : (box36653_13_gram349_left.bind (run row36653Orientation.signs 8 0xa083a352a321a180321053a8a386a685a285a08565823180825081502150)) = box36653_13_gram350_run0 := by decide +kernel

private def box36653_13_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram350_run0.bind (run row36653Orientation.signs 7 0xa083a352a321a180321053a8a386))).map Grid.toRows)
private def box36653_13_gram350_run8 : Option (Grid 11) := box36653_13_gram350_run8Rows.map Grid.ofRows
private theorem box36653_13_gram350_run8_eq : (box36653_13_gram350_run0.bind (run row36653Orientation.signs 7 0xa083a352a321a180321053a8a386)) = box36653_13_gram350_run8 := by decide +kernel

private theorem box36653_13_gram350_run : box36653_13_gram349_left.bind (run row36653Orientation.signs 15 0xa083a352a321a180321053a8a386a685a285a08565823180825081502150) = box36653_13_gram350_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa083a352a321a180321053a8a386a685a285a08565823180825081502150 box36653_13_gram350_run0_eq (box36653_13_gram350_run8_eq)

def box36653_13_gram350 : Tree 11 := .close 15 0xa083a352a321a180321053a8a386a685a285a08565823180825081502150
private theorem box36653_13_gram350_checked : box36653_13_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram349_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram350_run (by decide +kernel)

private def box36653_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram349_right.bind (run row36653Orientation.signs 8 0x80a5a083a352a350321053a8a285a08553803180a350825081502150))).map Grid.toRows)
private def box36653_13_gram351_run0 : Option (Grid 11) := box36653_13_gram351_run0Rows.map Grid.ofRows
private theorem box36653_13_gram351_run0_eq : (box36653_13_gram349_right.bind (run row36653Orientation.signs 8 0x80a5a083a352a350321053a8a285a08553803180a350825081502150)) = box36653_13_gram351_run0 := by decide +kernel

private def box36653_13_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram351_run0.bind (run row36653Orientation.signs 6 0x80a5a083a352a350321053a8))).map Grid.toRows)
private def box36653_13_gram351_run8 : Option (Grid 11) := box36653_13_gram351_run8Rows.map Grid.ofRows
private theorem box36653_13_gram351_run8_eq : (box36653_13_gram351_run0.bind (run row36653Orientation.signs 6 0x80a5a083a352a350321053a8)) = box36653_13_gram351_run8 := by decide +kernel

private theorem box36653_13_gram351_run : box36653_13_gram349_right.bind (run row36653Orientation.signs 14 0x80a5a083a352a350321053a8a285a08553803180a350825081502150) = box36653_13_gram351_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80a5a083a352a350321053a8a285a08553803180a350825081502150 box36653_13_gram351_run0_eq (box36653_13_gram351_run8_eq)

def box36653_13_gram351 : Tree 11 := .close 14 0x80a5a083a352a350321053a8a285a08553803180a350825081502150
private theorem box36653_13_gram351_checked : box36653_13_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram349_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram351_run (by decide +kernel)

def box36653_13_gram349 : Tree 11 := .split 2 0xa0855380 0 5 (138346814106349) box36653_13_gram350 box36653_13_gram351
private theorem box36653_13_gram349_checked : box36653_13_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram348_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram349_run box36653_13_gram349_left_eq box36653_13_gram349_right_eq box36653_13_gram350_checked box36653_13_gram351_checked

private def box36653_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram348_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540515480))).map Grid.toRows)
private def box36653_13_gram352_run0 : Option (Grid 11) := box36653_13_gram352_run0Rows.map Grid.ofRows
private theorem box36653_13_gram352_run0_eq : (box36653_13_gram348_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540515480)) = box36653_13_gram352_run0 := by decide +kernel

private theorem box36653_13_gram352_run : box36653_13_gram348_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540515480) = box36653_13_gram352_run0 :=
  box36653_13_gram352_run0_eq

def box36653_13_gram352 : Tree 11 := .close 7 0x80a5a083a3404380a08540515480
private theorem box36653_13_gram352_checked : box36653_13_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram348_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram352_run (by decide +kernel)

def box36653_13_gram348 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-76457783358415) box36653_13_gram349 box36653_13_gram352
private theorem box36653_13_gram348_checked : box36653_13_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram347_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram348_run box36653_13_gram348_left_eq box36653_13_gram348_right_eq box36653_13_gram349_checked box36653_13_gram352_checked

private def box36653_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram347_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram353_run0 : Option (Grid 11) := box36653_13_gram353_run0Rows.map Grid.ofRows
private theorem box36653_13_gram353_run0_eq : (box36653_13_gram347_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram353_run0 := by decide +kernel

private theorem box36653_13_gram353_run : box36653_13_gram347_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram353_run0 :=
  box36653_13_gram353_run0_eq

private def box36653_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram353_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram353_left : Option (Grid 11) := box36653_13_gram353_leftRows.map Grid.ofRows
private theorem box36653_13_gram353_left_eq : splitChild? row36653Orientation.signs box36653_13_gram353_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram353_left := by decide +kernel

private def box36653_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram353_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram353_right : Option (Grid 11) := box36653_13_gram353_rightRows.map Grid.ofRows
private theorem box36653_13_gram353_right_eq : splitChild? row36653Orientation.signs box36653_13_gram353_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram353_right := by decide +kernel

private def box36653_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram353_left.bind (run row36653Orientation.signs 5 0xa085a052a28553808250))).map Grid.toRows)
private def box36653_13_gram354_run0 : Option (Grid 11) := box36653_13_gram354_run0Rows.map Grid.ofRows
private theorem box36653_13_gram354_run0_eq : (box36653_13_gram353_left.bind (run row36653Orientation.signs 5 0xa085a052a28553808250)) = box36653_13_gram354_run0 := by decide +kernel

private theorem box36653_13_gram354_run : box36653_13_gram353_left.bind (run row36653Orientation.signs 5 0xa085a052a28553808250) = box36653_13_gram354_run0 :=
  box36653_13_gram354_run0_eq

private def box36653_13_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram354_run0 0 0 0 5 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram354_left : Option (Grid 11) := box36653_13_gram354_leftRows.map Grid.ofRows
private theorem box36653_13_gram354_left_eq : splitChild? row36653Orientation.signs box36653_13_gram354_run0 0 0 0 5 (138346814106349) false = box36653_13_gram354_left := by decide +kernel

private def box36653_13_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram354_run0 0 0 0 5 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram354_right : Option (Grid 11) := box36653_13_gram354_rightRows.map Grid.ofRows
private theorem box36653_13_gram354_right_eq : splitChild? row36653Orientation.signs box36653_13_gram354_run0 0 0 0 5 (138346814106349) true = box36653_13_gram354_right := by decide +kernel

private def box36653_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram354_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380))).map Grid.toRows)
private def box36653_13_gram355_run0 : Option (Grid 11) := box36653_13_gram355_run0Rows.map Grid.ofRows
private theorem box36653_13_gram355_run0_eq : (box36653_13_gram354_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380)) = box36653_13_gram355_run0 := by decide +kernel

private theorem box36653_13_gram355_run : box36653_13_gram354_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380) = box36653_13_gram355_run0 :=
  box36653_13_gram355_run0_eq

def box36653_13_gram355 : Tree 11 := .close 4 0xa083a350a0855380
private theorem box36653_13_gram355_checked : box36653_13_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram354_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram355_run (by decide +kernel)

private def box36653_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram354_right.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_13_gram356_run0 : Option (Grid 11) := box36653_13_gram356_run0Rows.map Grid.ofRows
private theorem box36653_13_gram356_run0_eq : (box36653_13_gram354_right.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_13_gram356_run0 := by decide +kernel

private theorem box36653_13_gram356_run : box36653_13_gram354_right.bind (run row36653Orientation.signs 3 0x80a5a083a350) = box36653_13_gram356_run0 :=
  box36653_13_gram356_run0_eq

def box36653_13_gram356 : Tree 11 := .close 3 0x80a5a083a350
private theorem box36653_13_gram356_checked : box36653_13_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram354_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram356_run (by decide +kernel)

def box36653_13_gram354 : Tree 11 := .split 5 0xa085a052a28553808250 0 5 (138346814106349) box36653_13_gram355 box36653_13_gram356
private theorem box36653_13_gram354_checked : box36653_13_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram353_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram354_run box36653_13_gram354_left_eq box36653_13_gram354_right_eq box36653_13_gram355_checked box36653_13_gram356_checked

private def box36653_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram353_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a285405154808250))).map Grid.toRows)
private def box36653_13_gram357_run0 : Option (Grid 11) := box36653_13_gram357_run0Rows.map Grid.ofRows
private theorem box36653_13_gram357_run0_eq : (box36653_13_gram353_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a285405154808250)) = box36653_13_gram357_run0 := by decide +kernel

private def box36653_13_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram357_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a085))).map Grid.toRows)
private def box36653_13_gram357_run8 : Option (Grid 11) := box36653_13_gram357_run8Rows.map Grid.ofRows
private theorem box36653_13_gram357_run8_eq : (box36653_13_gram357_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a085)) = box36653_13_gram357_run8 := by decide +kernel

private theorem box36653_13_gram357_run : box36653_13_gram353_right.bind (run row36653Orientation.signs 12 0x80a5a083a340a085a052405154804380a285405154808250) = box36653_13_gram357_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a340a085a052405154804380a285405154808250 box36653_13_gram357_run0_eq (box36653_13_gram357_run8_eq)

def box36653_13_gram357 : Tree 11 := .close 12 0x80a5a083a340a085a052405154804380a285405154808250
private theorem box36653_13_gram357_checked : box36653_13_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram353_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram357_run (by decide +kernel)

def box36653_13_gram353 : Tree 11 := .split 3 0x531031808150 5 8 (-76457783358415) box36653_13_gram354 box36653_13_gram357
private theorem box36653_13_gram353_checked : box36653_13_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram347_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram353_run box36653_13_gram353_left_eq box36653_13_gram353_right_eq box36653_13_gram354_checked box36653_13_gram357_checked

def box36653_13_gram347 : Tree 11 := .split 1 0x4051 0 8 (76457783358413) box36653_13_gram348 box36653_13_gram353
private theorem box36653_13_gram347_checked : box36653_13_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram339_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram347_run box36653_13_gram347_left_eq box36653_13_gram347_right_eq box36653_13_gram348_checked box36653_13_gram353_checked

def box36653_13_gram339 : Tree 11 := .split 0 0x0 0 5 (125969007956762) box36653_13_gram340 box36653_13_gram347
private theorem box36653_13_gram339_checked : box36653_13_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram333_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram339_run box36653_13_gram339_left_eq box36653_13_gram339_right_eq box36653_13_gram340_checked box36653_13_gram347_checked

def box36653_13_gram333 : Tree 11 := .split 1 0x53a8 0 8 (51702171059239) box36653_13_gram334 box36653_13_gram339
private theorem box36653_13_gram333_checked : box36653_13_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram332_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram333_run box36653_13_gram333_left_eq box36653_13_gram333_right_eq box36653_13_gram334_checked box36653_13_gram339_checked

private theorem box36653_13_gram358_run : box36653_13_gram332_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram332_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram332_right

private def box36653_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram332_right 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram358_left : Option (Grid 11) := box36653_13_gram358_leftRows.map Grid.ofRows
private theorem box36653_13_gram358_left_eq : splitChild? row36653Orientation.signs box36653_13_gram332_right 0 0 0 8 (51702171059239) false = box36653_13_gram358_left := by decide +kernel

private def box36653_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram332_right 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram358_right : Option (Grid 11) := box36653_13_gram358_rightRows.map Grid.ofRows
private theorem box36653_13_gram358_right_eq : splitChild? row36653Orientation.signs box36653_13_gram332_right 0 0 0 8 (51702171059239) true = box36653_13_gram358_right := by decide +kernel

private def box36653_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram358_left.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a154425140515480645065206085405154806520608560324051548065203210608565824081318082508150))).map Grid.toRows)
private def box36653_13_gram359_run0 : Option (Grid 11) := box36653_13_gram359_run0Rows.map Grid.ofRows
private theorem box36653_13_gram359_run0_eq : (box36653_13_gram358_left.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a154425140515480645065206085405154806520608560324051548065203210608565824081318082508150)) = box36653_13_gram359_run0 := by decide +kernel

private def box36653_13_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram359_run0.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a1544251405154806450652060854051548065206085603240515480))).map Grid.toRows)
private def box36653_13_gram359_run8 : Option (Grid 11) := box36653_13_gram359_run8Rows.map Grid.ofRows
private theorem box36653_13_gram359_run8_eq : (box36653_13_gram359_run0.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a1544251405154806450652060854051548065206085603240515480)) = box36653_13_gram359_run8 := by decide +kernel

private def box36653_13_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram359_run8.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a15442514051548064506520))).map Grid.toRows)
private def box36653_13_gram359_run16 : Option (Grid 11) := box36653_13_gram359_run16Rows.map Grid.ofRows
private theorem box36653_13_gram359_run16_eq : (box36653_13_gram359_run8.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a15442514051548064506520)) = box36653_13_gram359_run16 := by decide +kernel

private def box36653_13_gram359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram359_run16.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a1405154806420))).map Grid.toRows)
private def box36653_13_gram359_run24 : Option (Grid 11) := box36653_13_gram359_run24Rows.map Grid.ofRows
private theorem box36653_13_gram359_run24_eq : (box36653_13_gram359_run16.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a1405154806420)) = box36653_13_gram359_run24 := by decide +kernel

private def box36653_13_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram359_run24.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260))).map Grid.toRows)
private def box36653_13_gram359_run32 : Option (Grid 11) := box36653_13_gram359_run32Rows.map Grid.ofRows
private theorem box36653_13_gram359_run32_eq : (box36653_13_gram359_run24.bind (run row36653Orientation.signs 8 0x408680656084506260524051548065406520408660848064603254a164803260)) = box36653_13_gram359_run32 := by decide +kernel

private def box36653_13_gram359_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram359_run32.bind (run row36653Orientation.signs 8 0x40868065608450626052405154806540))).map Grid.toRows)
private def box36653_13_gram359_run40 : Option (Grid 11) := box36653_13_gram359_run40Rows.map Grid.ofRows
private theorem box36653_13_gram359_run40_eq : (box36653_13_gram359_run32.bind (run row36653Orientation.signs 8 0x40868065608450626052405154806540)) = box36653_13_gram359_run40 := by decide +kernel

private theorem box36653_13_gram359_run : box36653_13_gram358_left.bind (run row36653Orientation.signs 48 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a154425140515480645065206085405154806520608560324051548065203210608565824081318082508150) = box36653_13_gram359_run40 :=
  run_from_eq row36653Orientation.signs 8 40 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a154425140515480645065206085405154806520608560324051548065203210608565824081318082508150 box36653_13_gram359_run0_eq (run_from_eq row36653Orientation.signs 8 32 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a1544251405154806450652060854051548065206085603240515480 box36653_13_gram359_run8_eq (run_from_eq row36653Orientation.signs 8 24 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a15442514051548064506520 box36653_13_gram359_run16_eq (run_from_eq row36653Orientation.signs 8 16 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a1405154806420 box36653_13_gram359_run24_eq (run_from_eq row36653Orientation.signs 8 8 0x408680656084506260524051548065406520408660848064603254a164803260 box36653_13_gram359_run32_eq (box36653_13_gram359_run40_eq)))))

def box36653_13_gram359 : Tree 11 := .close 48 0x408680656084506260524051548065406520408660848064603254a164803260642042866084a15454a140515480642042866084a154425140515480645065206085405154806520608560324051548065203210608565824081318082508150
private theorem box36653_13_gram359_checked : box36653_13_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram358_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram359_run (by decide +kernel)

private def box36653_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram358_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_13_gram360_run0 : Option (Grid 11) := box36653_13_gram360_run0Rows.map Grid.ofRows
private theorem box36653_13_gram360_run0_eq : (box36653_13_gram358_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_13_gram360_run0 := by decide +kernel

private theorem box36653_13_gram360_run : box36653_13_gram358_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_13_gram360_run0 :=
  box36653_13_gram360_run0_eq

private def box36653_13_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram360_run0 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram360_left : Option (Grid 11) := box36653_13_gram360_leftRows.map Grid.ofRows
private theorem box36653_13_gram360_left_eq : splitChild? row36653Orientation.signs box36653_13_gram360_run0 0 0 5 8 (-26946558760065) false = box36653_13_gram360_left := by decide +kernel

private def box36653_13_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram360_run0 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram360_right : Option (Grid 11) := box36653_13_gram360_rightRows.map Grid.ofRows
private theorem box36653_13_gram360_right_eq : splitChild? row36653Orientation.signs box36653_13_gram360_run0 0 0 5 8 (-26946558760065) true = box36653_13_gram360_right := by decide +kernel

private def box36653_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram360_left.bind (run row36653Orientation.signs 3 0x53a8a2858250))).map Grid.toRows)
private def box36653_13_gram361_run0 : Option (Grid 11) := box36653_13_gram361_run0Rows.map Grid.ofRows
private theorem box36653_13_gram361_run0_eq : (box36653_13_gram360_left.bind (run row36653Orientation.signs 3 0x53a8a2858250)) = box36653_13_gram361_run0 := by decide +kernel

private theorem box36653_13_gram361_run : box36653_13_gram360_left.bind (run row36653Orientation.signs 3 0x53a8a2858250) = box36653_13_gram361_run0 :=
  box36653_13_gram361_run0_eq

private def box36653_13_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram361_run0 0 0 0 5 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram361_left : Option (Grid 11) := box36653_13_gram361_leftRows.map Grid.ofRows
private theorem box36653_13_gram361_left_eq : splitChild? row36653Orientation.signs box36653_13_gram361_run0 0 0 0 5 (125969007956762) false = box36653_13_gram361_left := by decide +kernel

private def box36653_13_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram361_run0 0 0 0 5 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram361_right : Option (Grid 11) := box36653_13_gram361_rightRows.map Grid.ofRows
private theorem box36653_13_gram361_right_eq : splitChild? row36653Orientation.signs box36653_13_gram361_run0 0 0 0 5 (125969007956762) true = box36653_13_gram361_right := by decide +kernel

private def box36653_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram361_left.bind (run row36653Orientation.signs 8 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a05240515480538031808250815021505310))).map Grid.toRows)
private def box36653_13_gram362_run0 : Option (Grid 11) := box36653_13_gram362_run0Rows.map Grid.ofRows
private theorem box36653_13_gram362_run0_eq : (box36653_13_gram361_left.bind (run row36653Orientation.signs 8 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a05240515480538031808250815021505310)) = box36653_13_gram362_run0 := by decide +kernel

private def box36653_13_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram362_run0.bind (run row36653Orientation.signs 8 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a052))).map Grid.toRows)
private def box36653_13_gram362_run8 : Option (Grid 11) := box36653_13_gram362_run8Rows.map Grid.ofRows
private theorem box36653_13_gram362_run8_eq : (box36653_13_gram362_run0.bind (run row36653Orientation.signs 8 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a052)) = box36653_13_gram362_run8 := by decide +kernel

private def box36653_13_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram362_run8.bind (run row36653Orientation.signs 8 0x80a5a0838053a34053a8a083a35240515480))).map Grid.toRows)
private def box36653_13_gram362_run16 : Option (Grid 11) := box36653_13_gram362_run16Rows.map Grid.ofRows
private theorem box36653_13_gram362_run16_eq : (box36653_13_gram362_run8.bind (run row36653Orientation.signs 8 0x80a5a0838053a34053a8a083a35240515480)) = box36653_13_gram362_run16 := by decide +kernel

private def box36653_13_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram362_run16.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_13_gram362_run24 : Option (Grid 11) := box36653_13_gram362_run24Rows.map Grid.ofRows
private theorem box36653_13_gram362_run24_eq : (box36653_13_gram362_run16.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_13_gram362_run24 := by decide +kernel

private theorem box36653_13_gram362_run : box36653_13_gram361_left.bind (run row36653Orientation.signs 25 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a05240515480538031808250815021505310) = box36653_13_gram362_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a05240515480538031808250815021505310 box36653_13_gram362_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a052 box36653_13_gram362_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a0838053a34053a8a083a35240515480 box36653_13_gram362_run16_eq (box36653_13_gram362_run24_eq)))

def box36653_13_gram362 : Tree 11 := .close 25 0x80a5a0838053a34053a8a083a3524051548043803250321053a8a385a285a085a05240515480538031808250815021505310
private theorem box36653_13_gram362_checked : box36653_13_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram361_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram362_run (by decide +kernel)

private def box36653_13_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram361_right.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085a0524081425153808250815021505310))).map Grid.toRows)
private def box36653_13_gram363_run0 : Option (Grid 11) := box36653_13_gram363_run0Rows.map Grid.ofRows
private theorem box36653_13_gram363_run0_eq : (box36653_13_gram361_right.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085a0524081425153808250815021505310)) = box36653_13_gram363_run0 := by decide +kernel

private def box36653_13_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram363_run0.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085))).map Grid.toRows)
private def box36653_13_gram363_run8 : Option (Grid 11) := box36653_13_gram363_run8Rows.map Grid.ofRows
private theorem box36653_13_gram363_run8_eq : (box36653_13_gram363_run0.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085)) = box36653_13_gram363_run8 := by decide +kernel

private def box36653_13_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram363_run8.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a0834380))).map Grid.toRows)
private def box36653_13_gram363_run16 : Option (Grid 11) := box36653_13_gram363_run16Rows.map Grid.ofRows
private theorem box36653_13_gram363_run16_eq : (box36653_13_gram363_run8.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a0834380)) = box36653_13_gram363_run16 := by decide +kernel

private def box36653_13_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram363_run16.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a240))).map Grid.toRows)
private def box36653_13_gram363_run24 : Option (Grid 11) := box36653_13_gram363_run24Rows.map Grid.ofRows
private theorem box36653_13_gram363_run24_eq : (box36653_13_gram363_run16.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a240)) = box36653_13_gram363_run24 := by decide +kernel

private def box36653_13_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram363_run24.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085))).map Grid.toRows)
private def box36653_13_gram363_run32 : Option (Grid 11) := box36653_13_gram363_run32Rows.map Grid.ofRows
private theorem box36653_13_gram363_run32_eq : (box36653_13_gram363_run24.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085)) = box36653_13_gram363_run32 := by decide +kernel

private def box36653_13_gram363_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram363_run32.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251))).map Grid.toRows)
private def box36653_13_gram363_run40 : Option (Grid 11) := box36653_13_gram363_run40Rows.map Grid.ofRows
private theorem box36653_13_gram363_run40_eq : (box36653_13_gram363_run32.bind (run row36653Orientation.signs 8 0x5420428682a564858265658454636532643254a14251)) = box36653_13_gram363_run40 := by decide +kernel

private def box36653_13_gram363_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram363_run40.bind (run row36653Orientation.signs 3 0x5420428682a5))).map Grid.toRows)
private def box36653_13_gram363_run48 : Option (Grid 11) := box36653_13_gram363_run48Rows.map Grid.ofRows
private theorem box36653_13_gram363_run48_eq : (box36653_13_gram363_run40.bind (run row36653Orientation.signs 3 0x5420428682a5)) = box36653_13_gram363_run48 := by decide +kernel

private theorem box36653_13_gram363_run : box36653_13_gram361_right.bind (run row36653Orientation.signs 51 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085a0524081425153808250815021505310) = box36653_13_gram363_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085a0524081425153808250815021505310 box36653_13_gram363_run0_eq (run_from_eq row36653Orientation.signs 8 35 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085 box36653_13_gram363_run8_eq (run_from_eq row36653Orientation.signs 8 27 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a0834380 box36653_13_gram363_run16_eq (run_from_eq row36653Orientation.signs 8 19 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a240 box36653_13_gram363_run24_eq (run_from_eq row36653Orientation.signs 8 11 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085 box36653_13_gram363_run32_eq (run_from_eq row36653Orientation.signs 8 3 0x5420428682a564858265658454636532643254a14251 box36653_13_gram363_run40_eq (box36653_13_gram363_run48_eq))))))

def box36653_13_gram363 : Tree 11 := .close 51 0x5420428682a564858265658454636532643254a14251405153804380a240324054206385a085a08342638053a152653264323250a24032404286405164a054a053a8a08343804250a34040515480438040515480a085a0524081425153808250815021505310
private theorem box36653_13_gram363_checked : box36653_13_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram361_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram363_run (by decide +kernel)

def box36653_13_gram361 : Tree 11 := .split 3 0x53a8a2858250 0 5 (125969007956762) box36653_13_gram362 box36653_13_gram363
private theorem box36653_13_gram361_checked : box36653_13_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram360_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram361_run box36653_13_gram361_left_eq box36653_13_gram361_right_eq box36653_13_gram362_checked box36653_13_gram363_checked

private def box36653_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram360_right.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380531054a853a882a5a285318082508150))).map Grid.toRows)
private def box36653_13_gram364_run0 : Option (Grid 11) := box36653_13_gram364_run0Rows.map Grid.ofRows
private theorem box36653_13_gram364_run0_eq : (box36653_13_gram360_right.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380531054a853a882a5a285318082508150)) = box36653_13_gram364_run0 := by decide +kernel

private def box36653_13_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram364_run0.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380))).map Grid.toRows)
private def box36653_13_gram364_run8 : Option (Grid 11) := box36653_13_gram364_run8Rows.map Grid.ofRows
private theorem box36653_13_gram364_run8_eq : (box36653_13_gram364_run0.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380)) = box36653_13_gram364_run8 := by decide +kernel

private def box36653_13_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram364_run8.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083))).map Grid.toRows)
private def box36653_13_gram364_run16 : Option (Grid 11) := box36653_13_gram364_run16Rows.map Grid.ofRows
private theorem box36653_13_gram364_run16_eq : (box36653_13_gram364_run8.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083)) = box36653_13_gram364_run16 := by decide +kernel

private def box36653_13_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram364_run16.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a1))).map Grid.toRows)
private def box36653_13_gram364_run24 : Option (Grid 11) := box36653_13_gram364_run24Rows.map Grid.ofRows
private theorem box36653_13_gram364_run24_eq : (box36653_13_gram364_run16.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a1)) = box36653_13_gram364_run24 := by decide +kernel

private def box36653_13_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram364_run24.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a240))).map Grid.toRows)
private def box36653_13_gram364_run32 : Option (Grid 11) := box36653_13_gram364_run32Rows.map Grid.ofRows
private theorem box36653_13_gram364_run32_eq : (box36653_13_gram364_run24.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a240)) = box36653_13_gram364_run32 := by decide +kernel

private def box36653_13_gram364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram364_run32.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051))).map Grid.toRows)
private def box36653_13_gram364_run40 : Option (Grid 11) := box36653_13_gram364_run40Rows.map Grid.ofRows
private theorem box36653_13_gram364_run40_eq : (box36653_13_gram364_run32.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051)) = box36653_13_gram364_run40 := by decide +kernel

private def box36653_13_gram364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram364_run40.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a5438560856584))).map Grid.toRows)
private def box36653_13_gram364_run48 : Option (Grid 11) := box36653_13_gram364_run48Rows.map Grid.ofRows
private theorem box36653_13_gram364_run48_eq : (box36653_13_gram364_run40.bind (run row36653Orientation.signs 8 0x4362425143602160215032405420612021a5438560856584)) = box36653_13_gram364_run48 := by decide +kernel

private def box36653_13_gram364_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram364_run48.bind (run row36653Orientation.signs 4 0x4362425143602160))).map Grid.toRows)
private def box36653_13_gram364_run56 : Option (Grid 11) := box36653_13_gram364_run56Rows.map Grid.ofRows
private theorem box36653_13_gram364_run56_eq : (box36653_13_gram364_run48.bind (run row36653Orientation.signs 4 0x4362425143602160)) = box36653_13_gram364_run56 := by decide +kernel

private theorem box36653_13_gram364_run : box36653_13_gram360_right.bind (run row36653Orientation.signs 60 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380531054a853a882a5a285318082508150) = box36653_13_gram364_run56 :=
  run_from_eq row36653Orientation.signs 8 52 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380531054a853a882a5a285318082508150 box36653_13_gram364_run0_eq (run_from_eq row36653Orientation.signs 8 44 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380 box36653_13_gram364_run8_eq (run_from_eq row36653Orientation.signs 8 36 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083 box36653_13_gram364_run16_eq (run_from_eq row36653Orientation.signs 8 28 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a1 box36653_13_gram364_run24_eq (run_from_eq row36653Orientation.signs 8 20 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a240 box36653_13_gram364_run32_eq (run_from_eq row36653Orientation.signs 8 12 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051 box36653_13_gram364_run40_eq (run_from_eq row36653Orientation.signs 8 4 0x4362425143602160215032405420612021a5438560856584 box36653_13_gram364_run48_eq (box36653_13_gram364_run56_eq)))))))

def box36653_13_gram364 : Tree 11 := .close 60 0x4362425143602160215032405420612021a543856085658461844263536250426532643242514051a2403240542021a54263a0526432a2403240426364a0605243856584643254a14251324042864385a15464a04250a083a340405154804380a052425140515380531054a853a882a5a285318082508150
private theorem box36653_13_gram364_checked : box36653_13_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram360_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram364_run (by decide +kernel)

def box36653_13_gram360 : Tree 11 := .split 2 0x31808150 5 8 (-26946558760065) box36653_13_gram361 box36653_13_gram364
private theorem box36653_13_gram360_checked : box36653_13_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram358_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram360_run box36653_13_gram360_left_eq box36653_13_gram360_right_eq box36653_13_gram361_checked box36653_13_gram364_checked

def box36653_13_gram358 : Tree 11 := .split 0 0x0 0 8 (51702171059239) box36653_13_gram359 box36653_13_gram360
private theorem box36653_13_gram358_checked : box36653_13_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram332_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram358_run box36653_13_gram358_left_eq box36653_13_gram358_right_eq box36653_13_gram359_checked box36653_13_gram360_checked

def box36653_13_gram332 : Tree 11 := .split 1 0x2150 5 8 (-51702171059240) box36653_13_gram333 box36653_13_gram358
theorem box36653_13_gram332_checked : box36653_13_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram331_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram332_run box36653_13_gram332_left_eq box36653_13_gram332_right_eq box36653_13_gram333_checked box36653_13_gram358_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
