module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram414_run : box36653_15_gram413_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram413_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram413_left

private def box36653_15_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram413_left 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram414_left : Option (Grid 11) := box36653_15_gram414_leftRows.map Grid.ofRows
private theorem box36653_15_gram414_left_eq : splitChild? row36653Orientation.signs box36653_15_gram413_left 0 0 5 8 (-53751889668118) false = box36653_15_gram414_left := by decide +kernel

private def box36653_15_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram413_left 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram414_right : Option (Grid 11) := box36653_15_gram414_rightRows.map Grid.ofRows
private theorem box36653_15_gram414_right_eq : splitChild? row36653Orientation.signs box36653_15_gram413_left 0 0 5 8 (-53751889668118) true = box36653_15_gram414_right := by decide +kernel

private theorem box36653_15_gram415_run : box36653_15_gram414_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram414_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram414_left

private def box36653_15_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram414_left 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram415_left : Option (Grid 11) := box36653_15_gram415_leftRows.map Grid.ofRows
private theorem box36653_15_gram415_left_eq : splitChild? row36653Orientation.signs box36653_15_gram414_left 0 0 0 5 (176538294099918) false = box36653_15_gram415_left := by decide +kernel

private def box36653_15_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram414_left 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram415_right : Option (Grid 11) := box36653_15_gram415_rightRows.map Grid.ofRows
private theorem box36653_15_gram415_right_eq : splitChild? row36653Orientation.signs box36653_15_gram414_left 0 0 0 5 (176538294099918) true = box36653_15_gram415_right := by decide +kernel

private def box36653_15_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram415_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150))).map Grid.toRows)
private def box36653_15_gram416_run0 : Option (Grid 11) := box36653_15_gram416_run0Rows.map Grid.ofRows
private theorem box36653_15_gram416_run0_eq : (box36653_15_gram415_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150)) = box36653_15_gram416_run0 := by decide +kernel

private theorem box36653_15_gram416_run : box36653_15_gram415_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150) = box36653_15_gram416_run0 :=
  box36653_15_gram416_run0_eq

private def box36653_15_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram416_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram416_left : Option (Grid 11) := box36653_15_gram416_leftRows.map Grid.ofRows
private theorem box36653_15_gram416_left_eq : splitChild? row36653Orientation.signs box36653_15_gram416_run0 0 0 0 8 (29194608781758) false = box36653_15_gram416_left := by decide +kernel

private def box36653_15_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram416_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram416_right : Option (Grid 11) := box36653_15_gram416_rightRows.map Grid.ofRows
private theorem box36653_15_gram416_right_eq : splitChild? row36653Orientation.signs box36653_15_gram416_run0 0 0 0 8 (29194608781758) true = box36653_15_gram416_right := by decide +kernel

private def box36653_15_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram416_left.bind (run row36653Orientation.signs 8 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051548053103210a0854081318081508130))).map Grid.toRows)
private def box36653_15_gram417_run0 : Option (Grid 11) := box36653_15_gram417_run0Rows.map Grid.ofRows
private theorem box36653_15_gram417_run0_eq : (box36653_15_gram416_left.bind (run row36653Orientation.signs 8 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051548053103210a0854081318081508130)) = box36653_15_gram417_run0 := by decide +kernel

private def box36653_15_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram417_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051))).map Grid.toRows)
private def box36653_15_gram417_run8 : Option (Grid 11) := box36653_15_gram417_run8Rows.map Grid.ofRows
private theorem box36653_15_gram417_run8_eq : (box36653_15_gram417_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051)) = box36653_15_gram417_run8 := by decide +kernel

private def box36653_15_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram417_run8.bind (run row36653Orientation.signs 8 0x5420541042864086608464806084405164a054804051))).map Grid.toRows)
private def box36653_15_gram417_run16 : Option (Grid 11) := box36653_15_gram417_run16Rows.map Grid.ofRows
private theorem box36653_15_gram417_run16_eq : (box36653_15_gram417_run8.bind (run row36653Orientation.signs 8 0x5420541042864086608464806084405164a054804051)) = box36653_15_gram417_run16 := by decide +kernel

private def box36653_15_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram417_run16.bind (run row36653Orientation.signs 3 0x542054104286))).map Grid.toRows)
private def box36653_15_gram417_run24 : Option (Grid 11) := box36653_15_gram417_run24Rows.map Grid.ofRows
private theorem box36653_15_gram417_run24_eq : (box36653_15_gram417_run16.bind (run row36653Orientation.signs 3 0x542054104286)) = box36653_15_gram417_run24 := by decide +kernel

private theorem box36653_15_gram417_run : box36653_15_gram416_left.bind (run row36653Orientation.signs 27 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051548053103210a0854081318081508130) = box36653_15_gram417_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051548053103210a0854081318081508130 box36653_15_gram417_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051 box36653_15_gram417_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x5420541042864086608464806084405164a054804051 box36653_15_gram417_run16_eq (box36653_15_gram417_run24_eq)))

def box36653_15_gram417 : Tree 11 := .close 27 0x5420541042864086608464806084405164a05480405154804051a6805480a685653260324051548053103210a0854081318081508130
private theorem box36653_15_gram417_checked : box36653_15_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram416_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram417_run (by decide +kernel)

private def box36653_15_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram416_right.bind (run row36653Orientation.signs 5 0x40516032321031808150))).map Grid.toRows)
private def box36653_15_gram418_run0 : Option (Grid 11) := box36653_15_gram418_run0Rows.map Grid.ofRows
private theorem box36653_15_gram418_run0_eq : (box36653_15_gram416_right.bind (run row36653Orientation.signs 5 0x40516032321031808150)) = box36653_15_gram418_run0 := by decide +kernel

private theorem box36653_15_gram418_run : box36653_15_gram416_right.bind (run row36653Orientation.signs 5 0x40516032321031808150) = box36653_15_gram418_run0 :=
  box36653_15_gram418_run0_eq

private def box36653_15_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram418_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram418_left : Option (Grid 11) := box36653_15_gram418_leftRows.map Grid.ofRows
private theorem box36653_15_gram418_left_eq : splitChild? row36653Orientation.signs box36653_15_gram418_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram418_left := by decide +kernel

private def box36653_15_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram418_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram418_right : Option (Grid 11) := box36653_15_gram418_rightRows.map Grid.ofRows
private theorem box36653_15_gram418_right_eq : splitChild? row36653Orientation.signs box36653_15_gram418_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram418_right := by decide +kernel

private def box36653_15_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram418_left.bind (run row36653Orientation.signs 8 0xa08353a8a365653253a8a365a680a083a380a685a0856085658253808250))).map Grid.toRows)
private def box36653_15_gram419_run0 : Option (Grid 11) := box36653_15_gram419_run0Rows.map Grid.ofRows
private theorem box36653_15_gram419_run0_eq : (box36653_15_gram418_left.bind (run row36653Orientation.signs 8 0xa08353a8a365653253a8a365a680a083a380a685a0856085658253808250)) = box36653_15_gram419_run0 := by decide +kernel

private def box36653_15_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram419_run0.bind (run row36653Orientation.signs 7 0xa08353a8a365653253a8a365a680))).map Grid.toRows)
private def box36653_15_gram419_run8 : Option (Grid 11) := box36653_15_gram419_run8Rows.map Grid.ofRows
private theorem box36653_15_gram419_run8_eq : (box36653_15_gram419_run0.bind (run row36653Orientation.signs 7 0xa08353a8a365653253a8a365a680)) = box36653_15_gram419_run8 := by decide +kernel

private theorem box36653_15_gram419_run : box36653_15_gram418_left.bind (run row36653Orientation.signs 15 0xa08353a8a365653253a8a365a680a083a380a685a0856085658253808250) = box36653_15_gram419_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa08353a8a365653253a8a365a680a083a380a685a0856085658253808250 box36653_15_gram419_run0_eq (box36653_15_gram419_run8_eq)

private def box36653_15_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram419_run8 0 0 0 5 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram419_left : Option (Grid 11) := box36653_15_gram419_leftRows.map Grid.ofRows
private theorem box36653_15_gram419_left_eq : splitChild? row36653Orientation.signs box36653_15_gram419_run8 0 0 0 5 (164259653656738) false = box36653_15_gram419_left := by decide +kernel

private def box36653_15_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram419_run8 0 0 0 5 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram419_right : Option (Grid 11) := box36653_15_gram419_rightRows.map Grid.ofRows
private theorem box36653_15_gram419_right_eq : splitChild? row36653Orientation.signs box36653_15_gram419_run8 0 0 0 5 (164259653656738) true = box36653_15_gram419_right := by decide +kernel

private def box36653_15_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram419_left.bind (run row36653Orientation.signs 8 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a36561846582408164a05380825081502150))).map Grid.toRows)
private def box36653_15_gram420_run0 : Option (Grid 11) := box36653_15_gram420_run0Rows.map Grid.ofRows
private theorem box36653_15_gram420_run0_eq : (box36653_15_gram419_left.bind (run row36653Orientation.signs 8 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a36561846582408164a05380825081502150)) = box36653_15_gram420_run0 := by decide +kernel

private def box36653_15_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram420_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a365))).map Grid.toRows)
private def box36653_15_gram420_run8 : Option (Grid 11) := box36653_15_gram420_run8Rows.map Grid.ofRows
private theorem box36653_15_gram420_run8_eq : (box36653_15_gram420_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a365)) = box36653_15_gram420_run8 := by decide +kernel

private def box36653_15_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram420_run8.bind (run row36653Orientation.signs 8 0x541054a640a6a6856085a0836453653232614051a48054804380))).map Grid.toRows)
private def box36653_15_gram420_run16 : Option (Grid 11) := box36653_15_gram420_run16Rows.map Grid.ofRows
private theorem box36653_15_gram420_run16_eq : (box36653_15_gram420_run8.bind (run row36653Orientation.signs 8 0x541054a640a6a6856085a0836453653232614051a48054804380)) = box36653_15_gram420_run16 := by decide +kernel

private def box36653_15_gram420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram420_run16.bind (run row36653Orientation.signs 5 0x541054a640a6a6856085))).map Grid.toRows)
private def box36653_15_gram420_run24 : Option (Grid 11) := box36653_15_gram420_run24Rows.map Grid.ofRows
private theorem box36653_15_gram420_run24_eq : (box36653_15_gram420_run16.bind (run row36653Orientation.signs 5 0x541054a640a6a6856085)) = box36653_15_gram420_run24 := by decide +kernel

private theorem box36653_15_gram420_run : box36653_15_gram419_left.bind (run row36653Orientation.signs 29 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a36561846582408164a05380825081502150) = box36653_15_gram420_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a36561846582408164a05380825081502150 box36653_15_gram420_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a365 box36653_15_gram420_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x541054a640a6a6856085a0836453653232614051a48054804380 box36653_15_gram420_run16_eq (box36653_15_gram420_run24_eq)))

def box36653_15_gram420 : Tree 11 := .close 29 0x541054a640a6a6856085a0836453653232614051a4805480438032503150612053a8a385a0856085a36561846582408164a05380825081502150
private theorem box36653_15_gram420_checked : box36653_15_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram419_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram420_run (by decide +kernel)

private def box36653_15_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram419_right.bind (run row36653Orientation.signs 8 0x6052653260323261632161843162613264a061203210a68561846582408164a03180825081502150))).map Grid.toRows)
private def box36653_15_gram421_run0 : Option (Grid 11) := box36653_15_gram421_run0Rows.map Grid.ofRows
private theorem box36653_15_gram421_run0_eq : (box36653_15_gram419_right.bind (run row36653Orientation.signs 8 0x6052653260323261632161843162613264a061203210a68561846582408164a03180825081502150)) = box36653_15_gram421_run0 := by decide +kernel

private def box36653_15_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram421_run0.bind (run row36653Orientation.signs 8 0x6052653260323261632161843162613264a061203210a685))).map Grid.toRows)
private def box36653_15_gram421_run8 : Option (Grid 11) := box36653_15_gram421_run8Rows.map Grid.ofRows
private theorem box36653_15_gram421_run8_eq : (box36653_15_gram421_run0.bind (run row36653Orientation.signs 8 0x6052653260323261632161843162613264a061203210a685)) = box36653_15_gram421_run8 := by decide +kernel

private def box36653_15_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram421_run8.bind (run row36653Orientation.signs 4 0x6052653260323261))).map Grid.toRows)
private def box36653_15_gram421_run16 : Option (Grid 11) := box36653_15_gram421_run16Rows.map Grid.ofRows
private theorem box36653_15_gram421_run16_eq : (box36653_15_gram421_run8.bind (run row36653Orientation.signs 4 0x6052653260323261)) = box36653_15_gram421_run16 := by decide +kernel

private theorem box36653_15_gram421_run : box36653_15_gram419_right.bind (run row36653Orientation.signs 20 0x6052653260323261632161843162613264a061203210a68561846582408164a03180825081502150) = box36653_15_gram421_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x6052653260323261632161843162613264a061203210a68561846582408164a03180825081502150 box36653_15_gram421_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x6052653260323261632161843162613264a061203210a685 box36653_15_gram421_run8_eq (box36653_15_gram421_run16_eq))

def box36653_15_gram421 : Tree 11 := .close 20 0x6052653260323261632161843162613264a061203210a68561846582408164a03180825081502150
private theorem box36653_15_gram421_checked : box36653_15_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram419_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram421_run (by decide +kernel)

def box36653_15_gram419 : Tree 11 := .split 15 0xa08353a8a365653253a8a365a680a083a380a685a0856085658253808250 0 5 (164259653656738) box36653_15_gram420 box36653_15_gram421
private theorem box36653_15_gram419_checked : box36653_15_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram418_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram419_run box36653_15_gram419_left_eq box36653_15_gram419_right_eq box36653_15_gram420_checked box36653_15_gram421_checked

private def box36653_15_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram418_right.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a054804380a685a08565824051548082508150))).map Grid.toRows)
private def box36653_15_gram422_run0 : Option (Grid 11) := box36653_15_gram422_run0Rows.map Grid.ofRows
private theorem box36653_15_gram422_run0_eq : (box36653_15_gram418_right.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a054804380a685a08565824051548082508150)) = box36653_15_gram422_run0 := by decide +kernel

private def box36653_15_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram422_run0.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a05480))).map Grid.toRows)
private def box36653_15_gram422_run8 : Option (Grid 11) := box36653_15_gram422_run8Rows.map Grid.ofRows
private theorem box36653_15_gram422_run8_eq : (box36653_15_gram422_run0.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a05480)) = box36653_15_gram422_run8 := by decide +kernel

private def box36653_15_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram422_run8.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240652064205420612061846084426364a0))).map Grid.toRows)
private def box36653_15_gram422_run16 : Option (Grid 11) := box36653_15_gram422_run16Rows.map Grid.ofRows
private theorem box36653_15_gram422_run16_eq : (box36653_15_gram422_run8.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240652064205420612061846084426364a0)) = box36653_15_gram422_run16 := by decide +kernel

private def box36653_15_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram422_run16.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240))).map Grid.toRows)
private def box36653_15_gram422_run24 : Option (Grid 11) := box36653_15_gram422_run24Rows.map Grid.ofRows
private theorem box36653_15_gram422_run24_eq : (box36653_15_gram422_run16.bind (run row36653Orientation.signs 8 0x421040866084426321636052405164803240)) = box36653_15_gram422_run24 := by decide +kernel

private def box36653_15_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram422_run24.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_15_gram422_run32 : Option (Grid 11) := box36653_15_gram422_run32Rows.map Grid.ofRows
private theorem box36653_15_gram422_run32_eq : (box36653_15_gram422_run24.bind (run row36653Orientation.signs 1 0x4210)) = box36653_15_gram422_run32 := by decide +kernel

private theorem box36653_15_gram422_run : box36653_15_gram418_right.bind (run row36653Orientation.signs 33 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a054804380a685a08565824051548082508150) = box36653_15_gram422_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a054804380a685a08565824051548082508150 box36653_15_gram422_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a05480 box36653_15_gram422_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x421040866084426321636052405164803240652064205420612061846084426364a0 box36653_15_gram422_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x421040866084426321636052405164803240 box36653_15_gram422_run24_eq (box36653_15_gram422_run32_eq))))

def box36653_15_gram422 : Tree 11 := .close 33 0x421040866084426321636052405164803240652064205420612061846084426364a043803240814042104286405164a054804380a685a08565824051548082508150
private theorem box36653_15_gram422_checked : box36653_15_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram418_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram422_run (by decide +kernel)

def box36653_15_gram418 : Tree 11 := .split 5 0x40516032321031808150 5 8 (-78309170554478) box36653_15_gram419 box36653_15_gram422
private theorem box36653_15_gram418_checked : box36653_15_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram416_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram418_run box36653_15_gram418_left_eq box36653_15_gram418_right_eq box36653_15_gram419_checked box36653_15_gram422_checked

def box36653_15_gram416 : Tree 11 := .split 7 0xa0525310a2853180825081502150 0 8 (29194608781758) box36653_15_gram417 box36653_15_gram418
private theorem box36653_15_gram416_checked : box36653_15_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram415_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram416_run box36653_15_gram416_left_eq box36653_15_gram416_right_eq box36653_15_gram417_checked box36653_15_gram418_checked

private def box36653_15_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram415_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram423_run0 : Option (Grid 11) := box36653_15_gram423_run0Rows.map Grid.ofRows
private theorem box36653_15_gram423_run0_eq : (box36653_15_gram415_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram423_run0 := by decide +kernel

private theorem box36653_15_gram423_run : box36653_15_gram415_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram423_run0 :=
  box36653_15_gram423_run0_eq

private def box36653_15_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram423_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram423_left : Option (Grid 11) := box36653_15_gram423_leftRows.map Grid.ofRows
private theorem box36653_15_gram423_left_eq : splitChild? row36653Orientation.signs box36653_15_gram423_run0 0 0 0 8 (29194608781758) false = box36653_15_gram423_left := by decide +kernel

private def box36653_15_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram423_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram423_right : Option (Grid 11) := box36653_15_gram423_rightRows.map Grid.ofRows
private theorem box36653_15_gram423_right_eq : splitChild? row36653Orientation.signs box36653_15_gram423_run0 0 0 0 8 (29194608781758) true = box36653_15_gram423_right := by decide +kernel

private def box36653_15_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram423_left.bind (run row36653Orientation.signs 8 0xa052605265206120a2856083408182508150))).map Grid.toRows)
private def box36653_15_gram424_run0 : Option (Grid 11) := box36653_15_gram424_run0Rows.map Grid.ofRows
private theorem box36653_15_gram424_run0_eq : (box36653_15_gram423_left.bind (run row36653Orientation.signs 8 0xa052605265206120a2856083408182508150)) = box36653_15_gram424_run0 := by decide +kernel

private def box36653_15_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram424_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_15_gram424_run8 : Option (Grid 11) := box36653_15_gram424_run8Rows.map Grid.ofRows
private theorem box36653_15_gram424_run8_eq : (box36653_15_gram424_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_15_gram424_run8 := by decide +kernel

private theorem box36653_15_gram424_run : box36653_15_gram423_left.bind (run row36653Orientation.signs 9 0xa052605265206120a2856083408182508150) = box36653_15_gram424_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052605265206120a2856083408182508150 box36653_15_gram424_run0_eq (box36653_15_gram424_run8_eq)

private def box36653_15_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram424_run8 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram424_left : Option (Grid 11) := box36653_15_gram424_leftRows.map Grid.ofRows
private theorem box36653_15_gram424_left_eq : splitChild? row36653Orientation.signs box36653_15_gram424_run8 0 0 5 8 (-78309170554478) false = box36653_15_gram424_left := by decide +kernel

private def box36653_15_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram424_run8 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram424_right : Option (Grid 11) := box36653_15_gram424_rightRows.map Grid.ofRows
private theorem box36653_15_gram424_right_eq : splitChild? row36653Orientation.signs box36653_15_gram424_run8 0 0 5 8 (-78309170554478) true = box36653_15_gram424_right := by decide +kernel

private def box36653_15_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram424_left.bind (run row36653Orientation.signs 4 0x64a0a680a685a085))).map Grid.toRows)
private def box36653_15_gram425_run0 : Option (Grid 11) := box36653_15_gram425_run0Rows.map Grid.ofRows
private theorem box36653_15_gram425_run0_eq : (box36653_15_gram424_left.bind (run row36653Orientation.signs 4 0x64a0a680a685a085)) = box36653_15_gram425_run0 := by decide +kernel

private theorem box36653_15_gram425_run : box36653_15_gram424_left.bind (run row36653Orientation.signs 4 0x64a0a680a685a085) = box36653_15_gram425_run0 :=
  box36653_15_gram425_run0_eq

private def box36653_15_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram425_run0 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram425_left : Option (Grid 11) := box36653_15_gram425_leftRows.map Grid.ofRows
private theorem box36653_15_gram425_left_eq : splitChild? row36653Orientation.signs box36653_15_gram425_run0 0 0 0 5 (188816934543098) false = box36653_15_gram425_left := by decide +kernel

private def box36653_15_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram425_run0 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram425_right : Option (Grid 11) := box36653_15_gram425_rightRows.map Grid.ofRows
private theorem box36653_15_gram425_right_eq : splitChild? row36653Orientation.signs box36653_15_gram425_run0 0 0 0 5 (188816934543098) true = box36653_15_gram425_right := by decide +kernel

private def box36653_15_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram425_left.bind (run row36653Orientation.signs 8 0x63213210618461323280318082508150615021506520))).map Grid.toRows)
private def box36653_15_gram426_run0 : Option (Grid 11) := box36653_15_gram426_run0Rows.map Grid.ofRows
private theorem box36653_15_gram426_run0_eq : (box36653_15_gram425_left.bind (run row36653Orientation.signs 8 0x63213210618461323280318082508150615021506520)) = box36653_15_gram426_run0 := by decide +kernel

private def box36653_15_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram426_run0.bind (run row36653Orientation.signs 3 0x632132106184))).map Grid.toRows)
private def box36653_15_gram426_run8 : Option (Grid 11) := box36653_15_gram426_run8Rows.map Grid.ofRows
private theorem box36653_15_gram426_run8_eq : (box36653_15_gram426_run0.bind (run row36653Orientation.signs 3 0x632132106184)) = box36653_15_gram426_run8 := by decide +kernel

private theorem box36653_15_gram426_run : box36653_15_gram425_left.bind (run row36653Orientation.signs 11 0x63213210618461323280318082508150615021506520) = box36653_15_gram426_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x63213210618461323280318082508150615021506520 box36653_15_gram426_run0_eq (box36653_15_gram426_run8_eq)

def box36653_15_gram426 : Tree 11 := .close 11 0x63213210618461323280318082508150615021506520
private theorem box36653_15_gram426_checked : box36653_15_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram425_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram426_run (by decide +kernel)

private def box36653_15_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram425_right.bind (run row36653Orientation.signs 8 0x632132106184216381623162612032106184318081502150))).map Grid.toRows)
private def box36653_15_gram427_run0 : Option (Grid 11) := box36653_15_gram427_run0Rows.map Grid.ofRows
private theorem box36653_15_gram427_run0_eq : (box36653_15_gram425_right.bind (run row36653Orientation.signs 8 0x632132106184216381623162612032106184318081502150)) = box36653_15_gram427_run0 := by decide +kernel

private def box36653_15_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram427_run0.bind (run row36653Orientation.signs 4 0x6321321061842163))).map Grid.toRows)
private def box36653_15_gram427_run8 : Option (Grid 11) := box36653_15_gram427_run8Rows.map Grid.ofRows
private theorem box36653_15_gram427_run8_eq : (box36653_15_gram427_run0.bind (run row36653Orientation.signs 4 0x6321321061842163)) = box36653_15_gram427_run8 := by decide +kernel

private theorem box36653_15_gram427_run : box36653_15_gram425_right.bind (run row36653Orientation.signs 12 0x632132106184216381623162612032106184318081502150) = box36653_15_gram427_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x632132106184216381623162612032106184318081502150 box36653_15_gram427_run0_eq (box36653_15_gram427_run8_eq)

def box36653_15_gram427 : Tree 11 := .close 12 0x632132106184216381623162612032106184318081502150
private theorem box36653_15_gram427_checked : box36653_15_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram425_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram427_run (by decide +kernel)

def box36653_15_gram425 : Tree 11 := .split 4 0x64a0a680a685a085 0 5 (188816934543098) box36653_15_gram426 box36653_15_gram427
private theorem box36653_15_gram425_checked : box36653_15_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram424_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram425_run box36653_15_gram425_left_eq box36653_15_gram425_right_eq box36653_15_gram426_checked box36653_15_gram427_checked

private def box36653_15_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram424_right.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a05480a685a08540515480))).map Grid.toRows)
private def box36653_15_gram428_run0 : Option (Grid 11) := box36653_15_gram428_run0Rows.map Grid.ofRows
private theorem box36653_15_gram428_run0_eq : (box36653_15_gram424_right.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a05480a685a08540515480)) = box36653_15_gram428_run0 := by decide +kernel

private def box36653_15_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram428_run0.bind (run row36653Orientation.signs 4 0x5420541042864086))).map Grid.toRows)
private def box36653_15_gram428_run8 : Option (Grid 11) := box36653_15_gram428_run8Rows.map Grid.ofRows
private theorem box36653_15_gram428_run8_eq : (box36653_15_gram428_run0.bind (run row36653Orientation.signs 4 0x5420541042864086)) = box36653_15_gram428_run8 := by decide +kernel

private theorem box36653_15_gram428_run : box36653_15_gram424_right.bind (run row36653Orientation.signs 12 0x54205410428640866084405164a05480a685a08540515480) = box36653_15_gram428_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x54205410428640866084405164a05480a685a08540515480 box36653_15_gram428_run0_eq (box36653_15_gram428_run8_eq)

def box36653_15_gram428 : Tree 11 := .close 12 0x54205410428640866084405164a05480a685a08540515480
private theorem box36653_15_gram428_checked : box36653_15_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram424_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram428_run (by decide +kernel)

def box36653_15_gram424 : Tree 11 := .split 9 0xa052605265206120a2856083408182508150 5 8 (-78309170554478) box36653_15_gram425 box36653_15_gram428
private theorem box36653_15_gram424_checked : box36653_15_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram423_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram424_run box36653_15_gram424_left_eq box36653_15_gram424_right_eq box36653_15_gram425_checked box36653_15_gram428_checked

private theorem box36653_15_gram429_run : box36653_15_gram423_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram423_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram423_right

private def box36653_15_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram423_right 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram429_left : Option (Grid 11) := box36653_15_gram429_leftRows.map Grid.ofRows
private theorem box36653_15_gram429_left_eq : splitChild? row36653Orientation.signs box36653_15_gram423_right 0 0 5 8 (-78309170554478) false = box36653_15_gram429_left := by decide +kernel

private def box36653_15_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram423_right 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram429_right : Option (Grid 11) := box36653_15_gram429_rightRows.map Grid.ofRows
private theorem box36653_15_gram429_right_eq : splitChild? row36653Orientation.signs box36653_15_gram423_right 0 0 5 8 (-78309170554478) true = box36653_15_gram429_right := by decide +kernel

private def box36653_15_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram429_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_15_gram430_run0 : Option (Grid 11) := box36653_15_gram430_run0Rows.map Grid.ofRows
private theorem box36653_15_gram430_run0_eq : (box36653_15_gram429_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_15_gram430_run0 := by decide +kernel

private theorem box36653_15_gram430_run : box36653_15_gram429_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_15_gram430_run0 :=
  box36653_15_gram430_run0_eq

private def box36653_15_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram430_run0 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram430_left : Option (Grid 11) := box36653_15_gram430_leftRows.map Grid.ofRows
private theorem box36653_15_gram430_left_eq : splitChild? row36653Orientation.signs box36653_15_gram430_run0 0 0 0 5 (188816934543098) false = box36653_15_gram430_left := by decide +kernel

private def box36653_15_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram430_run0 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram430_right : Option (Grid 11) := box36653_15_gram430_rightRows.map Grid.ofRows
private theorem box36653_15_gram430_right_eq : splitChild? row36653Orientation.signs box36653_15_gram430_run0 0 0 0 5 (188816934543098) true = box36653_15_gram430_right := by decide +kernel

private def box36653_15_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram430_left.bind (run row36653Orientation.signs 8 0x6321618464538162653261325310321031626152618464a043803210a685a0856582a0526032408132803180825081502150))).map Grid.toRows)
private def box36653_15_gram431_run0 : Option (Grid 11) := box36653_15_gram431_run0Rows.map Grid.ofRows
private theorem box36653_15_gram431_run0_eq : (box36653_15_gram430_left.bind (run row36653Orientation.signs 8 0x6321618464538162653261325310321031626152618464a043803210a685a0856582a0526032408132803180825081502150)) = box36653_15_gram431_run0 := by decide +kernel

private def box36653_15_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram431_run0.bind (run row36653Orientation.signs 8 0x6321618464538162653261325310321031626152618464a043803210a685a0856582))).map Grid.toRows)
private def box36653_15_gram431_run8 : Option (Grid 11) := box36653_15_gram431_run8Rows.map Grid.ofRows
private theorem box36653_15_gram431_run8_eq : (box36653_15_gram431_run0.bind (run row36653Orientation.signs 8 0x6321618464538162653261325310321031626152618464a043803210a685a0856582)) = box36653_15_gram431_run8 := by decide +kernel

private def box36653_15_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram431_run8.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162))).map Grid.toRows)
private def box36653_15_gram431_run16 : Option (Grid 11) := box36653_15_gram431_run16Rows.map Grid.ofRows
private theorem box36653_15_gram431_run16_eq : (box36653_15_gram431_run8.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162)) = box36653_15_gram431_run16 := by decide +kernel

private def box36653_15_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram431_run16.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_15_gram431_run24 : Option (Grid 11) := box36653_15_gram431_run24Rows.map Grid.ofRows
private theorem box36653_15_gram431_run24_eq : (box36653_15_gram431_run16.bind (run row36653Orientation.signs 1 0x6321)) = box36653_15_gram431_run24 := by decide +kernel

private theorem box36653_15_gram431_run : box36653_15_gram430_left.bind (run row36653Orientation.signs 25 0x6321618464538162653261325310321031626152618464a043803210a685a0856582a0526032408132803180825081502150) = box36653_15_gram431_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x6321618464538162653261325310321031626152618464a043803210a685a0856582a0526032408132803180825081502150 box36653_15_gram431_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x6321618464538162653261325310321031626152618464a043803210a685a0856582 box36653_15_gram431_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x632161846453816265326132531032103162 box36653_15_gram431_run16_eq (box36653_15_gram431_run24_eq)))

def box36653_15_gram431 : Tree 11 := .close 25 0x6321618464538162653261325310321031626152618464a043803210a685a0856582a0526032408132803180825081502150
private theorem box36653_15_gram431_checked : box36653_15_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram430_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram431_run (by decide +kernel)

private def box36653_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram430_right.bind (run row36653Orientation.signs 8 0x64a04051a085a052603253103210a685a28565823180825081502150))).map Grid.toRows)
private def box36653_15_gram432_run0 : Option (Grid 11) := box36653_15_gram432_run0Rows.map Grid.ofRows
private theorem box36653_15_gram432_run0_eq : (box36653_15_gram430_right.bind (run row36653Orientation.signs 8 0x64a04051a085a052603253103210a685a28565823180825081502150)) = box36653_15_gram432_run0 := by decide +kernel

private def box36653_15_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram432_run0.bind (run row36653Orientation.signs 6 0x64a04051a085a05260325310))).map Grid.toRows)
private def box36653_15_gram432_run8 : Option (Grid 11) := box36653_15_gram432_run8Rows.map Grid.ofRows
private theorem box36653_15_gram432_run8_eq : (box36653_15_gram432_run0.bind (run row36653Orientation.signs 6 0x64a04051a085a05260325310)) = box36653_15_gram432_run8 := by decide +kernel

private theorem box36653_15_gram432_run : box36653_15_gram430_right.bind (run row36653Orientation.signs 14 0x64a04051a085a052603253103210a685a28565823180825081502150) = box36653_15_gram432_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x64a04051a085a052603253103210a685a28565823180825081502150 box36653_15_gram432_run0_eq (box36653_15_gram432_run8_eq)

private def box36653_15_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram432_run8 0 0 0 8 (41473249224938) false).map Grid.toRows)
private def box36653_15_gram432_left : Option (Grid 11) := box36653_15_gram432_leftRows.map Grid.ofRows
private theorem box36653_15_gram432_left_eq : splitChild? row36653Orientation.signs box36653_15_gram432_run8 0 0 0 8 (41473249224938) false = box36653_15_gram432_left := by decide +kernel

private def box36653_15_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram432_run8 0 0 0 8 (41473249224938) true).map Grid.toRows)
private def box36653_15_gram432_right : Option (Grid 11) := box36653_15_gram432_rightRows.map Grid.ofRows
private theorem box36653_15_gram432_right_eq : splitChild? row36653Orientation.signs box36653_15_gram432_run8 0 0 0 8 (41473249224938) true = box36653_15_gram432_right := by decide +kernel

private def box36653_15_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram432_left.bind (run row36653Orientation.signs 8 0x408660846032326164a06120321060a46184408164a0a68031808150))).map Grid.toRows)
private def box36653_15_gram433_run0 : Option (Grid 11) := box36653_15_gram433_run0Rows.map Grid.ofRows
private theorem box36653_15_gram433_run0_eq : (box36653_15_gram432_left.bind (run row36653Orientation.signs 8 0x408660846032326164a06120321060a46184408164a0a68031808150)) = box36653_15_gram433_run0 := by decide +kernel

private def box36653_15_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram433_run0.bind (run row36653Orientation.signs 6 0x408660846032326164a06120))).map Grid.toRows)
private def box36653_15_gram433_run8 : Option (Grid 11) := box36653_15_gram433_run8Rows.map Grid.ofRows
private theorem box36653_15_gram433_run8_eq : (box36653_15_gram433_run0.bind (run row36653Orientation.signs 6 0x408660846032326164a06120)) = box36653_15_gram433_run8 := by decide +kernel

private theorem box36653_15_gram433_run : box36653_15_gram432_left.bind (run row36653Orientation.signs 14 0x408660846032326164a06120321060a46184408164a0a68031808150) = box36653_15_gram433_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x408660846032326164a06120321060a46184408164a0a68031808150 box36653_15_gram433_run0_eq (box36653_15_gram433_run8_eq)

def box36653_15_gram433 : Tree 11 := .close 14 0x408660846032326164a06120321060a46184408164a0a68031808150
private theorem box36653_15_gram433_checked : box36653_15_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram432_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram433_run (by decide +kernel)

private def box36653_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram432_right.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084316261526052653264a053103210a685a0856184658240815380318082508150))).map Grid.toRows)
private def box36653_15_gram434_run0 : Option (Grid 11) := box36653_15_gram434_run0Rows.map Grid.ofRows
private theorem box36653_15_gram434_run0_eq : (box36653_15_gram432_right.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084316261526052653264a053103210a685a0856184658240815380318082508150)) = box36653_15_gram434_run0 := by decide +kernel

private def box36653_15_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram434_run0.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084316261526052653264a053103210a685))).map Grid.toRows)
private def box36653_15_gram434_run8 : Option (Grid 11) := box36653_15_gram434_run8Rows.map Grid.ofRows
private theorem box36653_15_gram434_run8_eq : (box36653_15_gram434_run0.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084316261526052653264a053103210a685)) = box36653_15_gram434_run8 := by decide +kernel

private def box36653_15_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram434_run8.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084))).map Grid.toRows)
private def box36653_15_gram434_run16 : Option (Grid 11) := box36653_15_gram434_run16Rows.map Grid.ofRows
private theorem box36653_15_gram434_run16_eq : (box36653_15_gram434_run8.bind (run row36653Orientation.signs 8 0x215331626132326163216120321061846084)) = box36653_15_gram434_run16 := by decide +kernel

private def box36653_15_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram434_run16.bind (run row36653Orientation.signs 1 0x2153))).map Grid.toRows)
private def box36653_15_gram434_run24 : Option (Grid 11) := box36653_15_gram434_run24Rows.map Grid.ofRows
private theorem box36653_15_gram434_run24_eq : (box36653_15_gram434_run16.bind (run row36653Orientation.signs 1 0x2153)) = box36653_15_gram434_run24 := by decide +kernel

private theorem box36653_15_gram434_run : box36653_15_gram432_right.bind (run row36653Orientation.signs 25 0x215331626132326163216120321061846084316261526052653264a053103210a685a0856184658240815380318082508150) = box36653_15_gram434_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x215331626132326163216120321061846084316261526052653264a053103210a685a0856184658240815380318082508150 box36653_15_gram434_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x215331626132326163216120321061846084316261526052653264a053103210a685 box36653_15_gram434_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x215331626132326163216120321061846084 box36653_15_gram434_run16_eq (box36653_15_gram434_run24_eq)))

def box36653_15_gram434 : Tree 11 := .close 25 0x215331626132326163216120321061846084316261526052653264a053103210a685a0856184658240815380318082508150
private theorem box36653_15_gram434_checked : box36653_15_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram432_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram434_run (by decide +kernel)

def box36653_15_gram432 : Tree 11 := .split 14 0x64a04051a085a052603253103210a685a28565823180825081502150 0 8 (41473249224938) box36653_15_gram433 box36653_15_gram434
private theorem box36653_15_gram432_checked : box36653_15_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram430_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram432_run box36653_15_gram432_left_eq box36653_15_gram432_right_eq box36653_15_gram433_checked box36653_15_gram434_checked

def box36653_15_gram430 : Tree 11 := .split 2 0xa2858250 0 5 (188816934543098) box36653_15_gram431 box36653_15_gram432
private theorem box36653_15_gram430_checked : box36653_15_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram429_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram430_run box36653_15_gram430_left_eq box36653_15_gram430_right_eq box36653_15_gram431_checked box36653_15_gram432_checked

private def box36653_15_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram429_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250))).map Grid.toRows)
private def box36653_15_gram435_run0 : Option (Grid 11) := box36653_15_gram435_run0Rows.map Grid.ofRows
private theorem box36653_15_gram435_run0_eq : (box36653_15_gram429_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250)) = box36653_15_gram435_run0 := by decide +kernel

private theorem box36653_15_gram435_run : box36653_15_gram429_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250) = box36653_15_gram435_run0 :=
  box36653_15_gram435_run0_eq

private def box36653_15_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram435_run0 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram435_left : Option (Grid 11) := box36653_15_gram435_leftRows.map Grid.ofRows
private theorem box36653_15_gram435_left_eq : splitChild? row36653Orientation.signs box36653_15_gram435_run0 0 0 0 5 (188816934543098) false = box36653_15_gram435_left := by decide +kernel

private def box36653_15_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram435_run0 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram435_right : Option (Grid 11) := box36653_15_gram435_rightRows.map Grid.ofRows
private theorem box36653_15_gram435_right_eq : splitChild? row36653Orientation.signs box36653_15_gram435_run0 0 0 0 5 (188816934543098) true = box36653_15_gram435_right := by decide +kernel

private def box36653_15_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram435_left.bind (run row36653Orientation.signs 8 0x421040866052405164a06520542042866084405164a05480a685a08565824051548082502150))).map Grid.toRows)
private def box36653_15_gram436_run0 : Option (Grid 11) := box36653_15_gram436_run0Rows.map Grid.ofRows
private theorem box36653_15_gram436_run0_eq : (box36653_15_gram435_left.bind (run row36653Orientation.signs 8 0x421040866052405164a06520542042866084405164a05480a685a08565824051548082502150)) = box36653_15_gram436_run0 := by decide +kernel

private def box36653_15_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram436_run0.bind (run row36653Orientation.signs 8 0x421040866052405164a06520542042866084405164a0))).map Grid.toRows)
private def box36653_15_gram436_run8 : Option (Grid 11) := box36653_15_gram436_run8Rows.map Grid.ofRows
private theorem box36653_15_gram436_run8_eq : (box36653_15_gram436_run0.bind (run row36653Orientation.signs 8 0x421040866052405164a06520542042866084405164a0)) = box36653_15_gram436_run8 := by decide +kernel

private def box36653_15_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram436_run8.bind (run row36653Orientation.signs 3 0x421040866052))).map Grid.toRows)
private def box36653_15_gram436_run16 : Option (Grid 11) := box36653_15_gram436_run16Rows.map Grid.ofRows
private theorem box36653_15_gram436_run16_eq : (box36653_15_gram436_run8.bind (run row36653Orientation.signs 3 0x421040866052)) = box36653_15_gram436_run16 := by decide +kernel

private theorem box36653_15_gram436_run : box36653_15_gram435_left.bind (run row36653Orientation.signs 19 0x421040866052405164a06520542042866084405164a05480a685a08565824051548082502150) = box36653_15_gram436_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x421040866052405164a06520542042866084405164a05480a685a08565824051548082502150 box36653_15_gram436_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x421040866052405164a06520542042866084405164a0 box36653_15_gram436_run8_eq (box36653_15_gram436_run16_eq))

def box36653_15_gram436 : Tree 11 := .close 19 0x421040866052405164a06520542042866084405164a05480a685a08565824051548082502150
private theorem box36653_15_gram436_checked : box36653_15_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram435_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram436_run (by decide +kernel)

private def box36653_15_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram435_right.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685a0856582603240813180825081502150))).map Grid.toRows)
private def box36653_15_gram437_run0 : Option (Grid 11) := box36653_15_gram437_run0Rows.map Grid.ofRows
private theorem box36653_15_gram437_run0_eq : (box36653_15_gram435_right.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685a0856582603240813180825081502150)) = box36653_15_gram437_run0 := by decide +kernel

private def box36653_15_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram437_run0.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685))).map Grid.toRows)
private def box36653_15_gram437_run8 : Option (Grid 11) := box36653_15_gram437_run8Rows.map Grid.ofRows
private theorem box36653_15_gram437_run8_eq : (box36653_15_gram437_run0.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685)) = box36653_15_gram437_run8 := by decide +kernel

private def box36653_15_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram437_run8.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a68560856184))).map Grid.toRows)
private def box36653_15_gram437_run16 : Option (Grid 11) := box36653_15_gram437_run16Rows.map Grid.ofRows
private theorem box36653_15_gram437_run16_eq : (box36653_15_gram437_run8.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a68560856184)) = box36653_15_gram437_run16 := by decide +kernel

private def box36653_15_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram437_run16.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a0321061843162))).map Grid.toRows)
private def box36653_15_gram437_run24 : Option (Grid 11) := box36653_15_gram437_run24Rows.map Grid.ofRows
private theorem box36653_15_gram437_run24_eq : (box36653_15_gram437_run16.bind (run row36653Orientation.signs 8 0x106331626052653232616321321061843162613264a0321061843162)) = box36653_15_gram437_run24 := by decide +kernel

private def box36653_15_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram437_run24.bind (run row36653Orientation.signs 6 0x106331626052653232616321))).map Grid.toRows)
private def box36653_15_gram437_run32 : Option (Grid 11) := box36653_15_gram437_run32Rows.map Grid.ofRows
private theorem box36653_15_gram437_run32_eq : (box36653_15_gram437_run24.bind (run row36653Orientation.signs 6 0x106331626052653232616321)) = box36653_15_gram437_run32 := by decide +kernel

private theorem box36653_15_gram437_run : box36653_15_gram435_right.bind (run row36653Orientation.signs 38 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685a0856582603240813180825081502150) = box36653_15_gram437_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685a0856582603240813180825081502150 box36653_15_gram437_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685 box36653_15_gram437_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a68560856184 box36653_15_gram437_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x106331626052653232616321321061843162613264a0321061843162 box36653_15_gram437_run24_eq (box36653_15_gram437_run32_eq))))

def box36653_15_gram437 : Tree 11 := .close 38 0x106331626052653232616321321061843162613264a03210618431626132405164a054806120a6856085618460526532405164a0548053103210a685a0856582603240813180825081502150
private theorem box36653_15_gram437_checked : box36653_15_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram435_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram437_run (by decide +kernel)

def box36653_15_gram435 : Tree 11 := .split 4 0x4051a052a2858250 0 5 (188816934543098) box36653_15_gram436 box36653_15_gram437
private theorem box36653_15_gram435_checked : box36653_15_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram429_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram435_run box36653_15_gram435_left_eq box36653_15_gram435_right_eq box36653_15_gram436_checked box36653_15_gram437_checked

def box36653_15_gram429 : Tree 11 := .split 0 0x0 5 8 (-78309170554478) box36653_15_gram430 box36653_15_gram435
private theorem box36653_15_gram429_checked : box36653_15_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram423_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram429_run box36653_15_gram429_left_eq box36653_15_gram429_right_eq box36653_15_gram430_checked box36653_15_gram435_checked

def box36653_15_gram423 : Tree 11 := .split 1 0x2150 0 8 (29194608781758) box36653_15_gram424 box36653_15_gram429
private theorem box36653_15_gram423_checked : box36653_15_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram415_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram423_run box36653_15_gram423_left_eq box36653_15_gram423_right_eq box36653_15_gram424_checked box36653_15_gram429_checked

def box36653_15_gram415 : Tree 11 := .split 0 0x0 0 5 (176538294099918) box36653_15_gram416 box36653_15_gram423
private theorem box36653_15_gram415_checked : box36653_15_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram414_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram415_run box36653_15_gram415_left_eq box36653_15_gram415_right_eq box36653_15_gram416_checked box36653_15_gram423_checked

private def box36653_15_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram414_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_15_gram438_run0 : Option (Grid 11) := box36653_15_gram438_run0Rows.map Grid.ofRows
private theorem box36653_15_gram438_run0_eq : (box36653_15_gram414_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_15_gram438_run0 := by decide +kernel

private theorem box36653_15_gram438_run : box36653_15_gram414_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_15_gram438_run0 :=
  box36653_15_gram438_run0_eq

private def box36653_15_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram438_run0 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram438_left : Option (Grid 11) := box36653_15_gram438_leftRows.map Grid.ofRows
private theorem box36653_15_gram438_left_eq : splitChild? row36653Orientation.signs box36653_15_gram438_run0 0 0 0 5 (176538294099918) false = box36653_15_gram438_left := by decide +kernel

private def box36653_15_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram438_run0 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram438_right : Option (Grid 11) := box36653_15_gram438_rightRows.map Grid.ofRows
private theorem box36653_15_gram438_right_eq : splitChild? row36653Orientation.signs box36653_15_gram438_run0 0 0 0 5 (176538294099918) true = box36653_15_gram438_right := by decide +kernel

private def box36653_15_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram438_left.bind (run row36653Orientation.signs 8 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a18565824051548053803180825081502150))).map Grid.toRows)
private def box36653_15_gram439_run0 : Option (Grid 11) := box36653_15_gram439_run0Rows.map Grid.ofRows
private theorem box36653_15_gram439_run0_eq : (box36653_15_gram438_left.bind (run row36653Orientation.signs 8 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a18565824051548053803180825081502150)) = box36653_15_gram439_run0 := by decide +kernel

private def box36653_15_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram439_run0.bind (run row36653Orientation.signs 8 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a185))).map Grid.toRows)
private def box36653_15_gram439_run8 : Option (Grid 11) := box36653_15_gram439_run8Rows.map Grid.ofRows
private theorem box36653_15_gram439_run8_eq : (box36653_15_gram439_run0.bind (run row36653Orientation.signs 8 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a185)) = box36653_15_gram439_run8 := by decide +kernel

private def box36653_15_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram439_run8.bind (run row36653Orientation.signs 8 0x60846052648065406520642042104286608440515480645065206085))).map Grid.toRows)
private def box36653_15_gram439_run16 : Option (Grid 11) := box36653_15_gram439_run16Rows.map Grid.ofRows
private theorem box36653_15_gram439_run16_eq : (box36653_15_gram439_run8.bind (run row36653Orientation.signs 8 0x60846052648065406520642042104286608440515480645065206085)) = box36653_15_gram439_run16 := by decide +kernel

private def box36653_15_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram439_run16.bind (run row36653Orientation.signs 6 0x608460526480654065206420))).map Grid.toRows)
private def box36653_15_gram439_run24 : Option (Grid 11) := box36653_15_gram439_run24Rows.map Grid.ofRows
private theorem box36653_15_gram439_run24_eq : (box36653_15_gram439_run16.bind (run row36653Orientation.signs 6 0x608460526480654065206420)) = box36653_15_gram439_run24 := by decide +kernel

private theorem box36653_15_gram439_run : box36653_15_gram438_left.bind (run row36653Orientation.signs 30 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a18565824051548053803180825081502150) = box36653_15_gram439_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a18565824051548053803180825081502150 box36653_15_gram439_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a185 box36653_15_gram439_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x60846052648065406520642042104286608440515480645065206085 box36653_15_gram439_run16_eq (box36653_15_gram439_run24_eq)))

def box36653_15_gram439 : Tree 11 := .close 30 0x608460526480654065206420421042866084405154806450652060856532603254a14051548053103210a18565824051548053803180825081502150
private theorem box36653_15_gram439_checked : box36653_15_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram438_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram439_run (by decide +kernel)

private def box36653_15_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram438_right.bind (run row36653Orientation.signs 5 0x53106582318082508150))).map Grid.toRows)
private def box36653_15_gram440_run0 : Option (Grid 11) := box36653_15_gram440_run0Rows.map Grid.ofRows
private theorem box36653_15_gram440_run0_eq : (box36653_15_gram438_right.bind (run row36653Orientation.signs 5 0x53106582318082508150)) = box36653_15_gram440_run0 := by decide +kernel

private theorem box36653_15_gram440_run : box36653_15_gram438_right.bind (run row36653Orientation.signs 5 0x53106582318082508150) = box36653_15_gram440_run0 :=
  box36653_15_gram440_run0_eq

private def box36653_15_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram440_run0 0 0 0 8 (29194608781758) false).map Grid.toRows)
private def box36653_15_gram440_left : Option (Grid 11) := box36653_15_gram440_leftRows.map Grid.ofRows
private theorem box36653_15_gram440_left_eq : splitChild? row36653Orientation.signs box36653_15_gram440_run0 0 0 0 8 (29194608781758) false = box36653_15_gram440_left := by decide +kernel

private def box36653_15_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram440_run0 0 0 0 8 (29194608781758) true).map Grid.toRows)
private def box36653_15_gram440_right : Option (Grid 11) := box36653_15_gram440_rightRows.map Grid.ofRows
private theorem box36653_15_gram440_right_eq : splitChild? row36653Orientation.signs box36653_15_gram440_run0 0 0 0 8 (29194608781758) true = box36653_15_gram440_right := by decide +kernel

private def box36653_15_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram440_left.bind (run row36653Orientation.signs 8 0x541040866084645360524051658054804380652060856052653240815380328082508130))).map Grid.toRows)
private def box36653_15_gram441_run0 : Option (Grid 11) := box36653_15_gram441_run0Rows.map Grid.ofRows
private theorem box36653_15_gram441_run0_eq : (box36653_15_gram440_left.bind (run row36653Orientation.signs 8 0x541040866084645360524051658054804380652060856052653240815380328082508130)) = box36653_15_gram441_run0 := by decide +kernel

private def box36653_15_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram441_run0.bind (run row36653Orientation.signs 8 0x5410408660846453605240516580548043806520))).map Grid.toRows)
private def box36653_15_gram441_run8 : Option (Grid 11) := box36653_15_gram441_run8Rows.map Grid.ofRows
private theorem box36653_15_gram441_run8_eq : (box36653_15_gram441_run0.bind (run row36653Orientation.signs 8 0x5410408660846453605240516580548043806520)) = box36653_15_gram441_run8 := by decide +kernel

private def box36653_15_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram441_run8.bind (run row36653Orientation.signs 2 0x54104086))).map Grid.toRows)
private def box36653_15_gram441_run16 : Option (Grid 11) := box36653_15_gram441_run16Rows.map Grid.ofRows
private theorem box36653_15_gram441_run16_eq : (box36653_15_gram441_run8.bind (run row36653Orientation.signs 2 0x54104086)) = box36653_15_gram441_run16 := by decide +kernel

private theorem box36653_15_gram441_run : box36653_15_gram440_left.bind (run row36653Orientation.signs 18 0x541040866084645360524051658054804380652060856052653240815380328082508130) = box36653_15_gram441_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x541040866084645360524051658054804380652060856052653240815380328082508130 box36653_15_gram441_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5410408660846453605240516580548043806520 box36653_15_gram441_run8_eq (box36653_15_gram441_run16_eq))

def box36653_15_gram441 : Tree 11 := .close 18 0x541040866084645360524051658054804380652060856052653240815380328082508130
private theorem box36653_15_gram441_checked : box36653_15_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram440_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram441_run (by decide +kernel)

private def box36653_15_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram440_right.bind (run row36653Orientation.signs 8 0x5420541042864086608464536052405154804380652060846453603254a1405154804380a185658240515480538082508150))).map Grid.toRows)
private def box36653_15_gram442_run0 : Option (Grid 11) := box36653_15_gram442_run0Rows.map Grid.ofRows
private theorem box36653_15_gram442_run0_eq : (box36653_15_gram440_right.bind (run row36653Orientation.signs 8 0x5420541042864086608464536052405154804380652060846453603254a1405154804380a185658240515480538082508150)) = box36653_15_gram442_run0 := by decide +kernel

private def box36653_15_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram442_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464536052405154804380652060846453603254a140515480))).map Grid.toRows)
private def box36653_15_gram442_run8 : Option (Grid 11) := box36653_15_gram442_run8Rows.map Grid.ofRows
private theorem box36653_15_gram442_run8_eq : (box36653_15_gram442_run0.bind (run row36653Orientation.signs 8 0x5420541042864086608464536052405154804380652060846453603254a140515480)) = box36653_15_gram442_run8 := by decide +kernel

private def box36653_15_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram442_run8.bind (run row36653Orientation.signs 8 0x542054104286408660846453605240515480))).map Grid.toRows)
private def box36653_15_gram442_run16 : Option (Grid 11) := box36653_15_gram442_run16Rows.map Grid.ofRows
private theorem box36653_15_gram442_run16_eq : (box36653_15_gram442_run8.bind (run row36653Orientation.signs 8 0x542054104286408660846453605240515480)) = box36653_15_gram442_run16 := by decide +kernel

private def box36653_15_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram442_run16.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_15_gram442_run24 : Option (Grid 11) := box36653_15_gram442_run24Rows.map Grid.ofRows
private theorem box36653_15_gram442_run24_eq : (box36653_15_gram442_run16.bind (run row36653Orientation.signs 1 0x5420)) = box36653_15_gram442_run24 := by decide +kernel

private theorem box36653_15_gram442_run : box36653_15_gram440_right.bind (run row36653Orientation.signs 25 0x5420541042864086608464536052405154804380652060846453603254a1405154804380a185658240515480538082508150) = box36653_15_gram442_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x5420541042864086608464536052405154804380652060846453603254a1405154804380a185658240515480538082508150 box36653_15_gram442_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x5420541042864086608464536052405154804380652060846453603254a140515480 box36653_15_gram442_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x542054104286408660846453605240515480 box36653_15_gram442_run16_eq (box36653_15_gram442_run24_eq)))

def box36653_15_gram442 : Tree 11 := .close 25 0x5420541042864086608464536052405154804380652060846453603254a1405154804380a185658240515480538082508150
private theorem box36653_15_gram442_checked : box36653_15_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram440_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram442_run (by decide +kernel)

def box36653_15_gram440 : Tree 11 := .split 5 0x53106582318082508150 0 8 (29194608781758) box36653_15_gram441 box36653_15_gram442
private theorem box36653_15_gram440_checked : box36653_15_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram438_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram440_run box36653_15_gram440_left_eq box36653_15_gram440_right_eq box36653_15_gram441_checked box36653_15_gram442_checked

def box36653_15_gram438 : Tree 11 := .split 1 0x4051 0 5 (176538294099918) box36653_15_gram439 box36653_15_gram440
private theorem box36653_15_gram438_checked : box36653_15_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram414_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram438_run box36653_15_gram438_left_eq box36653_15_gram438_right_eq box36653_15_gram439_checked box36653_15_gram440_checked

def box36653_15_gram414 : Tree 11 := .split 0 0x0 5 8 (-53751889668118) box36653_15_gram415 box36653_15_gram438
theorem box36653_15_gram414_checked : box36653_15_gram414.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram413_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram414_run box36653_15_gram414_left_eq box36653_15_gram414_right_eq box36653_15_gram415_checked box36653_15_gram438_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
