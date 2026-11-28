module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_11_gram334_run : box36653_11_gram333_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram333_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram333_left

private def box36653_11_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram333_left 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram334_left : Option (Grid 11) := box36653_11_gram334_leftRows.map Grid.ofRows
private theorem box36653_11_gram334_left_eq : splitChild? row36653Orientation.signs box36653_11_gram333_left 0 0 5 8 (-49660330265027) false = box36653_11_gram334_left := by decide +kernel

private def box36653_11_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram333_left 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram334_right : Option (Grid 11) := box36653_11_gram334_rightRows.map Grid.ofRows
private theorem box36653_11_gram334_right_eq : splitChild? row36653Orientation.signs box36653_11_gram333_left 0 0 5 8 (-49660330265027) true = box36653_11_gram334_right := by decide +kernel

private theorem box36653_11_gram335_run : box36653_11_gram334_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram334_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram334_left

private def box36653_11_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram334_left 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram335_left : Option (Grid 11) := box36653_11_gram335_leftRows.map Grid.ofRows
private theorem box36653_11_gram335_left_eq : splitChild? row36653Orientation.signs box36653_11_gram334_left 0 0 0 5 (174423483979417) false = box36653_11_gram335_left := by decide +kernel

private def box36653_11_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram334_left 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram335_right : Option (Grid 11) := box36653_11_gram335_rightRows.map Grid.ofRows
private theorem box36653_11_gram335_right_eq : splitChild? row36653Orientation.signs box36653_11_gram334_left 0 0 0 5 (174423483979417) true = box36653_11_gram335_right := by decide +kernel

private def box36653_11_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram335_left.bind (run row36653Orientation.signs 5 0xa052a285405182502150))).map Grid.toRows)
private def box36653_11_gram336_run0 : Option (Grid 11) := box36653_11_gram336_run0Rows.map Grid.ofRows
private theorem box36653_11_gram336_run0_eq : (box36653_11_gram335_left.bind (run row36653Orientation.signs 5 0xa052a285405182502150)) = box36653_11_gram336_run0 := by decide +kernel

private theorem box36653_11_gram336_run : box36653_11_gram335_left.bind (run row36653Orientation.signs 5 0xa052a285405182502150) = box36653_11_gram336_run0 :=
  box36653_11_gram336_run0_eq

private def box36653_11_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram336_run0 0 0 0 8 (24707699522148) false).map Grid.toRows)
private def box36653_11_gram336_left : Option (Grid 11) := box36653_11_gram336_leftRows.map Grid.ofRows
private theorem box36653_11_gram336_left_eq : splitChild? row36653Orientation.signs box36653_11_gram336_run0 0 0 0 8 (24707699522148) false = box36653_11_gram336_left := by decide +kernel

private def box36653_11_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram336_run0 0 0 0 8 (24707699522148) true).map Grid.toRows)
private def box36653_11_gram336_right : Option (Grid 11) := box36653_11_gram336_rightRows.map Grid.ofRows
private theorem box36653_11_gram336_right_eq : splitChild? row36653Orientation.signs box36653_11_gram336_run0 0 0 0 8 (24707699522148) true = box36653_11_gram336_right := by decide +kernel

private def box36653_11_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram336_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a685a0856582405154808250))).map Grid.toRows)
private def box36653_11_gram337_run0 : Option (Grid 11) := box36653_11_gram337_run0Rows.map Grid.ofRows
private theorem box36653_11_gram337_run0_eq : (box36653_11_gram336_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a685a0856582405154808250)) = box36653_11_gram337_run0 := by decide +kernel

private def box36653_11_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram337_run0.bind (run row36653Orientation.signs 7 0x54205410428640866084405164a0))).map Grid.toRows)
private def box36653_11_gram337_run8 : Option (Grid 11) := box36653_11_gram337_run8Rows.map Grid.ofRows
private theorem box36653_11_gram337_run8_eq : (box36653_11_gram337_run0.bind (run row36653Orientation.signs 7 0x54205410428640866084405164a0)) = box36653_11_gram337_run8 := by decide +kernel

private theorem box36653_11_gram337_run : box36653_11_gram336_left.bind (run row36653Orientation.signs 15 0x54205410428640866084405164a0a6805480a685a0856582405154808250) = box36653_11_gram337_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x54205410428640866084405164a0a6805480a685a0856582405154808250 box36653_11_gram337_run0_eq (box36653_11_gram337_run8_eq)

def box36653_11_gram337 : Tree 11 := .close 15 0x54205410428640866084405164a0a6805480a685a0856582405154808250
private theorem box36653_11_gram337_checked : box36653_11_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram336_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram337_run (by decide +kernel)

private def box36653_11_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram336_right.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685a285a083658240515480318082508150))).map Grid.toRows)
private def box36653_11_gram338_run0 : Option (Grid 11) := box36653_11_gram338_run0Rows.map Grid.ofRows
private theorem box36653_11_gram338_run0_eq : (box36653_11_gram336_right.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685a285a083658240515480318082508150)) = box36653_11_gram338_run0 := by decide +kernel

private def box36653_11_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram338_run0.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685))).map Grid.toRows)
private def box36653_11_gram338_run8 : Option (Grid 11) := box36653_11_gram338_run8Rows.map Grid.ofRows
private theorem box36653_11_gram338_run8_eq : (box36653_11_gram338_run0.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685)) = box36653_11_gram338_run8 := by decide +kernel

private def box36653_11_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram338_run8.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480))).map Grid.toRows)
private def box36653_11_gram338_run16 : Option (Grid 11) := box36653_11_gram338_run16Rows.map Grid.ofRows
private theorem box36653_11_gram338_run16_eq : (box36653_11_gram338_run8.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480)) = box36653_11_gram338_run16 := by decide +kernel

private def box36653_11_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram338_run16.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a4805480))).map Grid.toRows)
private def box36653_11_gram338_run24 : Option (Grid 11) := box36653_11_gram338_run24Rows.map Grid.ofRows
private theorem box36653_11_gram338_run24_eq : (box36653_11_gram338_run16.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a680652054204286608460526532405164a0a4805480)) = box36653_11_gram338_run24 := by decide +kernel

private def box36653_11_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram338_run24.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a68065205420))).map Grid.toRows)
private def box36653_11_gram338_run32 : Option (Grid 11) := box36653_11_gram338_run32Rows.map Grid.ofRows
private theorem box36653_11_gram338_run32_eq : (box36653_11_gram338_run24.bind (run row36653Orientation.signs 8 0x42104286408660846052405164a0a68065205420)) = box36653_11_gram338_run32 := by decide +kernel

private def box36653_11_gram338_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram338_run32.bind (run row36653Orientation.signs 2 0x42104286))).map Grid.toRows)
private def box36653_11_gram338_run40 : Option (Grid 11) := box36653_11_gram338_run40Rows.map Grid.ofRows
private theorem box36653_11_gram338_run40_eq : (box36653_11_gram338_run32.bind (run row36653Orientation.signs 2 0x42104286)) = box36653_11_gram338_run40 := by decide +kernel

private theorem box36653_11_gram338_run : box36653_11_gram336_right.bind (run row36653Orientation.signs 42 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685a285a083658240515480318082508150) = box36653_11_gram338_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685a285a083658240515480318082508150 box36653_11_gram338_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685 box36653_11_gram338_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480 box36653_11_gram338_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x42104286408660846052405164a0a680652054204286608460526532405164a0a4805480 box36653_11_gram338_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x42104286408660846052405164a0a68065205420 box36653_11_gram338_run32_eq (box36653_11_gram338_run40_eq)))))

def box36653_11_gram338 : Tree 11 := .close 42 0x42104286408660846052405164a0a680652054204286608460526532405164a0a480548053a8a083a34040515480438040515480a085a05260524051548053103210a685a285a083658240515480318082508150
private theorem box36653_11_gram338_checked : box36653_11_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram336_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram338_run (by decide +kernel)

def box36653_11_gram336 : Tree 11 := .split 5 0xa052a285405182502150 0 8 (24707699522148) box36653_11_gram337 box36653_11_gram338
private theorem box36653_11_gram336_checked : box36653_11_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram335_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram336_run box36653_11_gram336_left_eq box36653_11_gram336_right_eq box36653_11_gram337_checked box36653_11_gram338_checked

private def box36653_11_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram335_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram339_run0 : Option (Grid 11) := box36653_11_gram339_run0Rows.map Grid.ofRows
private theorem box36653_11_gram339_run0_eq : (box36653_11_gram335_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram339_run0 := by decide +kernel

private theorem box36653_11_gram339_run : box36653_11_gram335_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram339_run0 :=
  box36653_11_gram339_run0_eq

private def box36653_11_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram339_run0 0 0 0 8 (24707699522148) false).map Grid.toRows)
private def box36653_11_gram339_left : Option (Grid 11) := box36653_11_gram339_leftRows.map Grid.ofRows
private theorem box36653_11_gram339_left_eq : splitChild? row36653Orientation.signs box36653_11_gram339_run0 0 0 0 8 (24707699522148) false = box36653_11_gram339_left := by decide +kernel

private def box36653_11_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram339_run0 0 0 0 8 (24707699522148) true).map Grid.toRows)
private def box36653_11_gram339_right : Option (Grid 11) := box36653_11_gram339_rightRows.map Grid.ofRows
private theorem box36653_11_gram339_right_eq : splitChild? row36653Orientation.signs box36653_11_gram339_run0 0 0 0 8 (24707699522148) true = box36653_11_gram339_right := by decide +kernel

private def box36653_11_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram339_left.bind (run row36653Orientation.signs 8 0x60526520a052605265205310a28560834081318082508150))).map Grid.toRows)
private def box36653_11_gram340_run0 : Option (Grid 11) := box36653_11_gram340_run0Rows.map Grid.ofRows
private theorem box36653_11_gram340_run0_eq : (box36653_11_gram339_left.bind (run row36653Orientation.signs 8 0x60526520a052605265205310a28560834081318082508150)) = box36653_11_gram340_run0 := by decide +kernel

private def box36653_11_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram340_run0.bind (run row36653Orientation.signs 4 0x60526520a0526052))).map Grid.toRows)
private def box36653_11_gram340_run8 : Option (Grid 11) := box36653_11_gram340_run8Rows.map Grid.ofRows
private theorem box36653_11_gram340_run8_eq : (box36653_11_gram340_run0.bind (run row36653Orientation.signs 4 0x60526520a0526052)) = box36653_11_gram340_run8 := by decide +kernel

private theorem box36653_11_gram340_run : box36653_11_gram339_left.bind (run row36653Orientation.signs 12 0x60526520a052605265205310a28560834081318082508150) = box36653_11_gram340_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x60526520a052605265205310a28560834081318082508150 box36653_11_gram340_run0_eq (box36653_11_gram340_run8_eq)

private def box36653_11_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram340_run8 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram340_left : Option (Grid 11) := box36653_11_gram340_leftRows.map Grid.ofRows
private theorem box36653_11_gram340_left_eq : splitChild? row36653Orientation.signs box36653_11_gram340_run8 0 0 5 8 (-74612961007905) false = box36653_11_gram340_left := by decide +kernel

private def box36653_11_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram340_run8 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram340_right : Option (Grid 11) := box36653_11_gram340_rightRows.map Grid.ofRows
private theorem box36653_11_gram340_right_eq : splitChild? row36653Orientation.signs box36653_11_gram340_run8 0 0 5 8 (-74612961007905) true = box36653_11_gram340_right := by decide +kernel

private def box36653_11_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram340_left.bind (run row36653Orientation.signs 8 0x5042425140515041548054104286408664a0a680a685a085))).map Grid.toRows)
private def box36653_11_gram341_run0 : Option (Grid 11) := box36653_11_gram341_run0Rows.map Grid.ofRows
private theorem box36653_11_gram341_run0_eq : (box36653_11_gram340_left.bind (run row36653Orientation.signs 8 0x5042425140515041548054104286408664a0a680a685a085)) = box36653_11_gram341_run0 := by decide +kernel

private def box36653_11_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram341_run0.bind (run row36653Orientation.signs 4 0x5042425140515041))).map Grid.toRows)
private def box36653_11_gram341_run8 : Option (Grid 11) := box36653_11_gram341_run8Rows.map Grid.ofRows
private theorem box36653_11_gram341_run8_eq : (box36653_11_gram341_run0.bind (run row36653Orientation.signs 4 0x5042425140515041)) = box36653_11_gram341_run8 := by decide +kernel

private theorem box36653_11_gram341_run : box36653_11_gram340_left.bind (run row36653Orientation.signs 12 0x5042425140515041548054104286408664a0a680a685a085) = box36653_11_gram341_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x5042425140515041548054104286408664a0a680a685a085 box36653_11_gram341_run0_eq (box36653_11_gram341_run8_eq)

def box36653_11_gram341 : Tree 11 := .close 12 0x5042425140515041548054104286408664a0a680a685a085
private theorem box36653_11_gram341_checked : box36653_11_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram340_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram341_run (by decide +kernel)

private def box36653_11_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram340_right.bind (run row36653Orientation.signs 8 0x54205410428640866084645360524051658054805380))).map Grid.toRows)
private def box36653_11_gram342_run0 : Option (Grid 11) := box36653_11_gram342_run0Rows.map Grid.ofRows
private theorem box36653_11_gram342_run0_eq : (box36653_11_gram340_right.bind (run row36653Orientation.signs 8 0x54205410428640866084645360524051658054805380)) = box36653_11_gram342_run0 := by decide +kernel

private def box36653_11_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram342_run0.bind (run row36653Orientation.signs 3 0x542054104286))).map Grid.toRows)
private def box36653_11_gram342_run8 : Option (Grid 11) := box36653_11_gram342_run8Rows.map Grid.ofRows
private theorem box36653_11_gram342_run8_eq : (box36653_11_gram342_run0.bind (run row36653Orientation.signs 3 0x542054104286)) = box36653_11_gram342_run8 := by decide +kernel

private theorem box36653_11_gram342_run : box36653_11_gram340_right.bind (run row36653Orientation.signs 11 0x54205410428640866084645360524051658054805380) = box36653_11_gram342_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x54205410428640866084645360524051658054805380 box36653_11_gram342_run0_eq (box36653_11_gram342_run8_eq)

def box36653_11_gram342 : Tree 11 := .close 11 0x54205410428640866084645360524051658054805380
private theorem box36653_11_gram342_checked : box36653_11_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram340_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram342_run (by decide +kernel)

def box36653_11_gram340 : Tree 11 := .split 12 0x60526520a052605265205310a28560834081318082508150 5 8 (-74612961007905) box36653_11_gram341 box36653_11_gram342
private theorem box36653_11_gram340_checked : box36653_11_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram340_run box36653_11_gram340_left_eq box36653_11_gram340_right_eq box36653_11_gram341_checked box36653_11_gram342_checked

private def box36653_11_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram339_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_11_gram343_run0 : Option (Grid 11) := box36653_11_gram343_run0Rows.map Grid.ofRows
private theorem box36653_11_gram343_run0_eq : (box36653_11_gram339_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram343_run0 := by decide +kernel

private theorem box36653_11_gram343_run : box36653_11_gram339_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_11_gram343_run0 :=
  box36653_11_gram343_run0_eq

private def box36653_11_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram343_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram343_left : Option (Grid 11) := box36653_11_gram343_leftRows.map Grid.ofRows
private theorem box36653_11_gram343_left_eq : splitChild? row36653Orientation.signs box36653_11_gram343_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram343_left := by decide +kernel

private def box36653_11_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram343_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram343_right : Option (Grid 11) := box36653_11_gram343_rightRows.map Grid.ofRows
private theorem box36653_11_gram343_right_eq : splitChild? row36653Orientation.signs box36653_11_gram343_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram343_right := by decide +kernel

private def box36653_11_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram343_left.bind (run row36653Orientation.signs 8 0x64a0a680a085a052a685a28565828250))).map Grid.toRows)
private def box36653_11_gram344_run0 : Option (Grid 11) := box36653_11_gram344_run0Rows.map Grid.ofRows
private theorem box36653_11_gram344_run0_eq : (box36653_11_gram343_left.bind (run row36653Orientation.signs 8 0x64a0a680a085a052a685a28565828250)) = box36653_11_gram344_run0 := by decide +kernel

private theorem box36653_11_gram344_run : box36653_11_gram343_left.bind (run row36653Orientation.signs 8 0x64a0a680a085a052a685a28565828250) = box36653_11_gram344_run0 :=
  box36653_11_gram344_run0_eq

private def box36653_11_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram344_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram344_left : Option (Grid 11) := box36653_11_gram344_leftRows.map Grid.ofRows
private theorem box36653_11_gram344_left_eq : splitChild? row36653Orientation.signs box36653_11_gram344_run0 0 0 0 5 (186899799350856) false = box36653_11_gram344_left := by decide +kernel

private def box36653_11_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram344_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram344_right : Option (Grid 11) := box36653_11_gram344_rightRows.map Grid.ofRows
private theorem box36653_11_gram344_right_eq : splitChild? row36653Orientation.signs box36653_11_gram344_run0 0 0 0 5 (186899799350856) true = box36653_11_gram344_right := by decide +kernel

private def box36653_11_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram344_left.bind (run row36653Orientation.signs 8 0x6321321061843162613264a061203210a68560856184658240813180825081502150))).map Grid.toRows)
private def box36653_11_gram345_run0 : Option (Grid 11) := box36653_11_gram345_run0Rows.map Grid.ofRows
private theorem box36653_11_gram345_run0_eq : (box36653_11_gram344_left.bind (run row36653Orientation.signs 8 0x6321321061843162613264a061203210a68560856184658240813180825081502150)) = box36653_11_gram345_run0 := by decide +kernel

private def box36653_11_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram345_run0.bind (run row36653Orientation.signs 8 0x6321321061843162613264a061203210a685))).map Grid.toRows)
private def box36653_11_gram345_run8 : Option (Grid 11) := box36653_11_gram345_run8Rows.map Grid.ofRows
private theorem box36653_11_gram345_run8_eq : (box36653_11_gram345_run0.bind (run row36653Orientation.signs 8 0x6321321061843162613264a061203210a685)) = box36653_11_gram345_run8 := by decide +kernel

private def box36653_11_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram345_run8.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_11_gram345_run16 : Option (Grid 11) := box36653_11_gram345_run16Rows.map Grid.ofRows
private theorem box36653_11_gram345_run16_eq : (box36653_11_gram345_run8.bind (run row36653Orientation.signs 1 0x6321)) = box36653_11_gram345_run16 := by decide +kernel

private theorem box36653_11_gram345_run : box36653_11_gram344_left.bind (run row36653Orientation.signs 17 0x6321321061843162613264a061203210a68560856184658240813180825081502150) = box36653_11_gram345_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6321321061843162613264a061203210a68560856184658240813180825081502150 box36653_11_gram345_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6321321061843162613264a061203210a685 box36653_11_gram345_run8_eq (box36653_11_gram345_run16_eq))

def box36653_11_gram345 : Tree 11 := .close 17 0x6321321061843162613264a061203210a68560856184658240813180825081502150
private theorem box36653_11_gram345_checked : box36653_11_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram344_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram345_run (by decide +kernel)

private def box36653_11_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram344_right.bind (run row36653Orientation.signs 8 0x63213210216331626120321060a4618431626152605264a03210a685a0856184658240813180825081502150))).map Grid.toRows)
private def box36653_11_gram346_run0 : Option (Grid 11) := box36653_11_gram346_run0Rows.map Grid.ofRows
private theorem box36653_11_gram346_run0_eq : (box36653_11_gram344_right.bind (run row36653Orientation.signs 8 0x63213210216331626120321060a4618431626152605264a03210a685a0856184658240813180825081502150)) = box36653_11_gram346_run0 := by decide +kernel

private def box36653_11_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram346_run0.bind (run row36653Orientation.signs 8 0x63213210216331626120321060a4618431626152605264a03210a685))).map Grid.toRows)
private def box36653_11_gram346_run8 : Option (Grid 11) := box36653_11_gram346_run8Rows.map Grid.ofRows
private theorem box36653_11_gram346_run8_eq : (box36653_11_gram346_run0.bind (run row36653Orientation.signs 8 0x63213210216331626120321060a4618431626152605264a03210a685)) = box36653_11_gram346_run8 := by decide +kernel

private def box36653_11_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram346_run8.bind (run row36653Orientation.signs 6 0x632132102163316261203210))).map Grid.toRows)
private def box36653_11_gram346_run16 : Option (Grid 11) := box36653_11_gram346_run16Rows.map Grid.ofRows
private theorem box36653_11_gram346_run16_eq : (box36653_11_gram346_run8.bind (run row36653Orientation.signs 6 0x632132102163316261203210)) = box36653_11_gram346_run16 := by decide +kernel

private theorem box36653_11_gram346_run : box36653_11_gram344_right.bind (run row36653Orientation.signs 22 0x63213210216331626120321060a4618431626152605264a03210a685a0856184658240813180825081502150) = box36653_11_gram346_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x63213210216331626120321060a4618431626152605264a03210a685a0856184658240813180825081502150 box36653_11_gram346_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x63213210216331626120321060a4618431626152605264a03210a685 box36653_11_gram346_run8_eq (box36653_11_gram346_run16_eq))

def box36653_11_gram346 : Tree 11 := .close 22 0x63213210216331626120321060a4618431626152605264a03210a685a0856184658240813180825081502150
private theorem box36653_11_gram346_checked : box36653_11_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram344_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram346_run (by decide +kernel)

def box36653_11_gram344 : Tree 11 := .split 8 0x64a0a680a085a052a685a28565828250 0 5 (186899799350856) box36653_11_gram345 box36653_11_gram346
private theorem box36653_11_gram344_checked : box36653_11_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram343_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram344_run box36653_11_gram344_left_eq box36653_11_gram344_right_eq box36653_11_gram345_checked box36653_11_gram346_checked

private def box36653_11_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram343_right.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a085a052605240515480a685a2856582405154808250))).map Grid.toRows)
private def box36653_11_gram347_run0 : Option (Grid 11) := box36653_11_gram347_run0Rows.map Grid.ofRows
private theorem box36653_11_gram347_run0_eq : (box36653_11_gram343_right.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a085a052605240515480a685a2856582405154808250)) = box36653_11_gram347_run0 := by decide +kernel

private def box36653_11_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram347_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a085a0526052))).map Grid.toRows)
private def box36653_11_gram347_run8 : Option (Grid 11) := box36653_11_gram347_run8Rows.map Grid.ofRows
private theorem box36653_11_gram347_run8_eq : (box36653_11_gram347_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a085a0526052)) = box36653_11_gram347_run8 := by decide +kernel

private def box36653_11_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram347_run8.bind (run row36653Orientation.signs 4 0x5420541042864086))).map Grid.toRows)
private def box36653_11_gram347_run16 : Option (Grid 11) := box36653_11_gram347_run16Rows.map Grid.ofRows
private theorem box36653_11_gram347_run16_eq : (box36653_11_gram347_run8.bind (run row36653Orientation.signs 4 0x5420541042864086)) = box36653_11_gram347_run16 := by decide +kernel

private theorem box36653_11_gram347_run : box36653_11_gram343_right.bind (run row36653Orientation.signs 20 0x54205410428640866084405164a0a6805480a085a052605240515480a685a2856582405154808250) = box36653_11_gram347_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x54205410428640866084405164a0a6805480a085a052605240515480a685a2856582405154808250 box36653_11_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x54205410428640866084405164a0a6805480a085a0526052 box36653_11_gram347_run8_eq (box36653_11_gram347_run16_eq))

def box36653_11_gram347 : Tree 11 := .close 20 0x54205410428640866084405164a0a6805480a085a052605240515480a685a2856582405154808250
private theorem box36653_11_gram347_checked : box36653_11_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram343_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram347_run (by decide +kernel)

def box36653_11_gram343 : Tree 11 := .split 1 0x4051 5 8 (-74612961007905) box36653_11_gram344 box36653_11_gram347
private theorem box36653_11_gram343_checked : box36653_11_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram339_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram343_run box36653_11_gram343_left_eq box36653_11_gram343_right_eq box36653_11_gram344_checked box36653_11_gram347_checked

def box36653_11_gram339 : Tree 11 := .split 1 0x2150 0 8 (24707699522148) box36653_11_gram340 box36653_11_gram343
private theorem box36653_11_gram339_checked : box36653_11_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram335_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram339_run box36653_11_gram339_left_eq box36653_11_gram339_right_eq box36653_11_gram340_checked box36653_11_gram343_checked

def box36653_11_gram335 : Tree 11 := .split 0 0x0 0 5 (174423483979417) box36653_11_gram336 box36653_11_gram339
private theorem box36653_11_gram335_checked : box36653_11_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram334_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram335_run box36653_11_gram335_left_eq box36653_11_gram335_right_eq box36653_11_gram336_checked box36653_11_gram339_checked

private def box36653_11_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram334_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_11_gram348_run0 : Option (Grid 11) := box36653_11_gram348_run0Rows.map Grid.ofRows
private theorem box36653_11_gram348_run0_eq : (box36653_11_gram334_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_11_gram348_run0 := by decide +kernel

private theorem box36653_11_gram348_run : box36653_11_gram334_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_11_gram348_run0 :=
  box36653_11_gram348_run0_eq

private def box36653_11_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram348_run0 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram348_left : Option (Grid 11) := box36653_11_gram348_leftRows.map Grid.ofRows
private theorem box36653_11_gram348_left_eq : splitChild? row36653Orientation.signs box36653_11_gram348_run0 0 0 0 5 (174423483979417) false = box36653_11_gram348_left := by decide +kernel

private def box36653_11_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram348_run0 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram348_right : Option (Grid 11) := box36653_11_gram348_rightRows.map Grid.ofRows
private theorem box36653_11_gram348_right_eq : splitChild? row36653Orientation.signs box36653_11_gram348_run0 0 0 0 5 (174423483979417) true = box36653_11_gram348_right := by decide +kernel

private def box36653_11_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram348_left.bind (run row36653Orientation.signs 8 0x6052654060846052405154806450652060856582405154808250))).map Grid.toRows)
private def box36653_11_gram349_run0 : Option (Grid 11) := box36653_11_gram349_run0Rows.map Grid.ofRows
private theorem box36653_11_gram349_run0_eq : (box36653_11_gram348_left.bind (run row36653Orientation.signs 8 0x6052654060846052405154806450652060856582405154808250)) = box36653_11_gram349_run0 := by decide +kernel

private def box36653_11_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram349_run0.bind (run row36653Orientation.signs 5 0x60526540608460524051))).map Grid.toRows)
private def box36653_11_gram349_run8 : Option (Grid 11) := box36653_11_gram349_run8Rows.map Grid.ofRows
private theorem box36653_11_gram349_run8_eq : (box36653_11_gram349_run0.bind (run row36653Orientation.signs 5 0x60526540608460524051)) = box36653_11_gram349_run8 := by decide +kernel

private theorem box36653_11_gram349_run : box36653_11_gram348_left.bind (run row36653Orientation.signs 13 0x6052654060846052405154806450652060856582405154808250) = box36653_11_gram349_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6052654060846052405154806450652060856582405154808250 box36653_11_gram349_run0_eq (box36653_11_gram349_run8_eq)

def box36653_11_gram349 : Tree 11 := .close 13 0x6052654060846052405154806450652060856582405154808250
private theorem box36653_11_gram349_checked : box36653_11_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram348_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram349_run (by decide +kernel)

private def box36653_11_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram348_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150))).map Grid.toRows)
private def box36653_11_gram350_run0 : Option (Grid 11) := box36653_11_gram350_run0Rows.map Grid.ofRows
private theorem box36653_11_gram350_run0_eq : (box36653_11_gram348_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150)) = box36653_11_gram350_run0 := by decide +kernel

private theorem box36653_11_gram350_run : box36653_11_gram348_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150) = box36653_11_gram350_run0 :=
  box36653_11_gram350_run0_eq

private def box36653_11_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram350_run0 0 0 5 8 (-24707699522149) false).map Grid.toRows)
private def box36653_11_gram350_left : Option (Grid 11) := box36653_11_gram350_leftRows.map Grid.ofRows
private theorem box36653_11_gram350_left_eq : splitChild? row36653Orientation.signs box36653_11_gram350_run0 0 0 5 8 (-24707699522149) false = box36653_11_gram350_left := by decide +kernel

private def box36653_11_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram350_run0 0 0 5 8 (-24707699522149) true).map Grid.toRows)
private def box36653_11_gram350_right : Option (Grid 11) := box36653_11_gram350_rightRows.map Grid.ofRows
private theorem box36653_11_gram350_right_eq : splitChild? row36653Orientation.signs box36653_11_gram350_run0 0 0 5 8 (-24707699522149) true = box36653_11_gram350_right := by decide +kernel

private def box36653_11_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram350_left.bind (run row36653Orientation.signs 8 0x6052604250616051405150416150652064205420421042868265618460846052405164a05480814065206120a685a08560856582405154808250))).map Grid.toRows)
private def box36653_11_gram351_run0 : Option (Grid 11) := box36653_11_gram351_run0Rows.map Grid.ofRows
private theorem box36653_11_gram351_run0_eq : (box36653_11_gram350_left.bind (run row36653Orientation.signs 8 0x6052604250616051405150416150652064205420421042868265618460846052405164a05480814065206120a685a08560856582405154808250)) = box36653_11_gram351_run0 := by decide +kernel

private def box36653_11_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram351_run0.bind (run row36653Orientation.signs 8 0x6052604250616051405150416150652064205420421042868265618460846052405164a0548081406520))).map Grid.toRows)
private def box36653_11_gram351_run8 : Option (Grid 11) := box36653_11_gram351_run8Rows.map Grid.ofRows
private theorem box36653_11_gram351_run8_eq : (box36653_11_gram351_run0.bind (run row36653Orientation.signs 8 0x6052604250616051405150416150652064205420421042868265618460846052405164a0548081406520)) = box36653_11_gram351_run8 := by decide +kernel

private def box36653_11_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram351_run8.bind (run row36653Orientation.signs 8 0x6052604250616051405150416150652064205420421042868265))).map Grid.toRows)
private def box36653_11_gram351_run16 : Option (Grid 11) := box36653_11_gram351_run16Rows.map Grid.ofRows
private theorem box36653_11_gram351_run16_eq : (box36653_11_gram351_run8.bind (run row36653Orientation.signs 8 0x6052604250616051405150416150652064205420421042868265)) = box36653_11_gram351_run16 := by decide +kernel

private def box36653_11_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram351_run16.bind (run row36653Orientation.signs 5 0x60526042506160514051))).map Grid.toRows)
private def box36653_11_gram351_run24 : Option (Grid 11) := box36653_11_gram351_run24Rows.map Grid.ofRows
private theorem box36653_11_gram351_run24_eq : (box36653_11_gram351_run16.bind (run row36653Orientation.signs 5 0x60526042506160514051)) = box36653_11_gram351_run24 := by decide +kernel

private theorem box36653_11_gram351_run : box36653_11_gram350_left.bind (run row36653Orientation.signs 29 0x6052604250616051405150416150652064205420421042868265618460846052405164a05480814065206120a685a08560856582405154808250) = box36653_11_gram351_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x6052604250616051405150416150652064205420421042868265618460846052405164a05480814065206120a685a08560856582405154808250 box36653_11_gram351_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x6052604250616051405150416150652064205420421042868265618460846052405164a0548081406520 box36653_11_gram351_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x6052604250616051405150416150652064205420421042868265 box36653_11_gram351_run16_eq (box36653_11_gram351_run24_eq)))

def box36653_11_gram351 : Tree 11 := .close 29 0x6052604250616051405150416150652064205420421042868265618460846052405164a05480814065206120a685a08560856582405154808250
private theorem box36653_11_gram351_checked : box36653_11_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram350_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram351_run (by decide +kernel)

private def box36653_11_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram350_right.bind (run row36653Orientation.signs 8 0x421042864086826565846084546364534051652054a84385608565825380))).map Grid.toRows)
private def box36653_11_gram352_run0 : Option (Grid 11) := box36653_11_gram352_run0Rows.map Grid.ofRows
private theorem box36653_11_gram352_run0_eq : (box36653_11_gram350_right.bind (run row36653Orientation.signs 8 0x421042864086826565846084546364534051652054a84385608565825380)) = box36653_11_gram352_run0 := by decide +kernel

private def box36653_11_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram352_run0.bind (run row36653Orientation.signs 7 0x4210428640868265658460845463))).map Grid.toRows)
private def box36653_11_gram352_run8 : Option (Grid 11) := box36653_11_gram352_run8Rows.map Grid.ofRows
private theorem box36653_11_gram352_run8_eq : (box36653_11_gram352_run0.bind (run row36653Orientation.signs 7 0x4210428640868265658460845463)) = box36653_11_gram352_run8 := by decide +kernel

private theorem box36653_11_gram352_run : box36653_11_gram350_right.bind (run row36653Orientation.signs 15 0x421042864086826565846084546364534051652054a84385608565825380) = box36653_11_gram352_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x421042864086826565846084546364534051652054a84385608565825380 box36653_11_gram352_run0_eq (box36653_11_gram352_run8_eq)

def box36653_11_gram352 : Tree 11 := .close 15 0x421042864086826565846084546364534051652054a84385608565825380
private theorem box36653_11_gram352_checked : box36653_11_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram350_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram352_run (by decide +kernel)

def box36653_11_gram350 : Tree 11 := .split 8 0xa0525310a28540813180825081502150 5 8 (-24707699522149) box36653_11_gram351 box36653_11_gram352
private theorem box36653_11_gram350_checked : box36653_11_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram348_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram350_run box36653_11_gram350_left_eq box36653_11_gram350_right_eq box36653_11_gram351_checked box36653_11_gram352_checked

def box36653_11_gram348 : Tree 11 := .split 1 0x4051 0 5 (174423483979417) box36653_11_gram349 box36653_11_gram350
private theorem box36653_11_gram348_checked : box36653_11_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram334_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram348_run box36653_11_gram348_left_eq box36653_11_gram348_right_eq box36653_11_gram349_checked box36653_11_gram350_checked

def box36653_11_gram334 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram335 box36653_11_gram348
theorem box36653_11_gram334_checked : box36653_11_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram333_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram334_run box36653_11_gram334_left_eq box36653_11_gram334_right_eq box36653_11_gram335_checked box36653_11_gram348_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
