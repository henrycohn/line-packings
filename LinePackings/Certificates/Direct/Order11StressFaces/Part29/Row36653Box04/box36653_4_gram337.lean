module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_4_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram336_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_4_gram337_run0 : Option (Grid 11) := box36653_4_gram337_run0Rows.map Grid.ofRows
private theorem box36653_4_gram337_run0_eq : (box36653_4_gram336_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_4_gram337_run0 := by decide +kernel

private theorem box36653_4_gram337_run : box36653_4_gram336_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_4_gram337_run0 :=
  box36653_4_gram337_run0_eq

private def box36653_4_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram337_run0 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram337_left : Option (Grid 11) := box36653_4_gram337_leftRows.map Grid.ofRows
private theorem box36653_4_gram337_left_eq : splitChild? row36653Orientation.signs box36653_4_gram337_run0 0 0 5 8 (-42575925275775) false = box36653_4_gram337_left := by decide +kernel

private def box36653_4_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram337_run0 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram337_right : Option (Grid 11) := box36653_4_gram337_rightRows.map Grid.ofRows
private theorem box36653_4_gram337_right_eq : splitChild? row36653Orientation.signs box36653_4_gram337_run0 0 0 5 8 (-42575925275775) true = box36653_4_gram337_right := by decide +kernel

private theorem box36653_4_gram338_run : box36653_4_gram337_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram337_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram337_left

private def box36653_4_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram337_left 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram338_left : Option (Grid 11) := box36653_4_gram338_leftRows.map Grid.ofRows
private theorem box36653_4_gram338_left_eq : splitChild? row36653Orientation.signs box36653_4_gram337_left 0 0 0 5 (170735203596235) false = box36653_4_gram338_left := by decide +kernel

private def box36653_4_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram337_left 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram338_right : Option (Grid 11) := box36653_4_gram338_rightRows.map Grid.ofRows
private theorem box36653_4_gram338_right_eq : splitChild? row36653Orientation.signs box36653_4_gram337_left 0 0 0 5 (170735203596235) true = box36653_4_gram338_right := by decide +kernel

private def box36653_4_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram338_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_4_gram339_run0 : Option (Grid 11) := box36653_4_gram339_run0Rows.map Grid.ofRows
private theorem box36653_4_gram339_run0_eq : (box36653_4_gram338_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_4_gram339_run0 := by decide +kernel

private theorem box36653_4_gram339_run : box36653_4_gram338_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_4_gram339_run0 :=
  box36653_4_gram339_run0_eq

private def box36653_4_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram339_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram339_left : Option (Grid 11) := box36653_4_gram339_leftRows.map Grid.ofRows
private theorem box36653_4_gram339_left_eq : splitChild? row36653Orientation.signs box36653_4_gram339_run0 0 0 0 8 (119471492268051) false = box36653_4_gram339_left := by decide +kernel

private def box36653_4_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram339_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram339_right : Option (Grid 11) := box36653_4_gram339_rightRows.map Grid.ofRows
private theorem box36653_4_gram339_right_eq : splitChild? row36653Orientation.signs box36653_4_gram339_run0 0 0 0 8 (119471492268051) true = box36653_4_gram339_right := by decide +kernel

private def box36653_4_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram339_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_4_gram340_run0 : Option (Grid 11) := box36653_4_gram340_run0Rows.map Grid.ofRows
private theorem box36653_4_gram340_run0_eq : (box36653_4_gram339_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_4_gram340_run0 := by decide +kernel

private theorem box36653_4_gram340_run : box36653_4_gram339_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_4_gram340_run0 :=
  box36653_4_gram340_run0_eq

private def box36653_4_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram340_run0 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram340_left : Option (Grid 11) := box36653_4_gram340_leftRows.map Grid.ofRows
private theorem box36653_4_gram340_left_eq : splitChild? row36653Orientation.signs box36653_4_gram340_run0 0 0 5 8 (-68207780939867) false = box36653_4_gram340_left := by decide +kernel

private def box36653_4_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram340_run0 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram340_right : Option (Grid 11) := box36653_4_gram340_rightRows.map Grid.ofRows
private theorem box36653_4_gram340_right_eq : splitChild? row36653Orientation.signs box36653_4_gram340_run0 0 0 5 8 (-68207780939867) true = box36653_4_gram340_right := by decide +kernel

private def box36653_4_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram340_left.bind (run row36653Orientation.signs 3 0x53a8a3844380))).map Grid.toRows)
private def box36653_4_gram341_run0 : Option (Grid 11) := box36653_4_gram341_run0Rows.map Grid.ofRows
private theorem box36653_4_gram341_run0_eq : (box36653_4_gram340_left.bind (run row36653Orientation.signs 3 0x53a8a3844380)) = box36653_4_gram341_run0 := by decide +kernel

private theorem box36653_4_gram341_run : box36653_4_gram340_left.bind (run row36653Orientation.signs 3 0x53a8a3844380) = box36653_4_gram341_run0 :=
  box36653_4_gram341_run0_eq

private def box36653_4_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram341_run0 0 0 0 5 (157919275764189) false).map Grid.toRows)
private def box36653_4_gram341_left : Option (Grid 11) := box36653_4_gram341_leftRows.map Grid.ofRows
private theorem box36653_4_gram341_left_eq : splitChild? row36653Orientation.signs box36653_4_gram341_run0 0 0 0 5 (157919275764189) false = box36653_4_gram341_left := by decide +kernel

private def box36653_4_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram341_run0 0 0 0 5 (157919275764189) true).map Grid.toRows)
private def box36653_4_gram341_right : Option (Grid 11) := box36653_4_gram341_rightRows.map Grid.ofRows
private theorem box36653_4_gram341_right_eq : splitChild? row36653Orientation.signs box36653_4_gram341_run0 0 0 0 5 (157919275764189) true = box36653_4_gram341_right := by decide +kernel

private def box36653_4_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram341_left.bind (run row36653Orientation.signs 8 0x853053a8a365a364a6856582538082505310))).map Grid.toRows)
private def box36653_4_gram342_run0 : Option (Grid 11) := box36653_4_gram342_run0Rows.map Grid.ofRows
private theorem box36653_4_gram342_run0_eq : (box36653_4_gram341_left.bind (run row36653Orientation.signs 8 0x853053a8a365a364a6856582538082505310)) = box36653_4_gram342_run0 := by decide +kernel

private def box36653_4_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram342_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_4_gram342_run8 : Option (Grid 11) := box36653_4_gram342_run8Rows.map Grid.ofRows
private theorem box36653_4_gram342_run8_eq : (box36653_4_gram342_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_4_gram342_run8 := by decide +kernel

private theorem box36653_4_gram342_run : box36653_4_gram341_left.bind (run row36653Orientation.signs 9 0x853053a8a365a364a6856582538082505310) = box36653_4_gram342_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a365a364a6856582538082505310 box36653_4_gram342_run0_eq (box36653_4_gram342_run8_eq)

def box36653_4_gram342 : Tree 11 := .close 9 0x853053a8a365a364a6856582538082505310
private theorem box36653_4_gram342_checked : box36653_4_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram341_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram342_run (by decide +kernel)

private def box36653_4_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram341_right.bind (run row36653Orientation.signs 7 0x54a153104210a185318081502150))).map Grid.toRows)
private def box36653_4_gram343_run0 : Option (Grid 11) := box36653_4_gram343_run0Rows.map Grid.ofRows
private theorem box36653_4_gram343_run0_eq : (box36653_4_gram341_right.bind (run row36653Orientation.signs 7 0x54a153104210a185318081502150)) = box36653_4_gram343_run0 := by decide +kernel

private theorem box36653_4_gram343_run : box36653_4_gram341_right.bind (run row36653Orientation.signs 7 0x54a153104210a185318081502150) = box36653_4_gram343_run0 :=
  box36653_4_gram343_run0_eq

private def box36653_4_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram343_run0 0 0 0 8 (106655564436005) false).map Grid.toRows)
private def box36653_4_gram343_left : Option (Grid 11) := box36653_4_gram343_leftRows.map Grid.ofRows
private theorem box36653_4_gram343_left_eq : splitChild? row36653Orientation.signs box36653_4_gram343_run0 0 0 0 8 (106655564436005) false = box36653_4_gram343_left := by decide +kernel

private def box36653_4_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram343_run0 0 0 0 8 (106655564436005) true).map Grid.toRows)
private def box36653_4_gram343_right : Option (Grid 11) := box36653_4_gram343_rightRows.map Grid.ofRows
private theorem box36653_4_gram343_right_eq : splitChild? row36653Orientation.signs box36653_4_gram343_run0 0 0 0 8 (106655564436005) true = box36653_4_gram343_right := by decide +kernel

private def box36653_4_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram343_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram344_run0 : Option (Grid 11) := box36653_4_gram344_run0Rows.map Grid.ofRows
private theorem box36653_4_gram344_run0_eq : (box36653_4_gram343_left.bind (run row36653Orientation.signs 8 0x4321438032403210428664536582408153804380318082508150)) = box36653_4_gram344_run0 := by decide +kernel

private def box36653_4_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram344_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286))).map Grid.toRows)
private def box36653_4_gram344_run8 : Option (Grid 11) := box36653_4_gram344_run8Rows.map Grid.ofRows
private theorem box36653_4_gram344_run8_eq : (box36653_4_gram344_run0.bind (run row36653Orientation.signs 5 0x43214380324032104286)) = box36653_4_gram344_run8 := by decide +kernel

private theorem box36653_4_gram344_run : box36653_4_gram343_left.bind (run row36653Orientation.signs 13 0x4321438032403210428664536582408153804380318082508150) = box36653_4_gram344_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321438032403210428664536582408153804380318082508150 box36653_4_gram344_run0_eq (box36653_4_gram344_run8_eq)

def box36653_4_gram344 : Tree 11 := .close 13 0x4321438032403210428664536582408153804380318082508150
private theorem box36653_4_gram344_checked : box36653_4_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram343_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram344_run (by decide +kernel)

private def box36653_4_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram343_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150))).map Grid.toRows)
private def box36653_4_gram345_run0 : Option (Grid 11) := box36653_4_gram345_run0Rows.map Grid.ofRows
private theorem box36653_4_gram345_run0_eq : (box36653_4_gram343_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150)) = box36653_4_gram345_run0 := by decide +kernel

private theorem box36653_4_gram345_run : box36653_4_gram343_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150) = box36653_4_gram345_run0 :=
  box36653_4_gram345_run0_eq

def box36653_4_gram345 : Tree 11 := .close 8 0x853053a8a35454315380438031808150
private theorem box36653_4_gram345_checked : box36653_4_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram343_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram345_run (by decide +kernel)

def box36653_4_gram343 : Tree 11 := .split 7 0x54a153104210a185318081502150 0 8 (106655564436005) box36653_4_gram344 box36653_4_gram345
private theorem box36653_4_gram343_checked : box36653_4_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram341_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram343_run box36653_4_gram343_left_eq box36653_4_gram343_right_eq box36653_4_gram344_checked box36653_4_gram345_checked

def box36653_4_gram341 : Tree 11 := .split 3 0x53a8a3844380 0 5 (157919275764189) box36653_4_gram342 box36653_4_gram343
private theorem box36653_4_gram341_checked : box36653_4_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram340_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram341_run box36653_4_gram341_left_eq box36653_4_gram341_right_eq box36653_4_gram342_checked box36653_4_gram343_checked

private def box36653_4_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram340_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040818150))).map Grid.toRows)
private def box36653_4_gram346_run0 : Option (Grid 11) := box36653_4_gram346_run0Rows.map Grid.ofRows
private theorem box36653_4_gram346_run0_eq : (box36653_4_gram340_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040818150)) = box36653_4_gram346_run0 := by decide +kernel

private theorem box36653_4_gram346_run : box36653_4_gram340_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040818150) = box36653_4_gram346_run0 :=
  box36653_4_gram346_run0_eq

private def box36653_4_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram346_run0 0 0 0 5 (157919275764189) false).map Grid.toRows)
private def box36653_4_gram346_left : Option (Grid 11) := box36653_4_gram346_leftRows.map Grid.ofRows
private theorem box36653_4_gram346_left_eq : splitChild? row36653Orientation.signs box36653_4_gram346_run0 0 0 0 5 (157919275764189) false = box36653_4_gram346_left := by decide +kernel

private def box36653_4_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram346_run0 0 0 0 5 (157919275764189) true).map Grid.toRows)
private def box36653_4_gram346_right : Option (Grid 11) := box36653_4_gram346_rightRows.map Grid.ofRows
private theorem box36653_4_gram346_right_eq : splitChild? row36653Orientation.signs box36653_4_gram346_run0 0 0 0 5 (157919275764189) true = box36653_4_gram346_right := by decide +kernel

private def box36653_4_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram346_left.bind (run row36653Orientation.signs 8 0x40324051324142314380324054203210428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_4_gram347_run0 : Option (Grid 11) := box36653_4_gram347_run0Rows.map Grid.ofRows
private theorem box36653_4_gram347_run0_eq : (box36653_4_gram346_left.bind (run row36653Orientation.signs 8 0x40324051324142314380324054203210428664536582408153803180825081502150)) = box36653_4_gram347_run0 := by decide +kernel

private def box36653_4_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram347_run0.bind (run row36653Orientation.signs 8 0x403240513241423143803240542032104286))).map Grid.toRows)
private def box36653_4_gram347_run8 : Option (Grid 11) := box36653_4_gram347_run8Rows.map Grid.ofRows
private theorem box36653_4_gram347_run8_eq : (box36653_4_gram347_run0.bind (run row36653Orientation.signs 8 0x403240513241423143803240542032104286)) = box36653_4_gram347_run8 := by decide +kernel

private def box36653_4_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram347_run8.bind (run row36653Orientation.signs 1 0x4032))).map Grid.toRows)
private def box36653_4_gram347_run16 : Option (Grid 11) := box36653_4_gram347_run16Rows.map Grid.ofRows
private theorem box36653_4_gram347_run16_eq : (box36653_4_gram347_run8.bind (run row36653Orientation.signs 1 0x4032)) = box36653_4_gram347_run16 := by decide +kernel

private theorem box36653_4_gram347_run : box36653_4_gram346_left.bind (run row36653Orientation.signs 17 0x40324051324142314380324054203210428664536582408153803180825081502150) = box36653_4_gram347_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40324051324142314380324054203210428664536582408153803180825081502150 box36653_4_gram347_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x403240513241423143803240542032104286 box36653_4_gram347_run8_eq (box36653_4_gram347_run16_eq))

def box36653_4_gram347 : Tree 11 := .close 17 0x40324051324142314380324054203210428664536582408153803180825081502150
private theorem box36653_4_gram347_checked : box36653_4_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram346_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram347_run (by decide +kernel)

private def box36653_4_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram346_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a18564536582408153803180825081502150))).map Grid.toRows)
private def box36653_4_gram348_run0 : Option (Grid 11) := box36653_4_gram348_run0Rows.map Grid.ofRows
private theorem box36653_4_gram348_run0_eq : (box36653_4_gram346_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a18564536582408153803180825081502150)) = box36653_4_gram348_run0 := by decide +kernel

private def box36653_4_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram348_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a185))).map Grid.toRows)
private def box36653_4_gram348_run8 : Option (Grid 11) := box36653_4_gram348_run8Rows.map Grid.ofRows
private theorem box36653_4_gram348_run8_eq : (box36653_4_gram348_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a185)) = box36653_4_gram348_run8 := by decide +kernel

private def box36653_4_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram348_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1))).map Grid.toRows)
private def box36653_4_gram348_run16 : Option (Grid 11) := box36653_4_gram348_run16Rows.map Grid.ofRows
private theorem box36653_4_gram348_run16_eq : (box36653_4_gram348_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1)) = box36653_4_gram348_run16 := by decide +kernel

private def box36653_4_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram348_run16.bind (run row36653Orientation.signs 6 0x218681a561a521a5a685a285))).map Grid.toRows)
private def box36653_4_gram348_run24 : Option (Grid 11) := box36653_4_gram348_run24Rows.map Grid.ofRows
private theorem box36653_4_gram348_run24_eq : (box36653_4_gram348_run16.bind (run row36653Orientation.signs 6 0x218681a561a521a5a685a285)) = box36653_4_gram348_run24 := by decide +kernel

private theorem box36653_4_gram348_run : box36653_4_gram346_right.bind (run row36653Orientation.signs 30 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a18564536582408153803180825081502150) = box36653_4_gram348_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a18564536582408153803180825081502150 box36653_4_gram348_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a185 box36653_4_gram348_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1 box36653_4_gram348_run16_eq (box36653_4_gram348_run24_eq)))

def box36653_4_gram348 : Tree 11 := .close 30 0x218681a561a521a5a685a285618464538253a6436582a14254a142a1824132414231438032104286a285a18564536582408153803180825081502150
private theorem box36653_4_gram348_checked : box36653_4_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram346_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram348_run (by decide +kernel)

def box36653_4_gram346 : Tree 11 := .split 6 0x53a8a3844380421040818150 0 5 (157919275764189) box36653_4_gram347 box36653_4_gram348
private theorem box36653_4_gram346_checked : box36653_4_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram340_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram346_run box36653_4_gram346_left_eq box36653_4_gram346_right_eq box36653_4_gram347_checked box36653_4_gram348_checked

def box36653_4_gram340 : Tree 11 := .split 3 0x531031808150 5 8 (-68207780939867) box36653_4_gram341 box36653_4_gram346
private theorem box36653_4_gram340_checked : box36653_4_gram340.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram339_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram340_run box36653_4_gram340_left_eq box36653_4_gram340_right_eq box36653_4_gram341_checked box36653_4_gram346_checked

private def box36653_4_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram339_right.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a384405143805320541040515410321040833180))).map Grid.toRows)
private def box36653_4_gram349_run0 : Option (Grid 11) := box36653_4_gram349_run0Rows.map Grid.ofRows
private theorem box36653_4_gram349_run0_eq : (box36653_4_gram339_right.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a384405143805320541040515410321040833180)) = box36653_4_gram349_run0 := by decide +kernel

private def box36653_4_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run0.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a3844051))).map Grid.toRows)
private def box36653_4_gram349_run8 : Option (Grid 11) := box36653_4_gram349_run8Rows.map Grid.ofRows
private theorem box36653_4_gram349_run8_eq : (box36653_4_gram349_run0.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a3844051)) = box36653_4_gram349_run8 := by decide +kernel

private def box36653_4_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run8.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8))).map Grid.toRows)
private def box36653_4_gram349_run16 : Option (Grid 11) := box36653_4_gram349_run16Rows.map Grid.ofRows
private theorem box36653_4_gram349_run16_eq : (box36653_4_gram349_run8.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8)) = box36653_4_gram349_run16 := by decide +kernel

private def box36653_4_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run16.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a35440636543605254316520))).map Grid.toRows)
private def box36653_4_gram349_run24 : Option (Grid 11) := box36653_4_gram349_run24Rows.map Grid.ofRows
private theorem box36653_4_gram349_run24_eq : (box36653_4_gram349_run16.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a35440636543605254316520)) = box36653_4_gram349_run24 := by decide +kernel

private def box36653_4_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run24.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360))).map Grid.toRows)
private def box36653_4_gram349_run32 : Option (Grid 11) := box36653_4_gram349_run32Rows.map Grid.ofRows
private theorem box36653_4_gram349_run32_eq : (box36653_4_gram349_run24.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360)) = box36653_4_gram349_run32 := by decide +kernel

private def box36653_4_gram349_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run32.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8))).map Grid.toRows)
private def box36653_4_gram349_run40 : Option (Grid 11) := box36653_4_gram349_run40Rows.map Grid.ofRows
private theorem box36653_4_gram349_run40_eq : (box36653_4_gram349_run32.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8)) = box36653_4_gram349_run40 := by decide +kernel

private def box36653_4_gram349_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run40.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410))).map Grid.toRows)
private def box36653_4_gram349_run48 : Option (Grid 11) := box36653_4_gram349_run48Rows.map Grid.ofRows
private theorem box36653_4_gram349_run48_eq : (box36653_4_gram349_run40.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410)) = box36653_4_gram349_run48 := by decide +kernel

private def box36653_4_gram349_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run48.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086))).map Grid.toRows)
private def box36653_4_gram349_run56 : Option (Grid 11) := box36653_4_gram349_run56Rows.map Grid.ofRows
private theorem box36653_4_gram349_run56_eq : (box36653_4_gram349_run48.bind (run row36653Orientation.signs 8 0x6153614364803180536043608140652053a84086)) = box36653_4_gram349_run56 := by decide +kernel

private def box36653_4_gram349_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram349_run56.bind (run row36653Orientation.signs 2 0x61536143))).map Grid.toRows)
private def box36653_4_gram349_run64 : Option (Grid 11) := box36653_4_gram349_run64Rows.map Grid.ofRows
private theorem box36653_4_gram349_run64_eq : (box36653_4_gram349_run56.bind (run row36653Orientation.signs 2 0x61536143)) = box36653_4_gram349_run64 := by decide +kernel

private theorem box36653_4_gram349_run : box36653_4_gram339_right.bind (run row36653Orientation.signs 66 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a384405143805320541040515410321040833180) = box36653_4_gram349_run64 :=
  run_from_eq row36653Orientation.signs 8 58 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a384405143805320541040515410321040833180 box36653_4_gram349_run0_eq (run_from_eq row36653Orientation.signs 8 50 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a3844051 box36653_4_gram349_run8_eq (run_from_eq row36653Orientation.signs 8 42 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8 box36653_4_gram349_run16_eq (run_from_eq row36653Orientation.signs 8 34 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a35440636543605254316520 box36653_4_gram349_run24_eq (run_from_eq row36653Orientation.signs 8 26 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360 box36653_4_gram349_run32_eq (run_from_eq row36653Orientation.signs 8 18 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8 box36653_4_gram349_run40_eq (run_from_eq row36653Orientation.signs 8 10 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410 box36653_4_gram349_run48_eq (run_from_eq row36653Orientation.signs 8 2 0x6153614364803180536043608140652053a84086 box36653_4_gram349_run56_eq (box36653_4_gram349_run64_eq))))))))

def box36653_4_gram349 : Tree 11 := .close 66 0x6153614364803180536043608140652053a84086a3544063645360524051438065205410406365436052438053606520541053a8a3544063654360524051543143805360652053a8a3544063654360525431652053a8a3546543605254314380534053a8a384654340515431438053a8a384405143805320541040515410321040833180
private theorem box36653_4_gram349_checked : box36653_4_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram339_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram349_run (by decide +kernel)

def box36653_4_gram339 : Tree 11 := .split 2 0x40512150 0 8 (119471492268051) box36653_4_gram340 box36653_4_gram349
private theorem box36653_4_gram339_checked : box36653_4_gram339.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram338_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram339_run box36653_4_gram339_left_eq box36653_4_gram339_right_eq box36653_4_gram340_checked box36653_4_gram349_checked

private def box36653_4_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram338_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram350_run0 : Option (Grid 11) := box36653_4_gram350_run0Rows.map Grid.ofRows
private theorem box36653_4_gram350_run0_eq : (box36653_4_gram338_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram350_run0 := by decide +kernel

private theorem box36653_4_gram350_run : box36653_4_gram338_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram350_run0 :=
  box36653_4_gram350_run0_eq

private def box36653_4_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram350_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram350_left : Option (Grid 11) := box36653_4_gram350_leftRows.map Grid.ofRows
private theorem box36653_4_gram350_left_eq : splitChild? row36653Orientation.signs box36653_4_gram350_run0 0 0 0 8 (119471492268051) false = box36653_4_gram350_left := by decide +kernel

private def box36653_4_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram350_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram350_right : Option (Grid 11) := box36653_4_gram350_rightRows.map Grid.ofRows
private theorem box36653_4_gram350_right_eq : splitChild? row36653Orientation.signs box36653_4_gram350_run0 0 0 0 8 (119471492268051) true = box36653_4_gram350_right := by decide +kernel

private theorem box36653_4_gram351_run : box36653_4_gram350_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram350_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram350_left

private def box36653_4_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram350_left 0 0 5 8 (-68207780939867) false).map Grid.toRows)
private def box36653_4_gram351_left : Option (Grid 11) := box36653_4_gram351_leftRows.map Grid.ofRows
private theorem box36653_4_gram351_left_eq : splitChild? row36653Orientation.signs box36653_4_gram350_left 0 0 5 8 (-68207780939867) false = box36653_4_gram351_left := by decide +kernel

private def box36653_4_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram350_left 0 0 5 8 (-68207780939867) true).map Grid.toRows)
private def box36653_4_gram351_right : Option (Grid 11) := box36653_4_gram351_rightRows.map Grid.ofRows
private theorem box36653_4_gram351_right_eq : splitChild? row36653Orientation.signs box36653_4_gram350_left 0 0 5 8 (-68207780939867) true = box36653_4_gram351_right := by decide +kernel

private theorem box36653_4_gram352_run : box36653_4_gram351_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram351_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram351_left

private def box36653_4_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram351_left 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram352_left : Option (Grid 11) := box36653_4_gram352_leftRows.map Grid.ofRows
private theorem box36653_4_gram352_left_eq : splitChild? row36653Orientation.signs box36653_4_gram351_left 0 0 0 5 (183551131428281) false = box36653_4_gram352_left := by decide +kernel

private def box36653_4_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram351_left 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram352_right : Option (Grid 11) := box36653_4_gram352_rightRows.map Grid.ofRows
private theorem box36653_4_gram352_right_eq : splitChild? row36653Orientation.signs box36653_4_gram351_left 0 0 0 5 (183551131428281) true = box36653_4_gram352_right := by decide +kernel

private def box36653_4_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram352_left.bind (run row36653Orientation.signs 8 0x532061206184648360324380421032104051318081502150))).map Grid.toRows)
private def box36653_4_gram353_run0 : Option (Grid 11) := box36653_4_gram353_run0Rows.map Grid.ofRows
private theorem box36653_4_gram353_run0_eq : (box36653_4_gram352_left.bind (run row36653Orientation.signs 8 0x532061206184648360324380421032104051318081502150)) = box36653_4_gram353_run0 := by decide +kernel

private def box36653_4_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram353_run0.bind (run row36653Orientation.signs 4 0x5320612061846483))).map Grid.toRows)
private def box36653_4_gram353_run8 : Option (Grid 11) := box36653_4_gram353_run8Rows.map Grid.ofRows
private theorem box36653_4_gram353_run8_eq : (box36653_4_gram353_run0.bind (run row36653Orientation.signs 4 0x5320612061846483)) = box36653_4_gram353_run8 := by decide +kernel

private theorem box36653_4_gram353_run : box36653_4_gram352_left.bind (run row36653Orientation.signs 12 0x532061206184648360324380421032104051318081502150) = box36653_4_gram353_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x532061206184648360324380421032104051318081502150 box36653_4_gram353_run0_eq (box36653_4_gram353_run8_eq)

private def box36653_4_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram353_run8 0 0 0 8 (106655564436005) false).map Grid.toRows)
private def box36653_4_gram353_left : Option (Grid 11) := box36653_4_gram353_leftRows.map Grid.ofRows
private theorem box36653_4_gram353_left_eq : splitChild? row36653Orientation.signs box36653_4_gram353_run8 0 0 0 8 (106655564436005) false = box36653_4_gram353_left := by decide +kernel

private def box36653_4_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram353_run8 0 0 0 8 (106655564436005) true).map Grid.toRows)
private def box36653_4_gram353_right : Option (Grid 11) := box36653_4_gram353_rightRows.map Grid.ofRows
private theorem box36653_4_gram353_right_eq : splitChild? row36653Orientation.signs box36653_4_gram353_run8 0 0 0 8 (106655564436005) true = box36653_4_gram353_right := by decide +kernel

private def box36653_4_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram353_left.bind (run row36653Orientation.signs 8 0x85328241324142314321438042864081643153804380318082508150))).map Grid.toRows)
private def box36653_4_gram354_run0 : Option (Grid 11) := box36653_4_gram354_run0Rows.map Grid.ofRows
private theorem box36653_4_gram354_run0_eq : (box36653_4_gram353_left.bind (run row36653Orientation.signs 8 0x85328241324142314321438042864081643153804380318082508150)) = box36653_4_gram354_run0 := by decide +kernel

private def box36653_4_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram354_run0.bind (run row36653Orientation.signs 6 0x853282413241423143214380))).map Grid.toRows)
private def box36653_4_gram354_run8 : Option (Grid 11) := box36653_4_gram354_run8Rows.map Grid.ofRows
private theorem box36653_4_gram354_run8_eq : (box36653_4_gram354_run0.bind (run row36653Orientation.signs 6 0x853282413241423143214380)) = box36653_4_gram354_run8 := by decide +kernel

private theorem box36653_4_gram354_run : box36653_4_gram353_left.bind (run row36653Orientation.signs 14 0x85328241324142314321438042864081643153804380318082508150) = box36653_4_gram354_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x85328241324142314321438042864081643153804380318082508150 box36653_4_gram354_run0_eq (box36653_4_gram354_run8_eq)

def box36653_4_gram354 : Tree 11 := .close 14 0x85328241324142314321438042864081643153804380318082508150
private theorem box36653_4_gram354_checked : box36653_4_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram353_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram354_run (by decide +kernel)

private def box36653_4_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram353_right.bind (run row36653Orientation.signs 8 0x80328241324142314380315053a84286a354405164315431548053804380318082508150))).map Grid.toRows)
private def box36653_4_gram355_run0 : Option (Grid 11) := box36653_4_gram355_run0Rows.map Grid.ofRows
private theorem box36653_4_gram355_run0_eq : (box36653_4_gram353_right.bind (run row36653Orientation.signs 8 0x80328241324142314380315053a84286a354405164315431548053804380318082508150)) = box36653_4_gram355_run0 := by decide +kernel

private def box36653_4_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram355_run0.bind (run row36653Orientation.signs 8 0x80328241324142314380315053a84286a3544051))).map Grid.toRows)
private def box36653_4_gram355_run8 : Option (Grid 11) := box36653_4_gram355_run8Rows.map Grid.ofRows
private theorem box36653_4_gram355_run8_eq : (box36653_4_gram355_run0.bind (run row36653Orientation.signs 8 0x80328241324142314380315053a84286a3544051)) = box36653_4_gram355_run8 := by decide +kernel

private def box36653_4_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram355_run8.bind (run row36653Orientation.signs 2 0x80328241))).map Grid.toRows)
private def box36653_4_gram355_run16 : Option (Grid 11) := box36653_4_gram355_run16Rows.map Grid.ofRows
private theorem box36653_4_gram355_run16_eq : (box36653_4_gram355_run8.bind (run row36653Orientation.signs 2 0x80328241)) = box36653_4_gram355_run16 := by decide +kernel

private theorem box36653_4_gram355_run : box36653_4_gram353_right.bind (run row36653Orientation.signs 18 0x80328241324142314380315053a84286a354405164315431548053804380318082508150) = box36653_4_gram355_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x80328241324142314380315053a84286a354405164315431548053804380318082508150 box36653_4_gram355_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x80328241324142314380315053a84286a3544051 box36653_4_gram355_run8_eq (box36653_4_gram355_run16_eq))

def box36653_4_gram355 : Tree 11 := .close 18 0x80328241324142314380315053a84286a354405164315431548053804380318082508150
private theorem box36653_4_gram355_checked : box36653_4_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram353_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram355_run (by decide +kernel)

def box36653_4_gram353 : Tree 11 := .split 12 0x532061206184648360324380421032104051318081502150 0 8 (106655564436005) box36653_4_gram354 box36653_4_gram355
private theorem box36653_4_gram353_checked : box36653_4_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram352_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram353_run box36653_4_gram353_left_eq box36653_4_gram353_right_eq box36653_4_gram354_checked box36653_4_gram355_checked

private def box36653_4_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram352_right.bind (run row36653Orientation.signs 8 0x652061206032405153203120421032105480318081502150))).map Grid.toRows)
private def box36653_4_gram356_run0 : Option (Grid 11) := box36653_4_gram356_run0Rows.map Grid.ofRows
private theorem box36653_4_gram356_run0_eq : (box36653_4_gram352_right.bind (run row36653Orientation.signs 8 0x652061206032405153203120421032105480318081502150)) = box36653_4_gram356_run0 := by decide +kernel

private def box36653_4_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram356_run0.bind (run row36653Orientation.signs 4 0x6520612060324051))).map Grid.toRows)
private def box36653_4_gram356_run8 : Option (Grid 11) := box36653_4_gram356_run8Rows.map Grid.ofRows
private theorem box36653_4_gram356_run8_eq : (box36653_4_gram356_run0.bind (run row36653Orientation.signs 4 0x6520612060324051)) = box36653_4_gram356_run8 := by decide +kernel

private theorem box36653_4_gram356_run : box36653_4_gram352_right.bind (run row36653Orientation.signs 12 0x652061206032405153203120421032105480318081502150) = box36653_4_gram356_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x652061206032405153203120421032105480318081502150 box36653_4_gram356_run0_eq (box36653_4_gram356_run8_eq)

private def box36653_4_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram356_run8 0 0 0 8 (106655564436005) false).map Grid.toRows)
private def box36653_4_gram356_left : Option (Grid 11) := box36653_4_gram356_leftRows.map Grid.ofRows
private theorem box36653_4_gram356_left_eq : splitChild? row36653Orientation.signs box36653_4_gram356_run8 0 0 0 8 (106655564436005) false = box36653_4_gram356_left := by decide +kernel

private def box36653_4_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram356_run8 0 0 0 8 (106655564436005) true).map Grid.toRows)
private def box36653_4_gram356_right : Option (Grid 11) := box36653_4_gram356_rightRows.map Grid.ofRows
private theorem box36653_4_gram356_right_eq : splitChild? row36653Orientation.signs box36653_4_gram356_run8 0 0 0 8 (106655564436005) true = box36653_4_gram356_right := by decide +kernel

private def box36653_4_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram356_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a35464535431548053804380318082508150))).map Grid.toRows)
private def box36653_4_gram357_run0 : Option (Grid 11) := box36653_4_gram357_run0Rows.map Grid.ofRows
private theorem box36653_4_gram357_run0_eq : (box36653_4_gram356_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a35464535431548053804380318082508150)) = box36653_4_gram357_run0 := by decide +kernel

private def box36653_4_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram357_run0.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a354))).map Grid.toRows)
private def box36653_4_gram357_run8 : Option (Grid 11) := box36653_4_gram357_run8Rows.map Grid.ofRows
private theorem box36653_4_gram357_run8_eq : (box36653_4_gram357_run0.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a354)) = box36653_4_gram357_run8 := by decide +kernel

private theorem box36653_4_gram357_run : box36653_4_gram356_left.bind (run row36653Orientation.signs 16 0x856282416531423153a842866184a35464535431548053804380318082508150) = box36653_4_gram357_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x856282416531423153a842866184a35464535431548053804380318082508150 box36653_4_gram357_run0_eq (box36653_4_gram357_run8_eq)

def box36653_4_gram357 : Tree 11 := .close 16 0x856282416531423153a842866184a35464535431548053804380318082508150
private theorem box36653_4_gram357_checked : box36653_4_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram356_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram357_run (by decide +kernel)

private def box36653_4_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram356_right.bind (run row36653Orientation.signs 8 0x408660844063645360524051543143214380326065205320321053a842864085a35464536543605240515431658053804380318082508150))).map Grid.toRows)
private def box36653_4_gram358_run0 : Option (Grid 11) := box36653_4_gram358_run0Rows.map Grid.ofRows
private theorem box36653_4_gram358_run0_eq : (box36653_4_gram356_right.bind (run row36653Orientation.signs 8 0x408660844063645360524051543143214380326065205320321053a842864085a35464536543605240515431658053804380318082508150)) = box36653_4_gram358_run0 := by decide +kernel

private def box36653_4_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram358_run0.bind (run row36653Orientation.signs 8 0x408660844063645360524051543143214380326065205320321053a842864085a354645365436052))).map Grid.toRows)
private def box36653_4_gram358_run8 : Option (Grid 11) := box36653_4_gram358_run8Rows.map Grid.ofRows
private theorem box36653_4_gram358_run8_eq : (box36653_4_gram358_run0.bind (run row36653Orientation.signs 8 0x408660844063645360524051543143214380326065205320321053a842864085a354645365436052)) = box36653_4_gram358_run8 := by decide +kernel

private def box36653_4_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram358_run8.bind (run row36653Orientation.signs 8 0x408660844063645360524051543143214380326065205320))).map Grid.toRows)
private def box36653_4_gram358_run16 : Option (Grid 11) := box36653_4_gram358_run16Rows.map Grid.ofRows
private theorem box36653_4_gram358_run16_eq : (box36653_4_gram358_run8.bind (run row36653Orientation.signs 8 0x408660844063645360524051543143214380326065205320)) = box36653_4_gram358_run16 := by decide +kernel

private def box36653_4_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram358_run16.bind (run row36653Orientation.signs 4 0x4086608440636453))).map Grid.toRows)
private def box36653_4_gram358_run24 : Option (Grid 11) := box36653_4_gram358_run24Rows.map Grid.ofRows
private theorem box36653_4_gram358_run24_eq : (box36653_4_gram358_run16.bind (run row36653Orientation.signs 4 0x4086608440636453)) = box36653_4_gram358_run24 := by decide +kernel

private theorem box36653_4_gram358_run : box36653_4_gram356_right.bind (run row36653Orientation.signs 28 0x408660844063645360524051543143214380326065205320321053a842864085a35464536543605240515431658053804380318082508150) = box36653_4_gram358_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x408660844063645360524051543143214380326065205320321053a842864085a35464536543605240515431658053804380318082508150 box36653_4_gram358_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x408660844063645360524051543143214380326065205320321053a842864085a354645365436052 box36653_4_gram358_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408660844063645360524051543143214380326065205320 box36653_4_gram358_run16_eq (box36653_4_gram358_run24_eq)))

def box36653_4_gram358 : Tree 11 := .close 28 0x408660844063645360524051543143214380326065205320321053a842864085a35464536543605240515431658053804380318082508150
private theorem box36653_4_gram358_checked : box36653_4_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram356_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram358_run (by decide +kernel)

def box36653_4_gram356 : Tree 11 := .split 12 0x652061206032405153203120421032105480318081502150 0 8 (106655564436005) box36653_4_gram357 box36653_4_gram358
private theorem box36653_4_gram356_checked : box36653_4_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram352_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram356_run box36653_4_gram356_left_eq box36653_4_gram356_right_eq box36653_4_gram357_checked box36653_4_gram358_checked

def box36653_4_gram352 : Tree 11 := .split 0 0x0 0 5 (183551131428281) box36653_4_gram353 box36653_4_gram356
private theorem box36653_4_gram352_checked : box36653_4_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram351_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram352_run box36653_4_gram352_left_eq box36653_4_gram352_right_eq box36653_4_gram353_checked box36653_4_gram356_checked

private def box36653_4_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram351_right.bind (run row36653Orientation.signs 3 0xa08331808150))).map Grid.toRows)
private def box36653_4_gram359_run0 : Option (Grid 11) := box36653_4_gram359_run0Rows.map Grid.ofRows
private theorem box36653_4_gram359_run0_eq : (box36653_4_gram351_right.bind (run row36653Orientation.signs 3 0xa08331808150)) = box36653_4_gram359_run0 := by decide +kernel

private theorem box36653_4_gram359_run : box36653_4_gram351_right.bind (run row36653Orientation.signs 3 0xa08331808150) = box36653_4_gram359_run0 :=
  box36653_4_gram359_run0_eq

private def box36653_4_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram359_run0 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram359_left : Option (Grid 11) := box36653_4_gram359_leftRows.map Grid.ofRows
private theorem box36653_4_gram359_left_eq : splitChild? row36653Orientation.signs box36653_4_gram359_run0 0 0 0 5 (183551131428281) false = box36653_4_gram359_left := by decide +kernel

private def box36653_4_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram359_run0 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram359_right : Option (Grid 11) := box36653_4_gram359_rightRows.map Grid.ofRows
private theorem box36653_4_gram359_right_eq : splitChild? row36653Orientation.signs box36653_4_gram359_run0 0 0 0 5 (183551131428281) true = box36653_4_gram359_right := by decide +kernel

private def box36653_4_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram359_left.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a18565824081538031808250815021505310))).map Grid.toRows)
private def box36653_4_gram360_run0 : Option (Grid 11) := box36653_4_gram360_run0Rows.map Grid.ofRows
private theorem box36653_4_gram360_run0_eq : (box36653_4_gram359_left.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a18565824081538031808250815021505310)) = box36653_4_gram360_run0 := by decide +kernel

private def box36653_4_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram360_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a185))).map Grid.toRows)
private def box36653_4_gram360_run8 : Option (Grid 11) := box36653_4_gram360_run8Rows.map Grid.ofRows
private theorem box36653_4_gram360_run8_eq : (box36653_4_gram360_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a185)) = box36653_4_gram360_run8 := by decide +kernel

private def box36653_4_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram360_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384))).map Grid.toRows)
private def box36653_4_gram360_run16 : Option (Grid 11) := box36653_4_gram360_run16Rows.map Grid.ofRows
private theorem box36653_4_gram360_run16_eq : (box36653_4_gram360_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384)) = box36653_4_gram360_run16 := by decide +kernel

private def box36653_4_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram360_run16.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231))).map Grid.toRows)
private def box36653_4_gram360_run24 : Option (Grid 11) := box36653_4_gram360_run24Rows.map Grid.ofRows
private theorem box36653_4_gram360_run24_eq : (box36653_4_gram360_run16.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231)) = box36653_4_gram360_run24 := by decide +kernel

private def box36653_4_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram360_run24.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a28561846453))).map Grid.toRows)
private def box36653_4_gram360_run32 : Option (Grid 11) := box36653_4_gram360_run32Rows.map Grid.ofRows
private theorem box36653_4_gram360_run32_eq : (box36653_4_gram360_run24.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a28561846453)) = box36653_4_gram360_run32 := by decide +kernel

private theorem box36653_4_gram360_run : box36653_4_gram359_left.bind (run row36653Orientation.signs 40 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a18565824081538031808250815021505310) = box36653_4_gram360_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a18565824081538031808250815021505310 box36653_4_gram360_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a185 box36653_4_gram360_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384 box36653_4_gram360_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x218681a561a521a5a685a285618464536582a142824142866453658282414231 box36653_4_gram360_run24_eq (box36653_4_gram360_run32_eq))))

def box36653_4_gram360 : Tree 11 := .close 40 0x218681a561a521a5a685a285618464536582a142824142866453658282414231326053a8428664536032a34053a8a384a643a05254a1438042103210a285a18565824081538031808250815021505310
private theorem box36653_4_gram360_checked : box36653_4_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram359_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram360_run (by decide +kernel)

private def box36653_4_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram359_right.bind (run row36653Orientation.signs 7 0x4210405154a1a185815021505310))).map Grid.toRows)
private def box36653_4_gram361_run0 : Option (Grid 11) := box36653_4_gram361_run0Rows.map Grid.ofRows
private theorem box36653_4_gram361_run0_eq : (box36653_4_gram359_right.bind (run row36653Orientation.signs 7 0x4210405154a1a185815021505310)) = box36653_4_gram361_run0 := by decide +kernel

private theorem box36653_4_gram361_run : box36653_4_gram359_right.bind (run row36653Orientation.signs 7 0x4210405154a1a185815021505310) = box36653_4_gram361_run0 :=
  box36653_4_gram361_run0_eq

private def box36653_4_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram361_run0 0 0 0 8 (106655564436005) false).map Grid.toRows)
private def box36653_4_gram361_left : Option (Grid 11) := box36653_4_gram361_leftRows.map Grid.ofRows
private theorem box36653_4_gram361_left_eq : splitChild? row36653Orientation.signs box36653_4_gram361_run0 0 0 0 8 (106655564436005) false = box36653_4_gram361_left := by decide +kernel

private def box36653_4_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram361_run0 0 0 0 8 (106655564436005) true).map Grid.toRows)
private def box36653_4_gram361_right : Option (Grid 11) := box36653_4_gram361_rightRows.map Grid.ofRows
private theorem box36653_4_gram361_right_eq : splitChild? row36653Orientation.signs box36653_4_gram361_run0 0 0 0 8 (106655564436005) true = box36653_4_gram361_right := by decide +kernel

private def box36653_4_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram361_left.bind (run row36653Orientation.signs 8 0x40324051324143214380542032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_4_gram362_run0 : Option (Grid 11) := box36653_4_gram362_run0Rows.map Grid.ofRows
private theorem box36653_4_gram362_run0_eq : (box36653_4_gram361_left.bind (run row36653Orientation.signs 8 0x40324051324143214380542032104286645365824081423153804380318082508150)) = box36653_4_gram362_run0 := by decide +kernel

private def box36653_4_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram362_run0.bind (run row36653Orientation.signs 8 0x403240513241432143805420321042866453))).map Grid.toRows)
private def box36653_4_gram362_run8 : Option (Grid 11) := box36653_4_gram362_run8Rows.map Grid.ofRows
private theorem box36653_4_gram362_run8_eq : (box36653_4_gram362_run0.bind (run row36653Orientation.signs 8 0x403240513241432143805420321042866453)) = box36653_4_gram362_run8 := by decide +kernel

private def box36653_4_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram362_run8.bind (run row36653Orientation.signs 1 0x4032))).map Grid.toRows)
private def box36653_4_gram362_run16 : Option (Grid 11) := box36653_4_gram362_run16Rows.map Grid.ofRows
private theorem box36653_4_gram362_run16_eq : (box36653_4_gram362_run8.bind (run row36653Orientation.signs 1 0x4032)) = box36653_4_gram362_run16 := by decide +kernel

private theorem box36653_4_gram362_run : box36653_4_gram361_left.bind (run row36653Orientation.signs 17 0x40324051324143214380542032104286645365824081423153804380318082508150) = box36653_4_gram362_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40324051324143214380542032104286645365824081423153804380318082508150 box36653_4_gram362_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x403240513241432143805420321042866453 box36653_4_gram362_run8_eq (box36653_4_gram362_run16_eq))

def box36653_4_gram362 : Tree 11 := .close 17 0x40324051324143214380542032104286645365824081423153804380318082508150
private theorem box36653_4_gram362_checked : box36653_4_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram361_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram362_run (by decide +kernel)

private def box36653_4_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram361_right.bind (run row36653Orientation.signs 8 0x10656584618454636453658260328241324154314231438053a84286a3846483408153804380318082508150))).map Grid.toRows)
private def box36653_4_gram363_run0 : Option (Grid 11) := box36653_4_gram363_run0Rows.map Grid.ofRows
private theorem box36653_4_gram363_run0_eq : (box36653_4_gram361_right.bind (run row36653Orientation.signs 8 0x10656584618454636453658260328241324154314231438053a84286a3846483408153804380318082508150)) = box36653_4_gram363_run0 := by decide +kernel

private def box36653_4_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram363_run0.bind (run row36653Orientation.signs 8 0x10656584618454636453658260328241324154314231438053a84286))).map Grid.toRows)
private def box36653_4_gram363_run8 : Option (Grid 11) := box36653_4_gram363_run8Rows.map Grid.ofRows
private theorem box36653_4_gram363_run8_eq : (box36653_4_gram363_run0.bind (run row36653Orientation.signs 8 0x10656584618454636453658260328241324154314231438053a84286)) = box36653_4_gram363_run8 := by decide +kernel

private def box36653_4_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram363_run8.bind (run row36653Orientation.signs 6 0x106565846184546364536582))).map Grid.toRows)
private def box36653_4_gram363_run16 : Option (Grid 11) := box36653_4_gram363_run16Rows.map Grid.ofRows
private theorem box36653_4_gram363_run16_eq : (box36653_4_gram363_run8.bind (run row36653Orientation.signs 6 0x106565846184546364536582)) = box36653_4_gram363_run16 := by decide +kernel

private theorem box36653_4_gram363_run : box36653_4_gram361_right.bind (run row36653Orientation.signs 22 0x10656584618454636453658260328241324154314231438053a84286a3846483408153804380318082508150) = box36653_4_gram363_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x10656584618454636453658260328241324154314231438053a84286a3846483408153804380318082508150 box36653_4_gram363_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x10656584618454636453658260328241324154314231438053a84286 box36653_4_gram363_run8_eq (box36653_4_gram363_run16_eq))

def box36653_4_gram363 : Tree 11 := .close 22 0x10656584618454636453658260328241324154314231438053a84286a3846483408153804380318082508150
private theorem box36653_4_gram363_checked : box36653_4_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram361_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram363_run (by decide +kernel)

def box36653_4_gram361 : Tree 11 := .split 7 0x4210405154a1a185815021505310 0 8 (106655564436005) box36653_4_gram362 box36653_4_gram363
private theorem box36653_4_gram361_checked : box36653_4_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram359_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram361_run box36653_4_gram361_left_eq box36653_4_gram361_right_eq box36653_4_gram362_checked box36653_4_gram363_checked

def box36653_4_gram359 : Tree 11 := .split 3 0xa08331808150 0 5 (183551131428281) box36653_4_gram360 box36653_4_gram361
private theorem box36653_4_gram359_checked : box36653_4_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram351_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram359_run box36653_4_gram359_left_eq box36653_4_gram359_right_eq box36653_4_gram360_checked box36653_4_gram361_checked

def box36653_4_gram351 : Tree 11 := .split 0 0x0 5 8 (-68207780939867) box36653_4_gram352 box36653_4_gram359
private theorem box36653_4_gram351_checked : box36653_4_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram350_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram351_run box36653_4_gram351_left_eq box36653_4_gram351_right_eq box36653_4_gram352_checked box36653_4_gram359_checked

private def box36653_4_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram350_right.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a38465434051543143805320541053a8a384405143805410321040833180))).map Grid.toRows)
private def box36653_4_gram364_run0 : Option (Grid 11) := box36653_4_gram364_run0Rows.map Grid.ofRows
private theorem box36653_4_gram364_run0_eq : (box36653_4_gram350_right.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a38465434051543143805320541053a8a384405143805410321040833180)) = box36653_4_gram364_run0 := by decide +kernel

private def box36653_4_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run0.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a384654340515431438053205410))).map Grid.toRows)
private def box36653_4_gram364_run8 : Option (Grid 11) := box36653_4_gram364_run8Rows.map Grid.ofRows
private theorem box36653_4_gram364_run8_eq : (box36653_4_gram364_run0.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a384654340515431438053205410)) = box36653_4_gram364_run8 := by decide +kernel

private def box36653_4_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run8.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a38465436052405154314380))).map Grid.toRows)
private def box36653_4_gram364_run16 : Option (Grid 11) := box36653_4_gram364_run16Rows.map Grid.ofRows
private theorem box36653_4_gram364_run16_eq : (box36653_4_gram364_run8.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a38465436052405154314380)) = box36653_4_gram364_run16 := by decide +kernel

private def box36653_4_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run16.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260))).map Grid.toRows)
private def box36653_4_gram364_run24 : Option (Grid 11) := box36653_4_gram364_run24Rows.map Grid.ofRows
private theorem box36653_4_gram364_run24_eq : (box36653_4_gram364_run16.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260)) = box36653_4_gram364_run24 := by decide +kernel

private def box36653_4_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run24.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a38465436052405154314380326065205320))).map Grid.toRows)
private def box36653_4_gram364_run32 : Option (Grid 11) := box36653_4_gram364_run32Rows.map Grid.ofRows
private theorem box36653_4_gram364_run32_eq : (box36653_4_gram364_run24.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a38465436052405154314380326065205320)) = box36653_4_gram364_run32 := by decide +kernel

private def box36653_4_gram364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run32.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a384))).map Grid.toRows)
private def box36653_4_gram364_run40 : Option (Grid 11) := box36653_4_gram364_run40Rows.map Grid.ofRows
private theorem box36653_4_gram364_run40_eq : (box36653_4_gram364_run32.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a384)) = box36653_4_gram364_run40 := by decide +kernel

private def box36653_4_gram364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run40.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a384406365436052))).map Grid.toRows)
private def box36653_4_gram364_run48 : Option (Grid 11) := box36653_4_gram364_run48Rows.map Grid.ofRows
private theorem box36653_4_gram364_run48_eq : (box36653_4_gram364_run40.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a384406365436052)) = box36653_4_gram364_run48 := by decide +kernel

private def box36653_4_gram364_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run48.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a38440636543605240514380))).map Grid.toRows)
private def box36653_4_gram364_run56 : Option (Grid 11) := box36653_4_gram364_run56Rows.map Grid.ofRows
private theorem box36653_4_gram364_run56_eq : (box36653_4_gram364_run48.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a38440636543605240514380)) = box36653_4_gram364_run56 := by decide +kernel

private def box36653_4_gram364_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run56.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520))).map Grid.toRows)
private def box36653_4_gram364_run64 : Option (Grid 11) := box36653_4_gram364_run64Rows.map Grid.ofRows
private theorem box36653_4_gram364_run64_eq : (box36653_4_gram364_run56.bind (run row36653Orientation.signs 8 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520)) = box36653_4_gram364_run64 := by decide +kernel

private def box36653_4_gram364_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run64.bind (run row36653Orientation.signs 8 0x6043605240515041436065205410546340636543605240514380536065205410))).map Grid.toRows)
private def box36653_4_gram364_run72 : Option (Grid 11) := box36653_4_gram364_run72Rows.map Grid.ofRows
private theorem box36653_4_gram364_run72_eq : (box36653_4_gram364_run64.bind (run row36653Orientation.signs 8 0x6043605240515041436065205410546340636543605240514380536065205410)) = box36653_4_gram364_run72 := by decide +kernel

private def box36653_4_gram364_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram364_run72.bind (run row36653Orientation.signs 8 0x60436052405150414360652054105463))).map Grid.toRows)
private def box36653_4_gram364_run80 : Option (Grid 11) := box36653_4_gram364_run80Rows.map Grid.ofRows
private theorem box36653_4_gram364_run80_eq : (box36653_4_gram364_run72.bind (run row36653Orientation.signs 8 0x60436052405150414360652054105463)) = box36653_4_gram364_run80 := by decide +kernel

private theorem box36653_4_gram364_run : box36653_4_gram350_right.bind (run row36653Orientation.signs 88 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a38465434051543143805320541053a8a384405143805410321040833180) = box36653_4_gram364_run80 :=
  run_from_eq row36653Orientation.signs 8 80 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a38465434051543143805320541053a8a384405143805410321040833180 box36653_4_gram364_run0_eq (run_from_eq row36653Orientation.signs 8 72 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a384654340515431438053205410 box36653_4_gram364_run8_eq (run_from_eq row36653Orientation.signs 8 64 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a38465436052405154314380 box36653_4_gram364_run16_eq (run_from_eq row36653Orientation.signs 8 56 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260 box36653_4_gram364_run24_eq (run_from_eq row36653Orientation.signs 8 48 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a38465436052405154314380326065205320 box36653_4_gram364_run32_eq (run_from_eq row36653Orientation.signs 8 40 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a384 box36653_4_gram364_run40_eq (run_from_eq row36653Orientation.signs 8 32 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a384406365436052 box36653_4_gram364_run48_eq (run_from_eq row36653Orientation.signs 8 24 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a38440636543605240514380 box36653_4_gram364_run56_eq (run_from_eq row36653Orientation.signs 8 16 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520 box36653_4_gram364_run64_eq (run_from_eq row36653Orientation.signs 8 8 0x6043605240515041436065205410546340636543605240514380536065205410 box36653_4_gram364_run72_eq (box36653_4_gram364_run80_eq))))))))))

def box36653_4_gram364 : Tree 11 := .close 88 0x604360524051504143606520541054634063654360524051438053606520541053a8a354406365436052405143806520541053a8a3844063654360524051438065205320541053a8a38440636543605240515431438032606520532053a8a3846543605240515431438032606520532053a8a384654360524051543143803260652053a8a3846543605240515431438053a8a38465434051543143805320541053a8a384405143805410321040833180
private theorem box36653_4_gram364_checked : box36653_4_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram350_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram364_run (by decide +kernel)

def box36653_4_gram350 : Tree 11 := .split 1 0x2150 0 8 (119471492268051) box36653_4_gram351 box36653_4_gram364
private theorem box36653_4_gram350_checked : box36653_4_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram338_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram350_run box36653_4_gram350_left_eq box36653_4_gram350_right_eq box36653_4_gram351_checked box36653_4_gram364_checked

def box36653_4_gram338 : Tree 11 := .split 0 0x0 0 5 (170735203596235) box36653_4_gram339 box36653_4_gram350
private theorem box36653_4_gram338_checked : box36653_4_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram337_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram338_run box36653_4_gram338_left_eq box36653_4_gram338_right_eq box36653_4_gram339_checked box36653_4_gram350_checked

private def box36653_4_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram337_right.bind (run row36653Orientation.signs 2 0x405154a8))).map Grid.toRows)
private def box36653_4_gram365_run0 : Option (Grid 11) := box36653_4_gram365_run0Rows.map Grid.ofRows
private theorem box36653_4_gram365_run0_eq : (box36653_4_gram337_right.bind (run row36653Orientation.signs 2 0x405154a8)) = box36653_4_gram365_run0 := by decide +kernel

private theorem box36653_4_gram365_run : box36653_4_gram337_right.bind (run row36653Orientation.signs 2 0x405154a8) = box36653_4_gram365_run0 :=
  box36653_4_gram365_run0_eq

private def box36653_4_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram365_run0 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram365_left : Option (Grid 11) := box36653_4_gram365_leftRows.map Grid.ofRows
private theorem box36653_4_gram365_left_eq : splitChild? row36653Orientation.signs box36653_4_gram365_run0 0 0 0 5 (170735203596235) false = box36653_4_gram365_left := by decide +kernel

private def box36653_4_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram365_run0 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram365_right : Option (Grid 11) := box36653_4_gram365_rightRows.map Grid.ofRows
private theorem box36653_4_gram365_right_eq : splitChild? row36653Orientation.signs box36653_4_gram365_run0 0 0 0 5 (170735203596235) true = box36653_4_gram365_right := by decide +kernel

private def box36653_4_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram365_left.bind (run row36653Orientation.signs 4 0xa384438040512150))).map Grid.toRows)
private def box36653_4_gram366_run0 : Option (Grid 11) := box36653_4_gram366_run0Rows.map Grid.ofRows
private theorem box36653_4_gram366_run0_eq : (box36653_4_gram365_left.bind (run row36653Orientation.signs 4 0xa384438040512150)) = box36653_4_gram366_run0 := by decide +kernel

private theorem box36653_4_gram366_run : box36653_4_gram365_left.bind (run row36653Orientation.signs 4 0xa384438040512150) = box36653_4_gram366_run0 :=
  box36653_4_gram366_run0_eq

private def box36653_4_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram366_run0 0 0 5 8 (-16944069611683) false).map Grid.toRows)
private def box36653_4_gram366_left : Option (Grid 11) := box36653_4_gram366_leftRows.map Grid.ofRows
private theorem box36653_4_gram366_left_eq : splitChild? row36653Orientation.signs box36653_4_gram366_run0 0 0 5 8 (-16944069611683) false = box36653_4_gram366_left := by decide +kernel

private def box36653_4_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram366_run0 0 0 5 8 (-16944069611683) true).map Grid.toRows)
private def box36653_4_gram366_right : Option (Grid 11) := box36653_4_gram366_rightRows.map Grid.ofRows
private theorem box36653_4_gram366_right_eq : splitChild? row36653Orientation.signs box36653_4_gram366_run0 0 0 5 8 (-16944069611683) true = box36653_4_gram366_right := by decide +kernel

private def box36653_4_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram366_left.bind (run row36653Orientation.signs 8 0x53a8a340a083a340a0834051a052605254a1a285a185658282508150))).map Grid.toRows)
private def box36653_4_gram367_run0 : Option (Grid 11) := box36653_4_gram367_run0Rows.map Grid.ofRows
private theorem box36653_4_gram367_run0_eq : (box36653_4_gram366_left.bind (run row36653Orientation.signs 8 0x53a8a340a083a340a0834051a052605254a1a285a185658282508150)) = box36653_4_gram367_run0 := by decide +kernel

private def box36653_4_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram367_run0.bind (run row36653Orientation.signs 6 0x53a8a340a083a340a0834051))).map Grid.toRows)
private def box36653_4_gram367_run8 : Option (Grid 11) := box36653_4_gram367_run8Rows.map Grid.ofRows
private theorem box36653_4_gram367_run8_eq : (box36653_4_gram367_run0.bind (run row36653Orientation.signs 6 0x53a8a340a083a340a0834051)) = box36653_4_gram367_run8 := by decide +kernel

private theorem box36653_4_gram367_run : box36653_4_gram366_left.bind (run row36653Orientation.signs 14 0x53a8a340a083a340a0834051a052605254a1a285a185658282508150) = box36653_4_gram367_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a340a083a340a0834051a052605254a1a285a185658282508150 box36653_4_gram367_run0_eq (box36653_4_gram367_run8_eq)

private def box36653_4_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram367_run8 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram367_left : Option (Grid 11) := box36653_4_gram367_leftRows.map Grid.ofRows
private theorem box36653_4_gram367_left_eq : splitChild? row36653Orientation.signs box36653_4_gram367_run8 0 0 0 8 (119471492268051) false = box36653_4_gram367_left := by decide +kernel

private def box36653_4_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram367_run8 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram367_right : Option (Grid 11) := box36653_4_gram367_rightRows.map Grid.ofRows
private theorem box36653_4_gram367_right_eq : splitChild? row36653Orientation.signs box36653_4_gram367_run8 0 0 0 8 (119471492268051) true = box36653_4_gram367_right := by decide +kernel

private def box36653_4_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram367_left.bind (run row36653Orientation.signs 8 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210a1856043405154804380318082508150))).map Grid.toRows)
private def box36653_4_gram368_run0 : Option (Grid 11) := box36653_4_gram368_run0Rows.map Grid.ofRows
private theorem box36653_4_gram368_run0_eq : (box36653_4_gram367_left.bind (run row36653Orientation.signs 8 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210a1856043405154804380318082508150)) = box36653_4_gram368_run0 := by decide +kernel

private def box36653_4_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram368_run0.bind (run row36653Orientation.signs 8 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210))).map Grid.toRows)
private def box36653_4_gram368_run8 : Option (Grid 11) := box36653_4_gram368_run8Rows.map Grid.ofRows
private theorem box36653_4_gram368_run8_eq : (box36653_4_gram368_run0.bind (run row36653Orientation.signs 8 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210)) = box36653_4_gram368_run8 := by decide +kernel

private def box36653_4_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram368_run8.bind (run row36653Orientation.signs 8 0x632131803250815032408530612053a84286618464536043))).map Grid.toRows)
private def box36653_4_gram368_run16 : Option (Grid 11) := box36653_4_gram368_run16Rows.map Grid.ofRows
private theorem box36653_4_gram368_run16_eq : (box36653_4_gram368_run8.bind (run row36653Orientation.signs 8 0x632131803250815032408530612053a84286618464536043)) = box36653_4_gram368_run16 := by decide +kernel

private def box36653_4_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram368_run16.bind (run row36653Orientation.signs 4 0x6321318032508150))).map Grid.toRows)
private def box36653_4_gram368_run24 : Option (Grid 11) := box36653_4_gram368_run24Rows.map Grid.ofRows
private theorem box36653_4_gram368_run24_eq : (box36653_4_gram368_run16.bind (run row36653Orientation.signs 4 0x6321318032508150)) = box36653_4_gram368_run24 := by decide +kernel

private theorem box36653_4_gram368_run : box36653_4_gram367_left.bind (run row36653Orientation.signs 28 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210a1856043405154804380318082508150) = box36653_4_gram368_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210a1856043405154804380318082508150 box36653_4_gram368_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210 box36653_4_gram368_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x632131803250815032408530612053a84286618464536043 box36653_4_gram368_run16_eq (box36653_4_gram368_run24_eq)))

def box36653_4_gram368 : Tree 11 := .close 28 0x632131803250815032408530612053a84286618464536043605254a153804380a340652053104210a1856043405154804380318082508150
private theorem box36653_4_gram368_checked : box36653_4_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram367_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram368_run (by decide +kernel)

private def box36653_4_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram367_right.bind (run row36653Orientation.signs 8 0x4321318081502150324042866485438582656584508354636453405154315380438053104210321040836582318082508150))).map Grid.toRows)
private def box36653_4_gram369_run0 : Option (Grid 11) := box36653_4_gram369_run0Rows.map Grid.ofRows
private theorem box36653_4_gram369_run0_eq : (box36653_4_gram367_right.bind (run row36653Orientation.signs 8 0x4321318081502150324042866485438582656584508354636453405154315380438053104210321040836582318082508150)) = box36653_4_gram369_run0 := by decide +kernel

private def box36653_4_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram369_run0.bind (run row36653Orientation.signs 8 0x43213180815021503240428664854385826565845083546364534051543153804380))).map Grid.toRows)
private def box36653_4_gram369_run8 : Option (Grid 11) := box36653_4_gram369_run8Rows.map Grid.ofRows
private theorem box36653_4_gram369_run8_eq : (box36653_4_gram369_run0.bind (run row36653Orientation.signs 8 0x43213180815021503240428664854385826565845083546364534051543153804380)) = box36653_4_gram369_run8 := by decide +kernel

private def box36653_4_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram369_run8.bind (run row36653Orientation.signs 8 0x432131808150215032404286648543858265))).map Grid.toRows)
private def box36653_4_gram369_run16 : Option (Grid 11) := box36653_4_gram369_run16Rows.map Grid.ofRows
private theorem box36653_4_gram369_run16_eq : (box36653_4_gram369_run8.bind (run row36653Orientation.signs 8 0x432131808150215032404286648543858265)) = box36653_4_gram369_run16 := by decide +kernel

private def box36653_4_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram369_run16.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_4_gram369_run24 : Option (Grid 11) := box36653_4_gram369_run24Rows.map Grid.ofRows
private theorem box36653_4_gram369_run24_eq : (box36653_4_gram369_run16.bind (run row36653Orientation.signs 1 0x4321)) = box36653_4_gram369_run24 := by decide +kernel

private theorem box36653_4_gram369_run : box36653_4_gram367_right.bind (run row36653Orientation.signs 25 0x4321318081502150324042866485438582656584508354636453405154315380438053104210321040836582318082508150) = box36653_4_gram369_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4321318081502150324042866485438582656584508354636453405154315380438053104210321040836582318082508150 box36653_4_gram369_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x43213180815021503240428664854385826565845083546364534051543153804380 box36653_4_gram369_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x432131808150215032404286648543858265 box36653_4_gram369_run16_eq (box36653_4_gram369_run24_eq)))

def box36653_4_gram369 : Tree 11 := .close 25 0x4321318081502150324042866485438582656584508354636453405154315380438053104210321040836582318082508150
private theorem box36653_4_gram369_checked : box36653_4_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram367_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram369_run (by decide +kernel)

def box36653_4_gram367 : Tree 11 := .split 14 0x53a8a340a083a340a0834051a052605254a1a285a185658282508150 0 8 (119471492268051) box36653_4_gram368 box36653_4_gram369
private theorem box36653_4_gram367_checked : box36653_4_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram366_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram367_run box36653_4_gram367_left_eq box36653_4_gram367_right_eq box36653_4_gram368_checked box36653_4_gram369_checked

private def box36653_4_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram366_right.bind (run row36653Orientation.signs 8 0x653232616321324061204286658461846043643042104385605254a140515380531054a853a8a1853184658282508150))).map Grid.toRows)
private def box36653_4_gram370_run0 : Option (Grid 11) := box36653_4_gram370_run0Rows.map Grid.ofRows
private theorem box36653_4_gram370_run0_eq : (box36653_4_gram366_right.bind (run row36653Orientation.signs 8 0x653232616321324061204286658461846043643042104385605254a140515380531054a853a8a1853184658282508150)) = box36653_4_gram370_run0 := by decide +kernel

private def box36653_4_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram370_run0.bind (run row36653Orientation.signs 8 0x653232616321324061204286658461846043643042104385605254a140515380))).map Grid.toRows)
private def box36653_4_gram370_run8 : Option (Grid 11) := box36653_4_gram370_run8Rows.map Grid.ofRows
private theorem box36653_4_gram370_run8_eq : (box36653_4_gram370_run0.bind (run row36653Orientation.signs 8 0x653232616321324061204286658461846043643042104385605254a140515380)) = box36653_4_gram370_run8 := by decide +kernel

private def box36653_4_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram370_run8.bind (run row36653Orientation.signs 8 0x65323261632132406120428665846184))).map Grid.toRows)
private def box36653_4_gram370_run16 : Option (Grid 11) := box36653_4_gram370_run16Rows.map Grid.ofRows
private theorem box36653_4_gram370_run16_eq : (box36653_4_gram370_run8.bind (run row36653Orientation.signs 8 0x65323261632132406120428665846184)) = box36653_4_gram370_run16 := by decide +kernel

private theorem box36653_4_gram370_run : box36653_4_gram366_right.bind (run row36653Orientation.signs 24 0x653232616321324061204286658461846043643042104385605254a140515380531054a853a8a1853184658282508150) = box36653_4_gram370_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x653232616321324061204286658461846043643042104385605254a140515380531054a853a8a1853184658282508150 box36653_4_gram370_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x653232616321324061204286658461846043643042104385605254a140515380 box36653_4_gram370_run8_eq (box36653_4_gram370_run16_eq))

def box36653_4_gram370 : Tree 11 := .close 24 0x653232616321324061204286658461846043643042104385605254a140515380531054a853a8a1853184658282508150
private theorem box36653_4_gram370_checked : box36653_4_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram366_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram370_run (by decide +kernel)

def box36653_4_gram366 : Tree 11 := .split 4 0xa384438040512150 5 8 (-16944069611683) box36653_4_gram367 box36653_4_gram370
private theorem box36653_4_gram366_checked : box36653_4_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram365_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram366_run box36653_4_gram366_left_eq box36653_4_gram366_right_eq box36653_4_gram367_checked box36653_4_gram370_checked

private def box36653_4_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram365_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram371_run0 : Option (Grid 11) := box36653_4_gram371_run0Rows.map Grid.ofRows
private theorem box36653_4_gram371_run0_eq : (box36653_4_gram365_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram371_run0 := by decide +kernel

private theorem box36653_4_gram371_run : box36653_4_gram365_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram371_run0 :=
  box36653_4_gram371_run0_eq

private def box36653_4_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram371_run0 0 0 5 8 (-16944069611683) false).map Grid.toRows)
private def box36653_4_gram371_left : Option (Grid 11) := box36653_4_gram371_leftRows.map Grid.ofRows
private theorem box36653_4_gram371_left_eq : splitChild? row36653Orientation.signs box36653_4_gram371_run0 0 0 5 8 (-16944069611683) false = box36653_4_gram371_left := by decide +kernel

private def box36653_4_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram371_run0 0 0 5 8 (-16944069611683) true).map Grid.toRows)
private def box36653_4_gram371_right : Option (Grid 11) := box36653_4_gram371_rightRows.map Grid.ofRows
private theorem box36653_4_gram371_right_eq : splitChild? row36653Orientation.signs box36653_4_gram371_run0 0 0 5 8 (-16944069611683) true = box36653_4_gram371_right := by decide +kernel

private theorem box36653_4_gram372_run : box36653_4_gram371_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram371_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram371_left

private def box36653_4_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram371_left 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram372_left : Option (Grid 11) := box36653_4_gram372_leftRows.map Grid.ofRows
private theorem box36653_4_gram372_left_eq : splitChild? row36653Orientation.signs box36653_4_gram371_left 0 0 0 8 (119471492268051) false = box36653_4_gram372_left := by decide +kernel

private def box36653_4_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram371_left 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram372_right : Option (Grid 11) := box36653_4_gram372_rightRows.map Grid.ofRows
private theorem box36653_4_gram372_right_eq : splitChild? row36653Orientation.signs box36653_4_gram371_left 0 0 0 8 (119471492268051) true = box36653_4_gram372_right := by decide +kernel

private def box36653_4_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram372_left.bind (run row36653Orientation.signs 8 0x6184645353a8a384438042104051612054a1538053103210a1856582318082508150))).map Grid.toRows)
private def box36653_4_gram373_run0 : Option (Grid 11) := box36653_4_gram373_run0Rows.map Grid.ofRows
private theorem box36653_4_gram373_run0_eq : (box36653_4_gram372_left.bind (run row36653Orientation.signs 8 0x6184645353a8a384438042104051612054a1538053103210a1856582318082508150)) = box36653_4_gram373_run0 := by decide +kernel

private def box36653_4_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram373_run0.bind (run row36653Orientation.signs 8 0x6184645353a8a384438042104051612054a1))).map Grid.toRows)
private def box36653_4_gram373_run8 : Option (Grid 11) := box36653_4_gram373_run8Rows.map Grid.ofRows
private theorem box36653_4_gram373_run8_eq : (box36653_4_gram373_run0.bind (run row36653Orientation.signs 8 0x6184645353a8a384438042104051612054a1)) = box36653_4_gram373_run8 := by decide +kernel

private def box36653_4_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram373_run8.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_4_gram373_run16 : Option (Grid 11) := box36653_4_gram373_run16Rows.map Grid.ofRows
private theorem box36653_4_gram373_run16_eq : (box36653_4_gram373_run8.bind (run row36653Orientation.signs 1 0x6184)) = box36653_4_gram373_run16 := by decide +kernel

private theorem box36653_4_gram373_run : box36653_4_gram372_left.bind (run row36653Orientation.signs 17 0x6184645353a8a384438042104051612054a1538053103210a1856582318082508150) = box36653_4_gram373_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6184645353a8a384438042104051612054a1538053103210a1856582318082508150 box36653_4_gram373_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6184645353a8a384438042104051612054a1 box36653_4_gram373_run8_eq (box36653_4_gram373_run16_eq))

private def box36653_4_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram373_run16 0 0 0 5 (183551131428281) false).map Grid.toRows)
private def box36653_4_gram373_left : Option (Grid 11) := box36653_4_gram373_leftRows.map Grid.ofRows
private theorem box36653_4_gram373_left_eq : splitChild? row36653Orientation.signs box36653_4_gram373_run16 0 0 0 5 (183551131428281) false = box36653_4_gram373_left := by decide +kernel

private def box36653_4_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram373_run16 0 0 0 5 (183551131428281) true).map Grid.toRows)
private def box36653_4_gram373_right : Option (Grid 11) := box36653_4_gram373_rightRows.map Grid.ofRows
private theorem box36653_4_gram373_right_eq : splitChild? row36653Orientation.signs box36653_4_gram373_run16 0 0 0 5 (183551131428281) true = box36653_4_gram373_right := by decide +kernel

private def box36653_4_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram373_left.bind (run row36653Orientation.signs 8 0x4321438032404286645365824081825081502150))).map Grid.toRows)
private def box36653_4_gram374_run0 : Option (Grid 11) := box36653_4_gram374_run0Rows.map Grid.ofRows
private theorem box36653_4_gram374_run0_eq : (box36653_4_gram373_left.bind (run row36653Orientation.signs 8 0x4321438032404286645365824081825081502150)) = box36653_4_gram374_run0 := by decide +kernel

private def box36653_4_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram374_run0.bind (run row36653Orientation.signs 2 0x43214380))).map Grid.toRows)
private def box36653_4_gram374_run8 : Option (Grid 11) := box36653_4_gram374_run8Rows.map Grid.ofRows
private theorem box36653_4_gram374_run8_eq : (box36653_4_gram374_run0.bind (run row36653Orientation.signs 2 0x43214380)) = box36653_4_gram374_run8 := by decide +kernel

private theorem box36653_4_gram374_run : box36653_4_gram373_left.bind (run row36653Orientation.signs 10 0x4321438032404286645365824081825081502150) = box36653_4_gram374_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4321438032404286645365824081825081502150 box36653_4_gram374_run0_eq (box36653_4_gram374_run8_eq)

def box36653_4_gram374 : Tree 11 := .close 10 0x4321438032404286645365824081825081502150
private theorem box36653_4_gram374_checked : box36653_4_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram373_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram374_run (by decide +kernel)

private def box36653_4_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram373_right.bind (run row36653Orientation.signs 8 0x42866485645382536582538242a1824132414231438032604286a285a1856453658260324081326153803180825081502150))).map Grid.toRows)
private def box36653_4_gram375_run0 : Option (Grid 11) := box36653_4_gram375_run0Rows.map Grid.ofRows
private theorem box36653_4_gram375_run0_eq : (box36653_4_gram373_right.bind (run row36653Orientation.signs 8 0x42866485645382536582538242a1824132414231438032604286a285a1856453658260324081326153803180825081502150)) = box36653_4_gram375_run0 := by decide +kernel

private def box36653_4_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram375_run0.bind (run row36653Orientation.signs 8 0x42866485645382536582538242a1824132414231438032604286a285a18564536582))).map Grid.toRows)
private def box36653_4_gram375_run8 : Option (Grid 11) := box36653_4_gram375_run8Rows.map Grid.ofRows
private theorem box36653_4_gram375_run8_eq : (box36653_4_gram375_run0.bind (run row36653Orientation.signs 8 0x42866485645382536582538242a1824132414231438032604286a285a18564536582)) = box36653_4_gram375_run8 := by decide +kernel

private def box36653_4_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram375_run8.bind (run row36653Orientation.signs 8 0x42866485645382536582538242a182413241))).map Grid.toRows)
private def box36653_4_gram375_run16 : Option (Grid 11) := box36653_4_gram375_run16Rows.map Grid.ofRows
private theorem box36653_4_gram375_run16_eq : (box36653_4_gram375_run8.bind (run row36653Orientation.signs 8 0x42866485645382536582538242a182413241)) = box36653_4_gram375_run16 := by decide +kernel

private def box36653_4_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram375_run16.bind (run row36653Orientation.signs 1 0x4286))).map Grid.toRows)
private def box36653_4_gram375_run24 : Option (Grid 11) := box36653_4_gram375_run24Rows.map Grid.ofRows
private theorem box36653_4_gram375_run24_eq : (box36653_4_gram375_run16.bind (run row36653Orientation.signs 1 0x4286)) = box36653_4_gram375_run24 := by decide +kernel

private theorem box36653_4_gram375_run : box36653_4_gram373_right.bind (run row36653Orientation.signs 25 0x42866485645382536582538242a1824132414231438032604286a285a1856453658260324081326153803180825081502150) = box36653_4_gram375_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x42866485645382536582538242a1824132414231438032604286a285a1856453658260324081326153803180825081502150 box36653_4_gram375_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x42866485645382536582538242a1824132414231438032604286a285a18564536582 box36653_4_gram375_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x42866485645382536582538242a182413241 box36653_4_gram375_run16_eq (box36653_4_gram375_run24_eq)))

def box36653_4_gram375 : Tree 11 := .close 25 0x42866485645382536582538242a1824132414231438032604286a285a1856453658260324081326153803180825081502150
private theorem box36653_4_gram375_checked : box36653_4_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram373_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram375_run (by decide +kernel)

def box36653_4_gram373 : Tree 11 := .split 17 0x6184645353a8a384438042104051612054a1538053103210a1856582318082508150 0 5 (183551131428281) box36653_4_gram374 box36653_4_gram375
private theorem box36653_4_gram373_checked : box36653_4_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram372_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram373_run box36653_4_gram373_left_eq box36653_4_gram373_right_eq box36653_4_gram374_checked box36653_4_gram375_checked

private def box36653_4_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram372_right.bind (run row36653Orientation.signs 8 0x6520651061846453604360524051543181508140612053a843856584a3546453654365824051543153804380823053205410321053a8a384408343803180))).map Grid.toRows)
private def box36653_4_gram376_run0 : Option (Grid 11) := box36653_4_gram376_run0Rows.map Grid.ofRows
private theorem box36653_4_gram376_run0_eq : (box36653_4_gram372_right.bind (run row36653Orientation.signs 8 0x6520651061846453604360524051543181508140612053a843856584a3546453654365824051543153804380823053205410321053a8a384408343803180)) = box36653_4_gram376_run0 := by decide +kernel

private def box36653_4_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram376_run0.bind (run row36653Orientation.signs 8 0x6520651061846453604360524051543181508140612053a843856584a35464536543658240515431538043808230))).map Grid.toRows)
private def box36653_4_gram376_run8 : Option (Grid 11) := box36653_4_gram376_run8Rows.map Grid.ofRows
private theorem box36653_4_gram376_run8_eq : (box36653_4_gram376_run0.bind (run row36653Orientation.signs 8 0x6520651061846453604360524051543181508140612053a843856584a35464536543658240515431538043808230)) = box36653_4_gram376_run8 := by decide +kernel

private def box36653_4_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram376_run8.bind (run row36653Orientation.signs 8 0x6520651061846453604360524051543181508140612053a843856584a354))).map Grid.toRows)
private def box36653_4_gram376_run16 : Option (Grid 11) := box36653_4_gram376_run16Rows.map Grid.ofRows
private theorem box36653_4_gram376_run16_eq : (box36653_4_gram376_run8.bind (run row36653Orientation.signs 8 0x6520651061846453604360524051543181508140612053a843856584a354)) = box36653_4_gram376_run16 := by decide +kernel

private def box36653_4_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram376_run16.bind (run row36653Orientation.signs 7 0x6520651061846453604360524051))).map Grid.toRows)
private def box36653_4_gram376_run24 : Option (Grid 11) := box36653_4_gram376_run24Rows.map Grid.ofRows
private theorem box36653_4_gram376_run24_eq : (box36653_4_gram376_run16.bind (run row36653Orientation.signs 7 0x6520651061846453604360524051)) = box36653_4_gram376_run24 := by decide +kernel

private theorem box36653_4_gram376_run : box36653_4_gram372_right.bind (run row36653Orientation.signs 31 0x6520651061846453604360524051543181508140612053a843856584a3546453654365824051543153804380823053205410321053a8a384408343803180) = box36653_4_gram376_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x6520651061846453604360524051543181508140612053a843856584a3546453654365824051543153804380823053205410321053a8a384408343803180 box36653_4_gram376_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x6520651061846453604360524051543181508140612053a843856584a35464536543658240515431538043808230 box36653_4_gram376_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x6520651061846453604360524051543181508140612053a843856584a354 box36653_4_gram376_run16_eq (box36653_4_gram376_run24_eq)))

def box36653_4_gram376 : Tree 11 := .close 31 0x6520651061846453604360524051543181508140612053a843856584a3546453654365824051543153804380823053205410321053a8a384408343803180
private theorem box36653_4_gram376_checked : box36653_4_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram372_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram376_run (by decide +kernel)

def box36653_4_gram372 : Tree 11 := .split 0 0x0 0 8 (119471492268051) box36653_4_gram373 box36653_4_gram376
private theorem box36653_4_gram372_checked : box36653_4_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram371_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram372_run box36653_4_gram372_left_eq box36653_4_gram372_right_eq box36653_4_gram373_checked box36653_4_gram376_checked

private def box36653_4_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram371_right.bind (run row36653Orientation.signs 8 0x5062654360435341438053405410405154a8))).map Grid.toRows)
private def box36653_4_gram377_run0 : Option (Grid 11) := box36653_4_gram377_run0Rows.map Grid.ofRows
private theorem box36653_4_gram377_run0_eq : (box36653_4_gram371_right.bind (run row36653Orientation.signs 8 0x5062654360435341438053405410405154a8)) = box36653_4_gram377_run0 := by decide +kernel

private def box36653_4_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram377_run0.bind (run row36653Orientation.signs 1 0x5062))).map Grid.toRows)
private def box36653_4_gram377_run8 : Option (Grid 11) := box36653_4_gram377_run8Rows.map Grid.ofRows
private theorem box36653_4_gram377_run8_eq : (box36653_4_gram377_run0.bind (run row36653Orientation.signs 1 0x5062)) = box36653_4_gram377_run8 := by decide +kernel

private theorem box36653_4_gram377_run : box36653_4_gram371_right.bind (run row36653Orientation.signs 9 0x5062654360435341438053405410405154a8) = box36653_4_gram377_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x5062654360435341438053405410405154a8 box36653_4_gram377_run0_eq (box36653_4_gram377_run8_eq)

def box36653_4_gram377 : Tree 11 := .close 9 0x5062654360435341438053405410405154a8
private theorem box36653_4_gram377_checked : box36653_4_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram371_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram377_run (by decide +kernel)

def box36653_4_gram371 : Tree 11 := .split 1 0x2150 5 8 (-16944069611683) box36653_4_gram372 box36653_4_gram377
private theorem box36653_4_gram371_checked : box36653_4_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram365_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram371_run box36653_4_gram371_left_eq box36653_4_gram371_right_eq box36653_4_gram372_checked box36653_4_gram377_checked

def box36653_4_gram365 : Tree 11 := .split 2 0x405154a8 0 5 (170735203596235) box36653_4_gram366 box36653_4_gram371
private theorem box36653_4_gram365_checked : box36653_4_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram337_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram365_run box36653_4_gram365_left_eq box36653_4_gram365_right_eq box36653_4_gram366_checked box36653_4_gram371_checked

def box36653_4_gram337 : Tree 11 := .split 1 0x3180 5 8 (-42575925275775) box36653_4_gram338 box36653_4_gram365
theorem box36653_4_gram337_checked : box36653_4_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram336_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram337_run box36653_4_gram337_left_eq box36653_4_gram337_right_eq box36653_4_gram338_checked box36653_4_gram365_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
