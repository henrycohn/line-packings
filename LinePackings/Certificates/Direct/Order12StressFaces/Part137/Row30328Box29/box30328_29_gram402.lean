module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram401_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_29_gram402_run0 : Option (Grid 12) := box30328_29_gram402_run0Rows.map Grid.ofRows
private theorem box30328_29_gram402_run0_eq : (box30328_29_gram401_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_29_gram402_run0 := by decide +kernel

private theorem box30328_29_gram402_run : box30328_29_gram401_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_29_gram402_run0 :=
  box30328_29_gram402_run0_eq

private def box30328_29_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram402_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram402_left : Option (Grid 12) := box30328_29_gram402_leftRows.map Grid.ofRows
private theorem box30328_29_gram402_left_eq : splitChild? row30328Orientation.signs box30328_29_gram402_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram402_left := by decide +kernel

private def box30328_29_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram402_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram402_right : Option (Grid 12) := box30328_29_gram402_rightRows.map Grid.ofRows
private theorem box30328_29_gram402_right_eq : splitChild? row30328Orientation.signs box30328_29_gram402_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram402_right := by decide +kernel

private def box30328_29_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram402_left.bind (run row30328Orientation.signs 6 0x72a0a0b571a5b052a1b5ba75))).map Grid.toRows)
private def box30328_29_gram403_run0 : Option (Grid 12) := box30328_29_gram403_run0Rows.map Grid.ofRows
private theorem box30328_29_gram403_run0_eq : (box30328_29_gram402_left.bind (run row30328Orientation.signs 6 0x72a0a0b571a5b052a1b5ba75)) = box30328_29_gram403_run0 := by decide +kernel

private theorem box30328_29_gram403_run : box30328_29_gram402_left.bind (run row30328Orientation.signs 6 0x72a0a0b571a5b052a1b5ba75) = box30328_29_gram403_run0 :=
  box30328_29_gram403_run0_eq

private def box30328_29_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram403_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram403_left : Option (Grid 12) := box30328_29_gram403_leftRows.map Grid.ofRows
private theorem box30328_29_gram403_left_eq : splitChild? row30328Orientation.signs box30328_29_gram403_run0 0 0 0 7 (108078129635756) false = box30328_29_gram403_left := by decide +kernel

private def box30328_29_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram403_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram403_right : Option (Grid 12) := box30328_29_gram403_rightRows.map Grid.ofRows
private theorem box30328_29_gram403_right_eq : splitChild? row30328Orientation.signs box30328_29_gram403_run0 0 0 0 7 (108078129635756) true = box30328_29_gram403_right := by decide +kernel

private def box30328_29_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram403_left.bind (run row30328Orientation.signs 3 0xa07272a0a072))).map Grid.toRows)
private def box30328_29_gram404_run0 : Option (Grid 12) := box30328_29_gram404_run0Rows.map Grid.ofRows
private theorem box30328_29_gram404_run0_eq : (box30328_29_gram403_left.bind (run row30328Orientation.signs 3 0xa07272a0a072)) = box30328_29_gram404_run0 := by decide +kernel

private theorem box30328_29_gram404_run : box30328_29_gram403_left.bind (run row30328Orientation.signs 3 0xa07272a0a072) = box30328_29_gram404_run0 :=
  box30328_29_gram404_run0_eq

private def box30328_29_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram404_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram404_left : Option (Grid 12) := box30328_29_gram404_leftRows.map Grid.ofRows
private theorem box30328_29_gram404_left_eq : splitChild? row30328Orientation.signs box30328_29_gram404_run0 0 0 0 5 (130578416770589) false = box30328_29_gram404_left := by decide +kernel

private def box30328_29_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram404_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram404_right : Option (Grid 12) := box30328_29_gram404_rightRows.map Grid.ofRows
private theorem box30328_29_gram404_right_eq : splitChild? row30328Orientation.signs box30328_29_gram404_run0 0 0 0 5 (130578416770589) true = box30328_29_gram404_right := by decide +kernel

private def box30328_29_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram404_left.bind (run row30328Orientation.signs 32 0x7250728672b5b2656583865382536372873265325320321063b853b782b68673827363a2b37063703170b310a2b5b27587656572637231726072b0713270721072b571a5a172b052b2717210b0a771a5a172712031207210a0512150))).map Grid.toRows)
private def box30328_29_gram405_run0 : Option (Grid 12) := box30328_29_gram405_run0Rows.map Grid.ofRows
private theorem box30328_29_gram405_run0_eq : (box30328_29_gram404_left.bind (run row30328Orientation.signs 32 0x7250728672b5b2656583865382536372873265325320321063b853b782b68673827363a2b37063703170b310a2b5b27587656572637231726072b0713270721072b571a5a172b052b2717210b0a771a5a172712031207210a0512150)) = box30328_29_gram405_run0 := by decide +kernel

private def box30328_29_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram405_run0.bind (run row30328Orientation.signs 14 0x7250728672b5b2656583865382536372873265325320321063b853b7))).map Grid.toRows)
private def box30328_29_gram405_run32 : Option (Grid 12) := box30328_29_gram405_run32Rows.map Grid.ofRows
private theorem box30328_29_gram405_run32_eq : (box30328_29_gram405_run0.bind (run row30328Orientation.signs 14 0x7250728672b5b2656583865382536372873265325320321063b853b7)) = box30328_29_gram405_run32 := by decide +kernel

private theorem box30328_29_gram405_run : box30328_29_gram404_left.bind (run row30328Orientation.signs 46 0x7250728672b5b2656583865382536372873265325320321063b853b782b68673827363a2b37063703170b310a2b5b27587656572637231726072b0713270721072b571a5a172b052b2717210b0a771a5a172712031207210a0512150) = box30328_29_gram405_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x7250728672b5b2656583865382536372873265325320321063b853b782b68673827363a2b37063703170b310a2b5b27587656572637231726072b0713270721072b571a5a172b052b2717210b0a771a5a172712031207210a0512150 box30328_29_gram405_run0_eq (box30328_29_gram405_run32_eq)

def box30328_29_gram405 : Tree 12 := .close 46 0x7250728672b5b2656583865382536372873265325320321063b853b782b68673827363a2b37063703170b310a2b5b27587656572637231726072b0713270721072b571a5a172b052b2717210b0a771a5a172712031207210a0512150
private theorem box30328_29_gram405_checked : box30328_29_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram404_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram405_run (by decide +kernel)

private def box30328_29_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram404_right.bind (run row30328Orientation.signs 32 0x63b8637286a0a853a2538253a672a372a8b7827380738753b3105310321031703172a0726072b071a05132707120721072b571a5a172b052b27171203120721072b571a5a172b2717210b0a771a5a172721071a5a172721071a5a172721071a5a17272a07120a0512150))).map Grid.toRows)
private def box30328_29_gram406_run0 : Option (Grid 12) := box30328_29_gram406_run0Rows.map Grid.ofRows
private theorem box30328_29_gram406_run0_eq : (box30328_29_gram404_right.bind (run row30328Orientation.signs 32 0x63b8637286a0a853a2538253a672a372a8b7827380738753b3105310321031703172a0726072b071a05132707120721072b571a5a172b052b27171203120721072b571a5a172b2717210b0a771a5a172721071a5a172721071a5a172721071a5a17272a07120a0512150)) = box30328_29_gram406_run0 := by decide +kernel

private def box30328_29_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram406_run0.bind (run row30328Orientation.signs 21 0x63b8637286a0a853a2538253a672a372a8b7827380738753b3105310321031703172a0726072b071a051))).map Grid.toRows)
private def box30328_29_gram406_run32 : Option (Grid 12) := box30328_29_gram406_run32Rows.map Grid.ofRows
private theorem box30328_29_gram406_run32_eq : (box30328_29_gram406_run0.bind (run row30328Orientation.signs 21 0x63b8637286a0a853a2538253a672a372a8b7827380738753b3105310321031703172a0726072b071a051)) = box30328_29_gram406_run32 := by decide +kernel

private theorem box30328_29_gram406_run : box30328_29_gram404_right.bind (run row30328Orientation.signs 53 0x63b8637286a0a853a2538253a672a372a8b7827380738753b3105310321031703172a0726072b071a05132707120721072b571a5a172b052b27171203120721072b571a5a172b2717210b0a771a5a172721071a5a172721071a5a172721071a5a17272a07120a0512150) = box30328_29_gram406_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x63b8637286a0a853a2538253a672a372a8b7827380738753b3105310321031703172a0726072b071a05132707120721072b571a5a172b052b27171203120721072b571a5a172b2717210b0a771a5a172721071a5a172721071a5a172721071a5a17272a07120a0512150 box30328_29_gram406_run0_eq (box30328_29_gram406_run32_eq)

private def box30328_29_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram406_run32 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram406_left : Option (Grid 12) := box30328_29_gram406_leftRows.map Grid.ofRows
private theorem box30328_29_gram406_left_eq : splitChild? row30328Orientation.signs box30328_29_gram406_run32 0 0 5 7 (-159402334219390) false = box30328_29_gram406_left := by decide +kernel

private def box30328_29_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram406_run32 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram406_right : Option (Grid 12) := box30328_29_gram406_rightRows.map Grid.ofRows
private theorem box30328_29_gram406_right_eq : splitChild? row30328Orientation.signs box30328_29_gram406_run32 0 0 5 7 (-159402334219390) true = box30328_29_gram406_right := by decide +kernel

private def box30328_29_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram406_left.bind (run row30328Orientation.signs 24 0x8076768560858675876565838073637287626052873276328532653263b853b782b672b56583865365726372653272a0))).map Grid.toRows)
private def box30328_29_gram407_run0 : Option (Grid 12) := box30328_29_gram407_run0Rows.map Grid.ofRows
private theorem box30328_29_gram407_run0_eq : (box30328_29_gram406_left.bind (run row30328Orientation.signs 24 0x8076768560858675876565838073637287626052873276328532653263b853b782b672b56583865365726372653272a0)) = box30328_29_gram407_run0 := by decide +kernel

private theorem box30328_29_gram407_run : box30328_29_gram406_left.bind (run row30328Orientation.signs 24 0x8076768560858675876565838073637287626052873276328532653263b853b782b672b56583865365726372653272a0) = box30328_29_gram407_run0 :=
  box30328_29_gram407_run0_eq

def box30328_29_gram407 : Tree 12 := .close 24 0x8076768560858675876565838073637287626052873276328532653263b853b782b672b56583865365726372653272a0
private theorem box30328_29_gram407_checked : box30328_29_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram406_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram407_run (by decide +kernel)

private def box30328_29_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram406_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_29_gram408_run0 : Option (Grid 12) := box30328_29_gram408_run0Rows.map Grid.ofRows
private theorem box30328_29_gram408_run0_eq : (box30328_29_gram406_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_29_gram408_run0 := by decide +kernel

private theorem box30328_29_gram408_run : box30328_29_gram406_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_29_gram408_run0 :=
  box30328_29_gram408_run0_eq

def box30328_29_gram408 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_29_gram408_checked : box30328_29_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram406_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram408_run (by decide +kernel)

def box30328_29_gram406 : Tree 12 := .split 53 0x63b8637286a0a853a2538253a672a372a8b7827380738753b3105310321031703172a0726072b071a05132707120721072b571a5a172b052b27171203120721072b571a5a172b2717210b0a771a5a172721071a5a172721071a5a172721071a5a17272a07120a0512150 5 7 (-159402334219390) box30328_29_gram407 box30328_29_gram408
private theorem box30328_29_gram406_checked : box30328_29_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram404_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram406_run box30328_29_gram406_left_eq box30328_29_gram406_right_eq box30328_29_gram407_checked box30328_29_gram408_checked

def box30328_29_gram404 : Tree 12 := .split 3 0xa07272a0a072 0 5 (130578416770589) box30328_29_gram405 box30328_29_gram406
private theorem box30328_29_gram404_checked : box30328_29_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram403_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram404_run box30328_29_gram404_left_eq box30328_29_gram404_right_eq box30328_29_gram405_checked box30328_29_gram406_checked

private def box30328_29_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram403_right.bind (run row30328Orientation.signs 8 0x72a0a07272a6a073a672637232707230))).map Grid.toRows)
private def box30328_29_gram409_run0 : Option (Grid 12) := box30328_29_gram409_run0Rows.map Grid.ofRows
private theorem box30328_29_gram409_run0_eq : (box30328_29_gram403_right.bind (run row30328Orientation.signs 8 0x72a0a07272a6a073a672637232707230)) = box30328_29_gram409_run0 := by decide +kernel

private theorem box30328_29_gram409_run : box30328_29_gram403_right.bind (run row30328Orientation.signs 8 0x72a0a07272a6a073a672637232707230) = box30328_29_gram409_run0 :=
  box30328_29_gram409_run0_eq

private def box30328_29_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram409_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram409_left : Option (Grid 12) := box30328_29_gram409_leftRows.map Grid.ofRows
private theorem box30328_29_gram409_left_eq : splitChild? row30328Orientation.signs box30328_29_gram409_run0 0 0 0 5 (130578416770589) false = box30328_29_gram409_left := by decide +kernel

private def box30328_29_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram409_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram409_right : Option (Grid 12) := box30328_29_gram409_rightRows.map Grid.ofRows
private theorem box30328_29_gram409_right_eq : splitChild? row30328Orientation.signs box30328_29_gram409_run0 0 0 0 5 (130578416770589) true = box30328_29_gram409_right := by decide +kernel

private def box30328_29_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram409_left.bind (run row30328Orientation.signs 32 0x658385636352653263b86583865363a265b086ba53b7b073a853a253a37263725320b3103210a8b753b78753b3a0317031725310321053b7b0733172b3a03210b073a3723172b3a032103172a0726072b052b271a0513270721071a5a175a372a1723270721071a5a172712031202150))).map Grid.toRows)
private def box30328_29_gram410_run0 : Option (Grid 12) := box30328_29_gram410_run0Rows.map Grid.ofRows
private theorem box30328_29_gram410_run0_eq : (box30328_29_gram409_left.bind (run row30328Orientation.signs 32 0x658385636352653263b86583865363a265b086ba53b7b073a853a253a37263725320b3103210a8b753b78753b3a0317031725310321053b7b0733172b3a03210b073a3723172b3a032103172a0726072b052b271a0513270721071a5a175a372a1723270721071a5a172712031202150)) = box30328_29_gram410_run0 := by decide +kernel

private def box30328_29_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram410_run0.bind (run row30328Orientation.signs 24 0x658385636352653263b86583865363a265b086ba53b7b073a853a253a37263725320b3103210a8b753b78753b3a03170))).map Grid.toRows)
private def box30328_29_gram410_run32 : Option (Grid 12) := box30328_29_gram410_run32Rows.map Grid.ofRows
private theorem box30328_29_gram410_run32_eq : (box30328_29_gram410_run0.bind (run row30328Orientation.signs 24 0x658385636352653263b86583865363a265b086ba53b7b073a853a253a37263725320b3103210a8b753b78753b3a03170)) = box30328_29_gram410_run32 := by decide +kernel

private theorem box30328_29_gram410_run : box30328_29_gram409_left.bind (run row30328Orientation.signs 56 0x658385636352653263b86583865363a265b086ba53b7b073a853a253a37263725320b3103210a8b753b78753b3a0317031725310321053b7b0733172b3a03210b073a3723172b3a032103172a0726072b052b271a0513270721071a5a175a372a1723270721071a5a172712031202150) = box30328_29_gram410_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x658385636352653263b86583865363a265b086ba53b7b073a853a253a37263725320b3103210a8b753b78753b3a0317031725310321053b7b0733172b3a03210b073a3723172b3a032103172a0726072b052b271a0513270721071a5a175a372a1723270721071a5a172712031202150 box30328_29_gram410_run0_eq (box30328_29_gram410_run32_eq)

def box30328_29_gram410 : Tree 12 := .close 56 0x658385636352653263b86583865363a265b086ba53b7b073a853a253a37263725320b3103210a8b753b78753b3a0317031725310321053b7b0733172b3a03210b073a3723172b3a032103172a0726072b052b271a0513270721071a5a175a372a1723270721071a5a172712031202150
private theorem box30328_29_gram410_checked : box30328_29_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram409_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram410_run (by decide +kernel)

private def box30328_29_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram409_right.bind (run row30328Orientation.signs 32 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a071a5a172a07271a5a172712031202150))).map Grid.toRows)
private def box30328_29_gram411_run0 : Option (Grid 12) := box30328_29_gram411_run0Rows.map Grid.ofRows
private theorem box30328_29_gram411_run0_eq : (box30328_29_gram409_right.bind (run row30328Orientation.signs 32 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a071a5a172a07271a5a172712031202150)) = box30328_29_gram411_run0 := by decide +kernel

private def box30328_29_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram411_run0.bind (run row30328Orientation.signs 9 0x71a5a172a072a05172a071a5a172a072a051))).map Grid.toRows)
private def box30328_29_gram411_run32 : Option (Grid 12) := box30328_29_gram411_run32Rows.map Grid.ofRows
private theorem box30328_29_gram411_run32_eq : (box30328_29_gram411_run0.bind (run row30328Orientation.signs 9 0x71a5a172a072a05172a071a5a172a072a051)) = box30328_29_gram411_run32 := by decide +kernel

private theorem box30328_29_gram411_run : box30328_29_gram409_right.bind (run row30328Orientation.signs 41 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a071a5a172a07271a5a172712031202150) = box30328_29_gram411_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a071a5a172a07271a5a172712031202150 box30328_29_gram411_run0_eq (box30328_29_gram411_run32_eq)

private def box30328_29_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram411_run32 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram411_left : Option (Grid 12) := box30328_29_gram411_leftRows.map Grid.ofRows
private theorem box30328_29_gram411_left_eq : splitChild? row30328Orientation.signs box30328_29_gram411_run32 0 0 5 7 (-159402334219390) false = box30328_29_gram411_left := by decide +kernel

private def box30328_29_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram411_run32 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram411_right : Option (Grid 12) := box30328_29_gram411_rightRows.map Grid.ofRows
private theorem box30328_29_gram411_right_eq : splitChild? row30328Orientation.signs box30328_29_gram411_run32 0 0 5 7 (-159402334219390) true = box30328_29_gram411_right := by decide +kernel

private def box30328_29_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram411_left.bind (run row30328Orientation.signs 32 0x63b882b686728730805282b68253317286a032a0825082308073a8538753a3b753b7b2a032a0b370b073b3a0a3b7b073b3a06370a8b7a3b78753a6726072b3a072a0a3b753b7a0b571a5b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b052b2a03270a0b5b0a5ba75b052b271a051))).map Grid.toRows)
private def box30328_29_gram412_run0 : Option (Grid 12) := box30328_29_gram412_run0Rows.map Grid.ofRows
private theorem box30328_29_gram412_run0_eq : (box30328_29_gram411_left.bind (run row30328Orientation.signs 32 0x63b882b686728730805282b68253317286a032a0825082308073a8538753a3b753b7b2a032a0b370b073b3a0a3b7b073b3a06370a8b7a3b78753a6726072b3a072a0a3b753b7a0b571a5b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b052b2a03270a0b5b0a5ba75b052b271a051)) = box30328_29_gram412_run0 := by decide +kernel

private def box30328_29_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram412_run0.bind (run row30328Orientation.signs 28 0x63b882b686728730805282b68253317286a032a0825082308073a8538753a3b753b7b2a032a0b370b073b3a0a3b7b073b3a06370a8b7a3b7))).map Grid.toRows)
private def box30328_29_gram412_run32 : Option (Grid 12) := box30328_29_gram412_run32Rows.map Grid.ofRows
private theorem box30328_29_gram412_run32_eq : (box30328_29_gram412_run0.bind (run row30328Orientation.signs 28 0x63b882b686728730805282b68253317286a032a0825082308073a8538753a3b753b7b2a032a0b370b073b3a0a3b7b073b3a06370a8b7a3b7)) = box30328_29_gram412_run32 := by decide +kernel

private theorem box30328_29_gram412_run : box30328_29_gram411_left.bind (run row30328Orientation.signs 60 0x63b882b686728730805282b68253317286a032a0825082308073a8538753a3b753b7b2a032a0b370b073b3a0a3b7b073b3a06370a8b7a3b78753a6726072b3a072a0a3b753b7a0b571a5b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b052b2a03270a0b5b0a5ba75b052b271a051) = box30328_29_gram412_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x63b882b686728730805282b68253317286a032a0825082308073a8538753a3b753b7b2a032a0b370b073b3a0a3b7b073b3a06370a8b7a3b78753a6726072b3a072a0a3b753b7a0b571a5b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b052b2a03270a0b5b0a5ba75b052b271a051 box30328_29_gram412_run0_eq (box30328_29_gram412_run32_eq)

private def box30328_29_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram412_run32 0 0 0 5 (136203488554297) false).map Grid.toRows)
private def box30328_29_gram412_left : Option (Grid 12) := box30328_29_gram412_leftRows.map Grid.ofRows
private theorem box30328_29_gram412_left_eq : splitChild? row30328Orientation.signs box30328_29_gram412_run32 0 0 0 5 (136203488554297) false = box30328_29_gram412_left := by decide +kernel

private def box30328_29_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram412_run32 0 0 0 5 (136203488554297) true).map Grid.toRows)
private def box30328_29_gram412_right : Option (Grid 12) := box30328_29_gram412_rightRows.map Grid.ofRows
private theorem box30328_29_gram412_right_eq : splitChild? row30328Orientation.signs box30328_29_gram412_run32 0 0 0 5 (136203488554297) true = box30328_29_gram412_right := by decide +kernel

private def box30328_29_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram412_left.bind (run row30328Orientation.signs 20 0x76535382637285326532321063b8658782768675876565b031708730652060733172b05280522150))).map Grid.toRows)
private def box30328_29_gram413_run0 : Option (Grid 12) := box30328_29_gram413_run0Rows.map Grid.ofRows
private theorem box30328_29_gram413_run0_eq : (box30328_29_gram412_left.bind (run row30328Orientation.signs 20 0x76535382637285326532321063b8658782768675876565b031708730652060733172b05280522150)) = box30328_29_gram413_run0 := by decide +kernel

private theorem box30328_29_gram413_run : box30328_29_gram412_left.bind (run row30328Orientation.signs 20 0x76535382637285326532321063b8658782768675876565b031708730652060733172b05280522150) = box30328_29_gram413_run0 :=
  box30328_29_gram413_run0_eq

def box30328_29_gram413 : Tree 12 := .close 20 0x76535382637285326532321063b8658782768675876565b031708730652060733172b05280522150
private theorem box30328_29_gram413_checked : box30328_29_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram412_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram413_run (by decide +kernel)

private def box30328_29_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram412_right.bind (run row30328Orientation.signs 16 0x605265878765607365b08730652063b88073607387538653b052805265325310))).map Grid.toRows)
private def box30328_29_gram414_run0 : Option (Grid 12) := box30328_29_gram414_run0Rows.map Grid.ofRows
private theorem box30328_29_gram414_run0_eq : (box30328_29_gram412_right.bind (run row30328Orientation.signs 16 0x605265878765607365b08730652063b88073607387538653b052805265325310)) = box30328_29_gram414_run0 := by decide +kernel

private theorem box30328_29_gram414_run : box30328_29_gram412_right.bind (run row30328Orientation.signs 16 0x605265878765607365b08730652063b88073607387538653b052805265325310) = box30328_29_gram414_run0 :=
  box30328_29_gram414_run0_eq

def box30328_29_gram414 : Tree 12 := .close 16 0x605265878765607365b08730652063b88073607387538653b052805265325310
private theorem box30328_29_gram414_checked : box30328_29_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram412_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram414_run (by decide +kernel)

def box30328_29_gram412 : Tree 12 := .split 60 0x63b882b686728730805282b68253317286a032a0825082308073a8538753a3b753b7b2a032a0b370b073b3a0a3b7b073b3a06370a8b7a3b78753a6726072b3a072a0a3b753b7a0b571a5b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0a0b5b052b2a03270a0b5b0a5ba75b052b271a051 0 5 (136203488554297) box30328_29_gram413 box30328_29_gram414
private theorem box30328_29_gram412_checked : box30328_29_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram411_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram412_run box30328_29_gram412_left_eq box30328_29_gram412_right_eq box30328_29_gram413_checked box30328_29_gram414_checked

private def box30328_29_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram411_right.bind (run row30328Orientation.signs 32 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a05310721053b7a0b7b0a7a2b572b571a5b275a175a3723172b052a051a1b0b3a0b2a032707210a0b765a7b3a7b0a771a5ba75a372a172b052b271a05172a03270))).map Grid.toRows)
private def box30328_29_gram415_run0 : Option (Grid 12) := box30328_29_gram415_run0Rows.map Grid.ofRows
private theorem box30328_29_gram415_run0_eq : (box30328_29_gram411_right.bind (run row30328Orientation.signs 32 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a05310721053b7a0b7b0a7a2b572b571a5b275a175a3723172b052a051a1b0b3a0b2a032707210a0b765a7b3a7b0a771a5ba75a372a172b052b271a05172a03270)) = box30328_29_gram415_run0 := by decide +kernel

private def box30328_29_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram415_run0.bind (run row30328Orientation.signs 32 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a0))).map Grid.toRows)
private def box30328_29_gram415_run32 : Option (Grid 12) := box30328_29_gram415_run32Rows.map Grid.ofRows
private theorem box30328_29_gram415_run32_eq : (box30328_29_gram415_run0.bind (run row30328Orientation.signs 32 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a0)) = box30328_29_gram415_run32 := by decide +kernel

private def box30328_29_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram415_run32.bind (run row30328Orientation.signs 9 0x76535362653263b8658386536572637265b0))).map Grid.toRows)
private def box30328_29_gram415_run64 : Option (Grid 12) := box30328_29_gram415_run64Rows.map Grid.ofRows
private theorem box30328_29_gram415_run64_eq : (box30328_29_gram415_run32.bind (run row30328Orientation.signs 9 0x76535362653263b8658386536572637265b0)) = box30328_29_gram415_run64 := by decide +kernel

private theorem box30328_29_gram415_run : box30328_29_gram411_right.bind (run row30328Orientation.signs 73 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a05310721053b7a0b7b0a7a2b572b571a5b275a175a3723172b052a051a1b0b3a0b2a032707210a0b765a7b3a7b0a771a5ba75a372a172b052b271a05172a03270) = box30328_29_gram415_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a05310721053b7a0b7b0a7a2b572b571a5b275a175a3723172b052a051a1b0b3a0b2a032707210a0b765a7b3a7b0a771a5ba75a372a172b052b271a05172a03270 box30328_29_gram415_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a0 box30328_29_gram415_run32_eq (box30328_29_gram415_run64_eq))

def box30328_29_gram415 : Tree 12 := .close 73 0x76535362653263b8658386536572637265b086a05310321063b853b78673b0738073a853875363a2a672a372b3a072a032a0637031705310a8b7a3b753b7a0b7a2b5b275875331726072b052a051b3a032a05310721053b7a0b7b0a7a2b572b571a5b275a175a3723172b052a051a1b0b3a0b2a032707210a0b765a7b3a7b0a771a5ba75a372a172b052b271a05172a03270
private theorem box30328_29_gram415_checked : box30328_29_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram411_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram415_run (by decide +kernel)

def box30328_29_gram411 : Tree 12 := .split 41 0x71a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a05172a071a5a172a07272a071a5a172a07271a5a172712031202150 5 7 (-159402334219390) box30328_29_gram412 box30328_29_gram415
private theorem box30328_29_gram411_checked : box30328_29_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram409_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram411_run box30328_29_gram411_left_eq box30328_29_gram411_right_eq box30328_29_gram412_checked box30328_29_gram415_checked

def box30328_29_gram409 : Tree 12 := .split 8 0x72a0a07272a6a073a672637232707230 0 5 (130578416770589) box30328_29_gram410 box30328_29_gram411
private theorem box30328_29_gram409_checked : box30328_29_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram403_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram409_run box30328_29_gram409_left_eq box30328_29_gram409_right_eq box30328_29_gram410_checked box30328_29_gram411_checked

def box30328_29_gram403 : Tree 12 := .split 6 0x72a0a0b571a5b052a1b5ba75 0 7 (108078129635756) box30328_29_gram404 box30328_29_gram409
private theorem box30328_29_gram403_checked : box30328_29_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram402_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram403_run box30328_29_gram403_left_eq box30328_29_gram403_right_eq box30328_29_gram404_checked box30328_29_gram409_checked

private def box30328_29_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram402_right.bind (run row30328Orientation.signs 19 0xa0b7b052b2a6a67272a072b5a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a672a0b5ba75))).map Grid.toRows)
private def box30328_29_gram416_run0 : Option (Grid 12) := box30328_29_gram416_run0Rows.map Grid.ofRows
private theorem box30328_29_gram416_run0_eq : (box30328_29_gram402_right.bind (run row30328Orientation.signs 19 0xa0b7b052b2a6a67272a072b5a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a672a0b5ba75)) = box30328_29_gram416_run0 := by decide +kernel

private theorem box30328_29_gram416_run : box30328_29_gram402_right.bind (run row30328Orientation.signs 19 0xa0b7b052b2a6a67272a072b5a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a672a0b5ba75) = box30328_29_gram416_run0 :=
  box30328_29_gram416_run0_eq

private def box30328_29_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram416_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram416_left : Option (Grid 12) := box30328_29_gram416_leftRows.map Grid.ofRows
private theorem box30328_29_gram416_left_eq : splitChild? row30328Orientation.signs box30328_29_gram416_run0 0 0 0 7 (108078129635756) false = box30328_29_gram416_left := by decide +kernel

private def box30328_29_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram416_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram416_right : Option (Grid 12) := box30328_29_gram416_rightRows.map Grid.ofRows
private theorem box30328_29_gram416_right_eq : splitChild? row30328Orientation.signs box30328_29_gram416_run0 0 0 0 7 (108078129635756) true = box30328_29_gram416_right := by decide +kernel

private def box30328_29_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram416_left.bind (run row30328Orientation.signs 14 0xb0a5ba75b07575b0a0b7b0a7b052a051a120b210a0b7b0a7a051a120))).map Grid.toRows)
private def box30328_29_gram417_run0 : Option (Grid 12) := box30328_29_gram417_run0Rows.map Grid.ofRows
private theorem box30328_29_gram417_run0_eq : (box30328_29_gram416_left.bind (run row30328Orientation.signs 14 0xb0a5ba75b07575b0a0b7b0a7b052a051a120b210a0b7b0a7a051a120)) = box30328_29_gram417_run0 := by decide +kernel

private theorem box30328_29_gram417_run : box30328_29_gram416_left.bind (run row30328Orientation.signs 14 0xb0a5ba75b07575b0a0b7b0a7b052a051a120b210a0b7b0a7a051a120) = box30328_29_gram417_run0 :=
  box30328_29_gram417_run0_eq

def box30328_29_gram417 : Tree 12 := .close 14 0xb0a5ba75b07575b0a0b7b0a7b052a051a120b210a0b7b0a7a051a120
private theorem box30328_29_gram417_checked : box30328_29_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram416_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram417_run (by decide +kernel)

private def box30328_29_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram416_right.bind (run row30328Orientation.signs 9 0xb2a671a5a1b77120b3a7a672637232707230))).map Grid.toRows)
private def box30328_29_gram418_run0 : Option (Grid 12) := box30328_29_gram418_run0Rows.map Grid.ofRows
private theorem box30328_29_gram418_run0_eq : (box30328_29_gram416_right.bind (run row30328Orientation.signs 9 0xb2a671a5a1b77120b3a7a672637232707230)) = box30328_29_gram418_run0 := by decide +kernel

private theorem box30328_29_gram418_run : box30328_29_gram416_right.bind (run row30328Orientation.signs 9 0xb2a671a5a1b77120b3a7a672637232707230) = box30328_29_gram418_run0 :=
  box30328_29_gram418_run0_eq

private def box30328_29_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram418_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram418_left : Option (Grid 12) := box30328_29_gram418_leftRows.map Grid.ofRows
private theorem box30328_29_gram418_left_eq : splitChild? row30328Orientation.signs box30328_29_gram418_run0 0 0 0 5 (130578416770589) false = box30328_29_gram418_left := by decide +kernel

private def box30328_29_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram418_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram418_right : Option (Grid 12) := box30328_29_gram418_rightRows.map Grid.ofRows
private theorem box30328_29_gram418_right_eq : splitChild? row30328Orientation.signs box30328_29_gram418_run0 0 0 0 5 (130578416770589) true = box30328_29_gram418_right := by decide +kernel

private def box30328_29_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram418_left.bind (run row30328Orientation.signs 4 0x5170715071202150))).map Grid.toRows)
private def box30328_29_gram419_run0 : Option (Grid 12) := box30328_29_gram419_run0Rows.map Grid.ofRows
private theorem box30328_29_gram419_run0_eq : (box30328_29_gram418_left.bind (run row30328Orientation.signs 4 0x5170715071202150)) = box30328_29_gram419_run0 := by decide +kernel

private theorem box30328_29_gram419_run : box30328_29_gram418_left.bind (run row30328Orientation.signs 4 0x5170715071202150) = box30328_29_gram419_run0 :=
  box30328_29_gram419_run0_eq

def box30328_29_gram419 : Tree 12 := .close 4 0x5170715071202150
private theorem box30328_29_gram419_checked : box30328_29_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram418_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram419_run (by decide +kernel)

private def box30328_29_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram418_right.bind (run row30328Orientation.signs 32 0x7653538265328230321063b853b782b680738653657272a0b37063703170b310531063b853b7a2b5b1a58675b275a1758765657231726072b052b3a072a032a0a370a0b7b0a7a2b572b571a5b275b052a051a120b2107210a0b7b0a7b1a571a5a172b052a051a12071203120b2107210a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_29_gram420_run0 : Option (Grid 12) := box30328_29_gram420_run0Rows.map Grid.ofRows
private theorem box30328_29_gram420_run0_eq : (box30328_29_gram418_right.bind (run row30328Orientation.signs 32 0x7653538265328230321063b853b782b680738653657272a0b37063703170b310531063b853b7a2b5b1a58675b275a1758765657231726072b052b3a072a032a0a370a0b7b0a7a2b572b571a5b275b052a051a120b2107210a0b7b0a7b1a571a5a172b052a051a12071203120b2107210a0b7b0a7b052a0512150)) = box30328_29_gram420_run0 := by decide +kernel

private def box30328_29_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram420_run0.bind (run row30328Orientation.signs 29 0x7653538265328230321063b853b782b680738653657272a0b37063703170b310531063b853b7a2b5b1a58675b275a1758765657231726072b052))).map Grid.toRows)
private def box30328_29_gram420_run32 : Option (Grid 12) := box30328_29_gram420_run32Rows.map Grid.ofRows
private theorem box30328_29_gram420_run32_eq : (box30328_29_gram420_run0.bind (run row30328Orientation.signs 29 0x7653538265328230321063b853b782b680738653657272a0b37063703170b310531063b853b7a2b5b1a58675b275a1758765657231726072b052)) = box30328_29_gram420_run32 := by decide +kernel

private theorem box30328_29_gram420_run : box30328_29_gram418_right.bind (run row30328Orientation.signs 61 0x7653538265328230321063b853b782b680738653657272a0b37063703170b310531063b853b7a2b5b1a58675b275a1758765657231726072b052b3a072a032a0a370a0b7b0a7a2b572b571a5b275b052a051a120b2107210a0b7b0a7b1a571a5a172b052a051a12071203120b2107210a0b7b0a7b052a0512150) = box30328_29_gram420_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x7653538265328230321063b853b782b680738653657272a0b37063703170b310531063b853b7a2b5b1a58675b275a1758765657231726072b052b3a072a032a0a370a0b7b0a7a2b572b571a5b275b052a051a120b2107210a0b7b0a7b1a571a5a172b052a051a12071203120b2107210a0b7b0a7b052a0512150 box30328_29_gram420_run0_eq (box30328_29_gram420_run32_eq)

def box30328_29_gram420 : Tree 12 := .close 61 0x7653538265328230321063b853b782b680738653657272a0b37063703170b310531063b853b7a2b5b1a58675b275a1758765657231726072b052b3a072a032a0a370a0b7b0a7a2b572b571a5b275b052a051a120b2107210a0b7b0a7b1a571a5a172b052a051a12071203120b2107210a0b7b0a7b052a0512150
private theorem box30328_29_gram420_checked : box30328_29_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram418_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram420_run (by decide +kernel)

def box30328_29_gram418 : Tree 12 := .split 9 0xb2a671a5a1b77120b3a7a672637232707230 0 5 (130578416770589) box30328_29_gram419 box30328_29_gram420
private theorem box30328_29_gram418_checked : box30328_29_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram416_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram418_run box30328_29_gram418_left_eq box30328_29_gram418_right_eq box30328_29_gram419_checked box30328_29_gram420_checked

def box30328_29_gram416 : Tree 12 := .split 19 0xa0b7b052b2a6a67272a072b5a051a120a0b7b052b2a6a67272a0a0b7b052b2a6a672a0b5ba75 0 7 (108078129635756) box30328_29_gram417 box30328_29_gram418
private theorem box30328_29_gram416_checked : box30328_29_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram402_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram416_run box30328_29_gram416_left_eq box30328_29_gram416_right_eq box30328_29_gram417_checked box30328_29_gram418_checked

def box30328_29_gram402 : Tree 12 := .split 1 0x2150 5 7 (-149416916714766) box30328_29_gram403 box30328_29_gram416
theorem box30328_29_gram402_checked : box30328_29_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram401_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram402_run box30328_29_gram402_left_eq box30328_29_gram402_right_eq box30328_29_gram403_checked box30328_29_gram416_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
