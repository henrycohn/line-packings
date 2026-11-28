module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram19_right.bind (run row18909Orientation.signs 6 0x905191747491917493519531))).map Grid.toRows)
private def box18909_2_gram63_run0 : Option (Grid 12) := box18909_2_gram63_run0Rows.map Grid.ofRows
private theorem box18909_2_gram63_run0_eq : (box18909_2_gram19_right.bind (run row18909Orientation.signs 6 0x905191747491917493519531)) = box18909_2_gram63_run0 := by decide +kernel

private theorem box18909_2_gram63_run : box18909_2_gram19_right.bind (run row18909Orientation.signs 6 0x905191747491917493519531) = box18909_2_gram63_run0 :=
  box18909_2_gram63_run0_eq

private def box18909_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram63_run0 0 0 5 9 (11725309632941) false).map Grid.toRows)
private def box18909_2_gram63_left : Option (Grid 12) := box18909_2_gram63_leftRows.map Grid.ofRows
private theorem box18909_2_gram63_left_eq : splitChild? row18909Orientation.signs box18909_2_gram63_run0 0 0 5 9 (11725309632941) false = box18909_2_gram63_left := by decide +kernel

private def box18909_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram63_run0 0 0 5 9 (11725309632941) true).map Grid.toRows)
private def box18909_2_gram63_right : Option (Grid 12) := box18909_2_gram63_rightRows.map Grid.ofRows
private theorem box18909_2_gram63_right_eq : splitChild? row18909Orientation.signs box18909_2_gram63_run0 0 0 5 9 (11725309632941) true = box18909_2_gram63_right := by decide +kernel

private def box18909_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram63_left.bind (run row18909Orientation.signs 32 0x619464936193915353626352639132106594619464939153215363925491539163902130321043959253915321536092549153919031321092539153215353919351))).map Grid.toRows)
private def box18909_2_gram64_run0 : Option (Grid 12) := box18909_2_gram64_run0Rows.map Grid.ofRows
private theorem box18909_2_gram64_run0_eq : (box18909_2_gram63_left.bind (run row18909Orientation.signs 32 0x619464936193915353626352639132106594619464939153215363925491539163902130321043959253915321536092549153919031321092539153215353919351)) = box18909_2_gram64_run0 := by decide +kernel

private def box18909_2_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram64_run0.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
private def box18909_2_gram64_run32 : Option (Grid 12) := box18909_2_gram64_run32Rows.map Grid.ofRows
private theorem box18909_2_gram64_run32_eq : (box18909_2_gram64_run0.bind (run row18909Orientation.signs 1 0x6194)) = box18909_2_gram64_run32 := by decide +kernel

private theorem box18909_2_gram64_run : box18909_2_gram63_left.bind (run row18909Orientation.signs 33 0x619464936193915353626352639132106594619464939153215363925491539163902130321043959253915321536092549153919031321092539153215353919351) = box18909_2_gram64_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x619464936193915353626352639132106594619464939153215363925491539163902130321043959253915321536092549153919031321092539153215353919351 box18909_2_gram64_run0_eq (box18909_2_gram64_run32_eq)

def box18909_2_gram64 : Tree 12 := .close 33 0x619464936193915353626352639132106594619464939153215363925491539163902130321043959253915321536092549153919031321092539153215353919351
private theorem box18909_2_gram64_checked : box18909_2_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram64_run (by decide +kernel)

private theorem box18909_2_gram65_run : box18909_2_gram63_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram63_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram63_right

private def box18909_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram63_right 0 0 3 9 (-48206867141079) false).map Grid.toRows)
private def box18909_2_gram65_left : Option (Grid 12) := box18909_2_gram65_leftRows.map Grid.ofRows
private theorem box18909_2_gram65_left_eq : splitChild? row18909Orientation.signs box18909_2_gram63_right 0 0 3 9 (-48206867141079) false = box18909_2_gram65_left := by decide +kernel

private def box18909_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram63_right 0 0 3 9 (-48206867141079) true).map Grid.toRows)
private def box18909_2_gram65_right : Option (Grid 12) := box18909_2_gram65_rightRows.map Grid.ofRows
private theorem box18909_2_gram65_right_eq : splitChild? row18909Orientation.signs box18909_2_gram63_right 0 0 3 9 (-48206867141079) true = box18909_2_gram65_right := by decide +kernel

private def box18909_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram65_left.bind (run row18909Orientation.signs 4 0x9253503153919153))).map Grid.toRows)
private def box18909_2_gram66_run0 : Option (Grid 12) := box18909_2_gram66_run0Rows.map Grid.ofRows
private theorem box18909_2_gram66_run0_eq : (box18909_2_gram65_left.bind (run row18909Orientation.signs 4 0x9253503153919153)) = box18909_2_gram66_run0 := by decide +kernel

private theorem box18909_2_gram66_run : box18909_2_gram65_left.bind (run row18909Orientation.signs 4 0x9253503153919153) = box18909_2_gram66_run0 :=
  box18909_2_gram66_run0_eq

private def box18909_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram66_run0 0 0 1 9 (102691376703889) false).map Grid.toRows)
private def box18909_2_gram66_left : Option (Grid 12) := box18909_2_gram66_leftRows.map Grid.ofRows
private theorem box18909_2_gram66_left_eq : splitChild? row18909Orientation.signs box18909_2_gram66_run0 0 0 1 9 (102691376703889) false = box18909_2_gram66_left := by decide +kernel

private def box18909_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram66_run0 0 0 1 9 (102691376703889) true).map Grid.toRows)
private def box18909_2_gram66_right : Option (Grid 12) := box18909_2_gram66_rightRows.map Grid.ofRows
private theorem box18909_2_gram66_right_eq : splitChild? row18909Orientation.signs box18909_2_gram66_run0 0 0 1 9 (102691376703889) true = box18909_2_gram66_right := by decide +kernel

private def box18909_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram66_left.bind (run row18909Orientation.signs 22 0x6152653265916391213032106194649361932153639243516390321043959253215360925491539190519031))).map Grid.toRows)
private def box18909_2_gram67_run0 : Option (Grid 12) := box18909_2_gram67_run0Rows.map Grid.ofRows
private theorem box18909_2_gram67_run0_eq : (box18909_2_gram66_left.bind (run row18909Orientation.signs 22 0x6152653265916391213032106194649361932153639243516390321043959253215360925491539190519031)) = box18909_2_gram67_run0 := by decide +kernel

private theorem box18909_2_gram67_run : box18909_2_gram66_left.bind (run row18909Orientation.signs 22 0x6152653265916391213032106194649361932153639243516390321043959253215360925491539190519031) = box18909_2_gram67_run0 :=
  box18909_2_gram67_run0_eq

def box18909_2_gram67 : Tree 12 := .close 22 0x6152653265916391213032106194649361932153639243516390321043959253215360925491539190519031
private theorem box18909_2_gram67_checked : box18909_2_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram66_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram67_run (by decide +kernel)

private def box18909_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram66_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_2_gram68_run0 : Option (Grid 12) := box18909_2_gram68_run0Rows.map Grid.ofRows
private theorem box18909_2_gram68_run0_eq : (box18909_2_gram66_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_2_gram68_run0 := by decide +kernel

private theorem box18909_2_gram68_run : box18909_2_gram66_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_2_gram68_run0 :=
  box18909_2_gram68_run0_eq

def box18909_2_gram68 : Tree 12 := .close 1 0x9531
private theorem box18909_2_gram68_checked : box18909_2_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram68_run (by decide +kernel)

def box18909_2_gram66 : Tree 12 := .split 4 0x9253503153919153 1 9 (102691376703889) box18909_2_gram67 box18909_2_gram68
private theorem box18909_2_gram66_checked : box18909_2_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram66_run box18909_2_gram66_left_eq box18909_2_gram66_right_eq box18909_2_gram67_checked box18909_2_gram68_checked

private def box18909_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram65_right.bind (run row18909Orientation.signs 3 0x439592535491))).map Grid.toRows)
private def box18909_2_gram69_run0 : Option (Grid 12) := box18909_2_gram69_run0Rows.map Grid.ofRows
private theorem box18909_2_gram69_run0_eq : (box18909_2_gram65_right.bind (run row18909Orientation.signs 3 0x439592535491)) = box18909_2_gram69_run0 := by decide +kernel

private theorem box18909_2_gram69_run : box18909_2_gram65_right.bind (run row18909Orientation.signs 3 0x439592535491) = box18909_2_gram69_run0 :=
  box18909_2_gram69_run0_eq

private def box18909_2_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram69_run0 0 0 1 9 (108198837089423) false).map Grid.toRows)
private def box18909_2_gram69_left : Option (Grid 12) := box18909_2_gram69_leftRows.map Grid.ofRows
private theorem box18909_2_gram69_left_eq : splitChild? row18909Orientation.signs box18909_2_gram69_run0 0 0 1 9 (108198837089423) false = box18909_2_gram69_left := by decide +kernel

private def box18909_2_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram69_run0 0 0 1 9 (108198837089423) true).map Grid.toRows)
private def box18909_2_gram69_right : Option (Grid 12) := box18909_2_gram69_rightRows.map Grid.ofRows
private theorem box18909_2_gram69_right_eq : splitChild? row18909Orientation.signs box18909_2_gram69_run0 0 0 1 9 (108198837089423) true = box18909_2_gram69_right := by decide +kernel

private def box18909_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram69_left.bind (run row18909Orientation.signs 29 0x32103296219661946493619392636352659163919261619465936493619363929263639132106194649321536392639092536092539143919031))).map Grid.toRows)
private def box18909_2_gram70_run0 : Option (Grid 12) := box18909_2_gram70_run0Rows.map Grid.ofRows
private theorem box18909_2_gram70_run0_eq : (box18909_2_gram69_left.bind (run row18909Orientation.signs 29 0x32103296219661946493619392636352659163919261619465936493619363929263639132106194649321536392639092536092539143919031)) = box18909_2_gram70_run0 := by decide +kernel

private theorem box18909_2_gram70_run : box18909_2_gram69_left.bind (run row18909Orientation.signs 29 0x32103296219661946493619392636352659163919261619465936493619363929263639132106194649321536392639092536092539143919031) = box18909_2_gram70_run0 :=
  box18909_2_gram70_run0_eq

def box18909_2_gram70 : Tree 12 := .close 29 0x32103296219661946493619392636352659163919261619465936493619363929263639132106194649321536392639092536092539143919031
private theorem box18909_2_gram70_checked : box18909_2_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram69_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram70_run (by decide +kernel)

private def box18909_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram69_right.bind (run row18909Orientation.signs 32 0x4321213032104296219643956194917464936193925363925491539143714231639021303210749543957194917490549253215360927591749154915391935195319031))).map Grid.toRows)
private def box18909_2_gram71_run0 : Option (Grid 12) := box18909_2_gram71_run0Rows.map Grid.ofRows
private theorem box18909_2_gram71_run0_eq : (box18909_2_gram69_right.bind (run row18909Orientation.signs 32 0x4321213032104296219643956194917464936193925363925491539143714231639021303210749543957194917490549253215360927591749154915391935195319031)) = box18909_2_gram71_run0 := by decide +kernel

private def box18909_2_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram71_run0.bind (run row18909Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box18909_2_gram71_run32 : Option (Grid 12) := box18909_2_gram71_run32Rows.map Grid.ofRows
private theorem box18909_2_gram71_run32_eq : (box18909_2_gram71_run0.bind (run row18909Orientation.signs 2 0x43212130)) = box18909_2_gram71_run32 := by decide +kernel

private theorem box18909_2_gram71_run : box18909_2_gram69_right.bind (run row18909Orientation.signs 34 0x4321213032104296219643956194917464936193925363925491539143714231639021303210749543957194917490549253215360927591749154915391935195319031) = box18909_2_gram71_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x4321213032104296219643956194917464936193925363925491539143714231639021303210749543957194917490549253215360927591749154915391935195319031 box18909_2_gram71_run0_eq (box18909_2_gram71_run32_eq)

def box18909_2_gram71 : Tree 12 := .close 34 0x4321213032104296219643956194917464936193925363925491539143714231639021303210749543957194917490549253215360927591749154915391935195319031
private theorem box18909_2_gram71_checked : box18909_2_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram69_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram71_run (by decide +kernel)

def box18909_2_gram69 : Tree 12 := .split 3 0x439592535491 1 9 (108198837089423) box18909_2_gram70 box18909_2_gram71
private theorem box18909_2_gram69_checked : box18909_2_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram65_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram69_run box18909_2_gram69_left_eq box18909_2_gram69_right_eq box18909_2_gram70_checked box18909_2_gram71_checked

def box18909_2_gram65 : Tree 12 := .split 0 0x0 3 9 (-48206867141079) box18909_2_gram66 box18909_2_gram69
private theorem box18909_2_gram65_checked : box18909_2_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram65_run box18909_2_gram65_left_eq box18909_2_gram65_right_eq box18909_2_gram66_checked box18909_2_gram69_checked

def box18909_2_gram63 : Tree 12 := .split 6 0x905191747491917493519531 5 9 (11725309632941) box18909_2_gram64 box18909_2_gram65
theorem box18909_2_gram63_checked : box18909_2_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram63_run box18909_2_gram63_left_eq box18909_2_gram63_right_eq box18909_2_gram64_checked box18909_2_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
