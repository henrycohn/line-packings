module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_18_gram316_run : box12112_18_gram294_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram294_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram294_right

private def box12112_18_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram294_right 0 0 3 6 (-54697365799326) false).map Grid.toRows)
private def box12112_18_gram316_left : Option (Grid 12) := box12112_18_gram316_leftRows.map Grid.ofRows
private theorem box12112_18_gram316_left_eq : splitChild? row12112Orientation.signs box12112_18_gram294_right 0 0 3 6 (-54697365799326) false = box12112_18_gram316_left := by decide +kernel

private def box12112_18_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram294_right 0 0 3 6 (-54697365799326) true).map Grid.toRows)
private def box12112_18_gram316_right : Option (Grid 12) := box12112_18_gram316_rightRows.map Grid.ofRows
private theorem box12112_18_gram316_right_eq : splitChild? row12112Orientation.signs box12112_18_gram294_right 0 0 3 6 (-54697365799326) true = box12112_18_gram316_right := by decide +kernel

private def box12112_18_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram316_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_18_gram317_run0 : Option (Grid 12) := box12112_18_gram317_run0Rows.map Grid.ofRows
private theorem box12112_18_gram317_run0_eq : (box12112_18_gram316_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_18_gram317_run0 := by decide +kernel

private theorem box12112_18_gram317_run : box12112_18_gram316_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_18_gram317_run0 :=
  box12112_18_gram317_run0_eq

private def box12112_18_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram317_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram317_left : Option (Grid 12) := box12112_18_gram317_leftRows.map Grid.ofRows
private theorem box12112_18_gram317_left_eq : splitChild? row12112Orientation.signs box12112_18_gram317_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram317_left := by decide +kernel

private def box12112_18_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram317_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram317_right : Option (Grid 12) := box12112_18_gram317_rightRows.map Grid.ofRows
private theorem box12112_18_gram317_right_eq : splitChild? row12112Orientation.signs box12112_18_gram317_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram317_right := by decide +kernel

private def box12112_18_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram317_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_18_gram318_run0 : Option (Grid 12) := box12112_18_gram318_run0Rows.map Grid.ofRows
private theorem box12112_18_gram318_run0_eq : (box12112_18_gram317_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_18_gram318_run0 := by decide +kernel

private theorem box12112_18_gram318_run : box12112_18_gram317_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_18_gram318_run0 :=
  box12112_18_gram318_run0_eq

private def box12112_18_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram318_run0 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram318_left : Option (Grid 12) := box12112_18_gram318_leftRows.map Grid.ofRows
private theorem box12112_18_gram318_left_eq : splitChild? row12112Orientation.signs box12112_18_gram318_run0 0 0 2 3 (71772893514652) false = box12112_18_gram318_left := by decide +kernel

private def box12112_18_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram318_run0 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram318_right : Option (Grid 12) := box12112_18_gram318_rightRows.map Grid.ofRows
private theorem box12112_18_gram318_right_eq : splitChild? row12112Orientation.signs box12112_18_gram318_run0 0 0 2 3 (71772893514652) true = box12112_18_gram318_right := by decide +kernel

private def box12112_18_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram318_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130))).map Grid.toRows)
private def box12112_18_gram319_run0 : Option (Grid 12) := box12112_18_gram319_run0Rows.map Grid.ofRows
private theorem box12112_18_gram319_run0_eq : (box12112_18_gram318_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130)) = box12112_18_gram319_run0 := by decide +kernel

private theorem box12112_18_gram319_run : box12112_18_gram318_left.bind (run row12112Orientation.signs 7 0x9562927165327132728353822130) = box12112_18_gram319_run0 :=
  box12112_18_gram319_run0_eq

private def box12112_18_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram319_run0 0 0 3 6 (-66606224438131) false).map Grid.toRows)
private def box12112_18_gram319_left : Option (Grid 12) := box12112_18_gram319_leftRows.map Grid.ofRows
private theorem box12112_18_gram319_left_eq : splitChild? row12112Orientation.signs box12112_18_gram319_run0 0 0 3 6 (-66606224438131) false = box12112_18_gram319_left := by decide +kernel

private def box12112_18_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram319_run0 0 0 3 6 (-66606224438131) true).map Grid.toRows)
private def box12112_18_gram319_right : Option (Grid 12) := box12112_18_gram319_rightRows.map Grid.ofRows
private theorem box12112_18_gram319_right_eq : splitChild? row12112Orientation.signs box12112_18_gram319_run0 0 0 3 6 (-66606224438131) true = box12112_18_gram319_right := by decide +kernel

private def box12112_18_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram319_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_18_gram320_run0 : Option (Grid 12) := box12112_18_gram320_run0Rows.map Grid.ofRows
private theorem box12112_18_gram320_run0_eq : (box12112_18_gram319_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_18_gram320_run0 := by decide +kernel

private theorem box12112_18_gram320_run : box12112_18_gram319_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_18_gram320_run0 :=
  box12112_18_gram320_run0_eq

def box12112_18_gram320 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_18_gram320_checked : box12112_18_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram319_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram320_run (by decide +kernel)

private def box12112_18_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram319_right.bind (run row12112Orientation.signs 13 0x9685958265829562865286326598829692858673956393626532))).map Grid.toRows)
private def box12112_18_gram321_run0 : Option (Grid 12) := box12112_18_gram321_run0Rows.map Grid.ofRows
private theorem box12112_18_gram321_run0_eq : (box12112_18_gram319_right.bind (run row12112Orientation.signs 13 0x9685958265829562865286326598829692858673956393626532)) = box12112_18_gram321_run0 := by decide +kernel

private theorem box12112_18_gram321_run : box12112_18_gram319_right.bind (run row12112Orientation.signs 13 0x9685958265829562865286326598829692858673956393626532) = box12112_18_gram321_run0 :=
  box12112_18_gram321_run0_eq

def box12112_18_gram321 : Tree 12 := .close 13 0x9685958265829562865286326598829692858673956393626532
private theorem box12112_18_gram321_checked : box12112_18_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram319_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram321_run (by decide +kernel)

def box12112_18_gram319 : Tree 12 := .split 7 0x9562927165327132728353822130 3 6 (-66606224438131) box12112_18_gram320 box12112_18_gram321
private theorem box12112_18_gram319_checked : box12112_18_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram318_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram319_run box12112_18_gram319_left_eq box12112_18_gram319_right_eq box12112_18_gram320_checked box12112_18_gram321_checked

private def box12112_18_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram318_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_18_gram322_run0 : Option (Grid 12) := box12112_18_gram322_run0Rows.map Grid.ofRows
private theorem box12112_18_gram322_run0_eq : (box12112_18_gram318_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_18_gram322_run0 := by decide +kernel

private theorem box12112_18_gram322_run : box12112_18_gram318_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_18_gram322_run0 :=
  box12112_18_gram322_run0_eq

def box12112_18_gram322 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_18_gram322_checked : box12112_18_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram322_run (by decide +kernel)

def box12112_18_gram318 : Tree 12 := .split 2 0x72838632 2 3 (71772893514652) box12112_18_gram319 box12112_18_gram322
private theorem box12112_18_gram318_checked : box12112_18_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram318_run box12112_18_gram318_left_eq box12112_18_gram318_right_eq box12112_18_gram319_checked box12112_18_gram322_checked

private def box12112_18_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram317_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_18_gram323_run0 : Option (Grid 12) := box12112_18_gram323_run0Rows.map Grid.ofRows
private theorem box12112_18_gram323_run0_eq : (box12112_18_gram317_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_18_gram323_run0 := by decide +kernel

private theorem box12112_18_gram323_run : box12112_18_gram317_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_18_gram323_run0 :=
  box12112_18_gram323_run0_eq

private def box12112_18_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram323_run0 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram323_left : Option (Grid 12) := box12112_18_gram323_leftRows.map Grid.ofRows
private theorem box12112_18_gram323_left_eq : splitChild? row12112Orientation.signs box12112_18_gram323_run0 0 0 2 3 (71772893514652) false = box12112_18_gram323_left := by decide +kernel

private def box12112_18_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram323_run0 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram323_right : Option (Grid 12) := box12112_18_gram323_rightRows.map Grid.ofRows
private theorem box12112_18_gram323_right_eq : splitChild? row12112Orientation.signs box12112_18_gram323_run0 0 0 2 3 (71772893514652) true = box12112_18_gram323_right := by decide +kernel

private def box12112_18_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram323_left.bind (run row12112Orientation.signs 13 0x9562928393625132421092839362516286526532613292712130))).map Grid.toRows)
private def box12112_18_gram324_run0 : Option (Grid 12) := box12112_18_gram324_run0Rows.map Grid.ofRows
private theorem box12112_18_gram324_run0_eq : (box12112_18_gram323_left.bind (run row12112Orientation.signs 13 0x9562928393625132421092839362516286526532613292712130)) = box12112_18_gram324_run0 := by decide +kernel

private theorem box12112_18_gram324_run : box12112_18_gram323_left.bind (run row12112Orientation.signs 13 0x9562928393625132421092839362516286526532613292712130) = box12112_18_gram324_run0 :=
  box12112_18_gram324_run0_eq

private def box12112_18_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram324_run0 0 0 3 6 (-66606224438131) false).map Grid.toRows)
private def box12112_18_gram324_left : Option (Grid 12) := box12112_18_gram324_leftRows.map Grid.ofRows
private theorem box12112_18_gram324_left_eq : splitChild? row12112Orientation.signs box12112_18_gram324_run0 0 0 3 6 (-66606224438131) false = box12112_18_gram324_left := by decide +kernel

private def box12112_18_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram324_run0 0 0 3 6 (-66606224438131) true).map Grid.toRows)
private def box12112_18_gram324_right : Option (Grid 12) := box12112_18_gram324_rightRows.map Grid.ofRows
private theorem box12112_18_gram324_right_eq : splitChild? row12112Orientation.signs box12112_18_gram324_run0 0 0 3 6 (-66606224438131) true = box12112_18_gram324_right := by decide +kernel

private def box12112_18_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram324_left.bind (run row12112Orientation.signs 32 0x82969276928576839563869295829362863282967296928686928632653265985398829692867683728395638692958253829362863282969286926386326532))).map Grid.toRows)
private def box12112_18_gram325_run0 : Option (Grid 12) := box12112_18_gram325_run0Rows.map Grid.ofRows
private theorem box12112_18_gram325_run0_eq : (box12112_18_gram324_left.bind (run row12112Orientation.signs 32 0x82969276928576839563869295829362863282967296928686928632653265985398829692867683728395638692958253829362863282969286926386326532)) = box12112_18_gram325_run0 := by decide +kernel

private theorem box12112_18_gram325_run : box12112_18_gram324_left.bind (run row12112Orientation.signs 32 0x82969276928576839563869295829362863282967296928686928632653265985398829692867683728395638692958253829362863282969286926386326532) = box12112_18_gram325_run0 :=
  box12112_18_gram325_run0_eq

def box12112_18_gram325 : Tree 12 := .close 32 0x82969276928576839563869295829362863282967296928686928632653265985398829692867683728395638692958253829362863282969286926386326532
private theorem box12112_18_gram325_checked : box12112_18_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram325_run (by decide +kernel)

private def box12112_18_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram324_right.bind (run row12112Orientation.signs 2 0x92639362))).map Grid.toRows)
private def box12112_18_gram326_run0 : Option (Grid 12) := box12112_18_gram326_run0Rows.map Grid.ofRows
private theorem box12112_18_gram326_run0_eq : (box12112_18_gram324_right.bind (run row12112Orientation.signs 2 0x92639362)) = box12112_18_gram326_run0 := by decide +kernel

private theorem box12112_18_gram326_run : box12112_18_gram324_right.bind (run row12112Orientation.signs 2 0x92639362) = box12112_18_gram326_run0 :=
  box12112_18_gram326_run0_eq

private def box12112_18_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram326_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram326_left : Option (Grid 12) := box12112_18_gram326_leftRows.map Grid.ofRows
private theorem box12112_18_gram326_left_eq : splitChild? row12112Orientation.signs box12112_18_gram326_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram326_left := by decide +kernel

private def box12112_18_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram326_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram326_right : Option (Grid 12) := box12112_18_gram326_rightRows.map Grid.ofRows
private theorem box12112_18_gram326_right_eq : splitChild? row12112Orientation.signs box12112_18_gram326_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram326_right := by decide +kernel

private def box12112_18_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram326_left.bind (run row12112Orientation.signs 15 0x986286526598829692859563958293626598958692869563658253828632))).map Grid.toRows)
private def box12112_18_gram327_run0 : Option (Grid 12) := box12112_18_gram327_run0Rows.map Grid.ofRows
private theorem box12112_18_gram327_run0_eq : (box12112_18_gram326_left.bind (run row12112Orientation.signs 15 0x986286526598829692859563958293626598958692869563658253828632)) = box12112_18_gram327_run0 := by decide +kernel

private theorem box12112_18_gram327_run : box12112_18_gram326_left.bind (run row12112Orientation.signs 15 0x986286526598829692859563958293626598958692869563658253828632) = box12112_18_gram327_run0 :=
  box12112_18_gram327_run0_eq

def box12112_18_gram327 : Tree 12 := .close 15 0x986286526598829692859563958293626598958692869563658253828632
private theorem box12112_18_gram327_checked : box12112_18_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram326_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram327_run (by decide +kernel)

private def box12112_18_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram326_right.bind (run row12112Orientation.signs 13 0x6194918464824251842154964285956365829182518286328132))).map Grid.toRows)
private def box12112_18_gram328_run0 : Option (Grid 12) := box12112_18_gram328_run0Rows.map Grid.ofRows
private theorem box12112_18_gram328_run0_eq : (box12112_18_gram326_right.bind (run row12112Orientation.signs 13 0x6194918464824251842154964285956365829182518286328132)) = box12112_18_gram328_run0 := by decide +kernel

private theorem box12112_18_gram328_run : box12112_18_gram326_right.bind (run row12112Orientation.signs 13 0x6194918464824251842154964285956365829182518286328132) = box12112_18_gram328_run0 :=
  box12112_18_gram328_run0_eq

def box12112_18_gram328 : Tree 12 := .close 13 0x6194918464824251842154964285956365829182518286328132
private theorem box12112_18_gram328_checked : box12112_18_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram326_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram328_run (by decide +kernel)

def box12112_18_gram326 : Tree 12 := .split 2 0x92639362 2 8 (-80811193547058) box12112_18_gram327 box12112_18_gram328
private theorem box12112_18_gram326_checked : box12112_18_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram326_run box12112_18_gram326_left_eq box12112_18_gram326_right_eq box12112_18_gram327_checked box12112_18_gram328_checked

def box12112_18_gram324 : Tree 12 := .split 13 0x9562928393625132421092839362516286526532613292712130 3 6 (-66606224438131) box12112_18_gram325 box12112_18_gram326
private theorem box12112_18_gram324_checked : box12112_18_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram324_run box12112_18_gram324_left_eq box12112_18_gram324_right_eq box12112_18_gram325_checked box12112_18_gram326_checked

private def box12112_18_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram323_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130))).map Grid.toRows)
private def box12112_18_gram329_run0 : Option (Grid 12) := box12112_18_gram329_run0Rows.map Grid.ofRows
private theorem box12112_18_gram329_run0_eq : (box12112_18_gram323_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130)) = box12112_18_gram329_run0 := by decide +kernel

private theorem box12112_18_gram329_run : box12112_18_gram323_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130) = box12112_18_gram329_run0 :=
  box12112_18_gram329_run0_eq

private def box12112_18_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram329_run0 0 0 3 6 (-66606224438131) false).map Grid.toRows)
private def box12112_18_gram329_left : Option (Grid 12) := box12112_18_gram329_leftRows.map Grid.ofRows
private theorem box12112_18_gram329_left_eq : splitChild? row12112Orientation.signs box12112_18_gram329_run0 0 0 3 6 (-66606224438131) false = box12112_18_gram329_left := by decide +kernel

private def box12112_18_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram329_run0 0 0 3 6 (-66606224438131) true).map Grid.toRows)
private def box12112_18_gram329_right : Option (Grid 12) := box12112_18_gram329_rightRows.map Grid.ofRows
private theorem box12112_18_gram329_right_eq : splitChild? row12112Orientation.signs box12112_18_gram329_run0 0 0 3 6 (-66606224438131) true = box12112_18_gram329_right := by decide +kernel

private def box12112_18_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram329_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_18_gram330_run0 : Option (Grid 12) := box12112_18_gram330_run0Rows.map Grid.ofRows
private theorem box12112_18_gram330_run0_eq : (box12112_18_gram329_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_18_gram330_run0 := by decide +kernel

private theorem box12112_18_gram330_run : box12112_18_gram329_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_18_gram330_run0 :=
  box12112_18_gram330_run0_eq

def box12112_18_gram330 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_18_gram330_checked : box12112_18_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram330_run (by decide +kernel)

private def box12112_18_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram329_right.bind (run row12112Orientation.signs 14 0x82969285956386526598829692859563958293629286863286736532))).map Grid.toRows)
private def box12112_18_gram331_run0 : Option (Grid 12) := box12112_18_gram331_run0Rows.map Grid.ofRows
private theorem box12112_18_gram331_run0_eq : (box12112_18_gram329_right.bind (run row12112Orientation.signs 14 0x82969285956386526598829692859563958293629286863286736532)) = box12112_18_gram331_run0 := by decide +kernel

private theorem box12112_18_gram331_run : box12112_18_gram329_right.bind (run row12112Orientation.signs 14 0x82969285956386526598829692859563958293629286863286736532) = box12112_18_gram331_run0 :=
  box12112_18_gram331_run0_eq

def box12112_18_gram331 : Tree 12 := .close 14 0x82969285956386526598829692859563958293629286863286736532
private theorem box12112_18_gram331_checked : box12112_18_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram329_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram331_run (by decide +kernel)

def box12112_18_gram329 : Tree 12 := .split 8 0x95629271728371835382653281322130 3 6 (-66606224438131) box12112_18_gram330 box12112_18_gram331
private theorem box12112_18_gram329_checked : box12112_18_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram329_run box12112_18_gram329_left_eq box12112_18_gram329_right_eq box12112_18_gram330_checked box12112_18_gram331_checked

def box12112_18_gram323 : Tree 12 := .split 1 0x7283 2 3 (71772893514652) box12112_18_gram324 box12112_18_gram329
private theorem box12112_18_gram323_checked : box12112_18_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram317_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram323_run box12112_18_gram323_left_eq box12112_18_gram323_right_eq box12112_18_gram324_checked box12112_18_gram329_checked

def box12112_18_gram317 : Tree 12 := .split 3 0x613072636032 2 8 (-92309950884087) box12112_18_gram318 box12112_18_gram323
private theorem box12112_18_gram317_checked : box12112_18_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram317_run box12112_18_gram317_left_eq box12112_18_gram317_right_eq box12112_18_gram318_checked box12112_18_gram323_checked

private def box12112_18_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram316_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032))).map Grid.toRows)
private def box12112_18_gram332_run0 : Option (Grid 12) := box12112_18_gram332_run0Rows.map Grid.ofRows
private theorem box12112_18_gram332_run0_eq : (box12112_18_gram316_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032)) = box12112_18_gram332_run0 := by decide +kernel

private theorem box12112_18_gram332_run : box12112_18_gram316_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032) = box12112_18_gram332_run0 :=
  box12112_18_gram332_run0_eq

private def box12112_18_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram332_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram332_left : Option (Grid 12) := box12112_18_gram332_leftRows.map Grid.ofRows
private theorem box12112_18_gram332_left_eq : splitChild? row12112Orientation.signs box12112_18_gram332_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram332_left := by decide +kernel

private def box12112_18_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram332_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram332_right : Option (Grid 12) := box12112_18_gram332_rightRows.map Grid.ofRows
private theorem box12112_18_gram332_right_eq : splitChild? row12112Orientation.signs box12112_18_gram332_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram332_right := by decide +kernel

private theorem box12112_18_gram333_run : box12112_18_gram332_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram332_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram332_left

private def box12112_18_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram332_left 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram333_left : Option (Grid 12) := box12112_18_gram333_leftRows.map Grid.ofRows
private theorem box12112_18_gram333_left_eq : splitChild? row12112Orientation.signs box12112_18_gram332_left 0 0 2 3 (71772893514652) false = box12112_18_gram333_left := by decide +kernel

private def box12112_18_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram332_left 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram333_right : Option (Grid 12) := box12112_18_gram333_rightRows.map Grid.ofRows
private theorem box12112_18_gram333_right_eq : splitChild? row12112Orientation.signs box12112_18_gram332_left 0 0 2 3 (71772893514652) true = box12112_18_gram333_right := by decide +kernel

private def box12112_18_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram333_left.bind (run row12112Orientation.signs 10 0x9271867391828132713272838152513292712130))).map Grid.toRows)
private def box12112_18_gram334_run0 : Option (Grid 12) := box12112_18_gram334_run0Rows.map Grid.ofRows
private theorem box12112_18_gram334_run0_eq : (box12112_18_gram333_left.bind (run row12112Orientation.signs 10 0x9271867391828132713272838152513292712130)) = box12112_18_gram334_run0 := by decide +kernel

private theorem box12112_18_gram334_run : box12112_18_gram333_left.bind (run row12112Orientation.signs 10 0x9271867391828132713272838152513292712130) = box12112_18_gram334_run0 :=
  box12112_18_gram334_run0_eq

private def box12112_18_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram334_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram334_left : Option (Grid 12) := box12112_18_gram334_leftRows.map Grid.ofRows
private theorem box12112_18_gram334_left_eq : splitChild? row12112Orientation.signs box12112_18_gram334_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram334_left := by decide +kernel

private def box12112_18_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram334_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram334_right : Option (Grid 12) := box12112_18_gram334_rightRows.map Grid.ofRows
private theorem box12112_18_gram334_right_eq : splitChild? row12112Orientation.signs box12112_18_gram334_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram334_right := by decide +kernel

private def box12112_18_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram334_left.bind (run row12112Orientation.signs 6 0xb165b2639562936265326132))).map Grid.toRows)
private def box12112_18_gram335_run0 : Option (Grid 12) := box12112_18_gram335_run0Rows.map Grid.ofRows
private theorem box12112_18_gram335_run0_eq : (box12112_18_gram334_left.bind (run row12112Orientation.signs 6 0xb165b2639562936265326132)) = box12112_18_gram335_run0 := by decide +kernel

private theorem box12112_18_gram335_run : box12112_18_gram334_left.bind (run row12112Orientation.signs 6 0xb165b2639562936265326132) = box12112_18_gram335_run0 :=
  box12112_18_gram335_run0_eq

private def box12112_18_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram335_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram335_left : Option (Grid 12) := box12112_18_gram335_leftRows.map Grid.ofRows
private theorem box12112_18_gram335_left_eq : splitChild? row12112Orientation.signs box12112_18_gram335_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram335_left := by decide +kernel

private def box12112_18_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram335_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram335_right : Option (Grid 12) := box12112_18_gram335_rightRows.map Grid.ofRows
private theorem box12112_18_gram335_right_eq : splitChild? row12112Orientation.signs box12112_18_gram335_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram335_right := by decide +kernel

private def box12112_18_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram335_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_18_gram336_run0 : Option (Grid 12) := box12112_18_gram336_run0Rows.map Grid.ofRows
private theorem box12112_18_gram336_run0_eq : (box12112_18_gram335_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_18_gram336_run0 := by decide +kernel

private theorem box12112_18_gram336_run : box12112_18_gram335_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_18_gram336_run0 :=
  box12112_18_gram336_run0_eq

def box12112_18_gram336 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_18_gram336_checked : box12112_18_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram336_run (by decide +kernel)

private def box12112_18_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram335_right.bind (run row12112Orientation.signs 32 0x61b771b6b176b1a4a19461947683b4538692a9826482a182b372b17284914391a2514251a821539854969285a194b5639563b263869295829182b37293627132a2519286b276a98592854285a194768372839563658253829182518286328132))).map Grid.toRows)
private def box12112_18_gram337_run0 : Option (Grid 12) := box12112_18_gram337_run0Rows.map Grid.ofRows
private theorem box12112_18_gram337_run0_eq : (box12112_18_gram335_right.bind (run row12112Orientation.signs 32 0x61b771b6b176b1a4a19461947683b4538692a9826482a182b372b17284914391a2514251a821539854969285a194b5639563b263869295829182b37293627132a2519286b276a98592854285a194768372839563658253829182518286328132)) = box12112_18_gram337_run0 := by decide +kernel

private def box12112_18_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram337_run0.bind (run row12112Orientation.signs 16 0x61b771b6b176b1a4a19461947683b4538692a9826482a182b372b17284914391))).map Grid.toRows)
private def box12112_18_gram337_run32 : Option (Grid 12) := box12112_18_gram337_run32Rows.map Grid.ofRows
private theorem box12112_18_gram337_run32_eq : (box12112_18_gram337_run0.bind (run row12112Orientation.signs 16 0x61b771b6b176b1a4a19461947683b4538692a9826482a182b372b17284914391)) = box12112_18_gram337_run32 := by decide +kernel

private theorem box12112_18_gram337_run : box12112_18_gram335_right.bind (run row12112Orientation.signs 48 0x61b771b6b176b1a4a19461947683b4538692a9826482a182b372b17284914391a2514251a821539854969285a194b5639563b263869295829182b37293627132a2519286b276a98592854285a194768372839563658253829182518286328132) = box12112_18_gram337_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x61b771b6b176b1a4a19461947683b4538692a9826482a182b372b17284914391a2514251a821539854969285a194b5639563b263869295829182b37293627132a2519286b276a98592854285a194768372839563658253829182518286328132 box12112_18_gram337_run0_eq (box12112_18_gram337_run32_eq)

def box12112_18_gram337 : Tree 12 := .close 48 0x61b771b6b176b1a4a19461947683b4538692a9826482a182b372b17284914391a2514251a821539854969285a194b5639563b263869295829182b37293627132a2519286b276a98592854285a194768372839563658253829182518286328132
private theorem box12112_18_gram337_checked : box12112_18_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram335_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram337_run (by decide +kernel)

def box12112_18_gram335 : Tree 12 := .split 6 0xb165b2639562936265326132 2 8 (-103808708221116) box12112_18_gram336 box12112_18_gram337
private theorem box12112_18_gram335_checked : box12112_18_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram335_run box12112_18_gram335_left_eq box12112_18_gram335_right_eq box12112_18_gram336_checked box12112_18_gram337_checked

private def box12112_18_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram334_right.bind (run row12112Orientation.signs 8 0xb26380638632b1658652653261326032))).map Grid.toRows)
private def box12112_18_gram338_run0 : Option (Grid 12) := box12112_18_gram338_run0Rows.map Grid.ofRows
private theorem box12112_18_gram338_run0_eq : (box12112_18_gram334_right.bind (run row12112Orientation.signs 8 0xb26380638632b1658652653261326032)) = box12112_18_gram338_run0 := by decide +kernel

private theorem box12112_18_gram338_run : box12112_18_gram334_right.bind (run row12112Orientation.signs 8 0xb26380638632b1658652653261326032) = box12112_18_gram338_run0 :=
  box12112_18_gram338_run0_eq

private def box12112_18_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram338_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram338_left : Option (Grid 12) := box12112_18_gram338_leftRows.map Grid.ofRows
private theorem box12112_18_gram338_left_eq : splitChild? row12112Orientation.signs box12112_18_gram338_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram338_left := by decide +kernel

private def box12112_18_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram338_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram338_right : Option (Grid 12) := box12112_18_gram338_rightRows.map Grid.ofRows
private theorem box12112_18_gram338_right_eq : splitChild? row12112Orientation.signs box12112_18_gram338_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram338_right := by decide +kernel

private def box12112_18_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram338_left.bind (run row12112Orientation.signs 8 0x61946480849191829286863281328032))).map Grid.toRows)
private def box12112_18_gram339_run0 : Option (Grid 12) := box12112_18_gram339_run0Rows.map Grid.ofRows
private theorem box12112_18_gram339_run0_eq : (box12112_18_gram338_left.bind (run row12112Orientation.signs 8 0x61946480849191829286863281328032)) = box12112_18_gram339_run0 := by decide +kernel

private theorem box12112_18_gram339_run : box12112_18_gram338_left.bind (run row12112Orientation.signs 8 0x61946480849191829286863281328032) = box12112_18_gram339_run0 :=
  box12112_18_gram339_run0_eq

def box12112_18_gram339 : Tree 12 := .close 8 0x61946480849191829286863281328032
private theorem box12112_18_gram339_checked : box12112_18_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram339_run (by decide +kernel)

private def box12112_18_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram338_right.bind (run row12112Orientation.signs 32 0x72b67296928686b376b3b873b273b372b321b1a5b563b263a182b372b1729271a251a821a194b2639182b372a2519286b276a19476837283658253829182518286328132))).map Grid.toRows)
private def box12112_18_gram340_run0 : Option (Grid 12) := box12112_18_gram340_run0Rows.map Grid.ofRows
private theorem box12112_18_gram340_run0_eq : (box12112_18_gram338_right.bind (run row12112Orientation.signs 32 0x72b67296928686b376b3b873b273b372b321b1a5b563b263a182b372b1729271a251a821a194b2639182b372a2519286b276a19476837283658253829182518286328132)) = box12112_18_gram340_run0 := by decide +kernel

private def box12112_18_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram340_run0.bind (run row12112Orientation.signs 2 0x72b67296))).map Grid.toRows)
private def box12112_18_gram340_run32 : Option (Grid 12) := box12112_18_gram340_run32Rows.map Grid.ofRows
private theorem box12112_18_gram340_run32_eq : (box12112_18_gram340_run0.bind (run row12112Orientation.signs 2 0x72b67296)) = box12112_18_gram340_run32 := by decide +kernel

private theorem box12112_18_gram340_run : box12112_18_gram338_right.bind (run row12112Orientation.signs 34 0x72b67296928686b376b3b873b273b372b321b1a5b563b263a182b372b1729271a251a821a194b2639182b372a2519286b276a19476837283658253829182518286328132) = box12112_18_gram340_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x72b67296928686b376b3b873b273b372b321b1a5b563b263a182b372b1729271a251a821a194b2639182b372a2519286b276a19476837283658253829182518286328132 box12112_18_gram340_run0_eq (box12112_18_gram340_run32_eq)

def box12112_18_gram340 : Tree 12 := .close 34 0x72b67296928686b376b3b873b273b372b321b1a5b563b263a182b372b1729271a251a821a194b2639182b372a2519286b276a19476837283658253829182518286328132
private theorem box12112_18_gram340_checked : box12112_18_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram340_run (by decide +kernel)

def box12112_18_gram338 : Tree 12 := .split 8 0xb26380638632b1658652653261326032 2 8 (-103808708221116) box12112_18_gram339 box12112_18_gram340
private theorem box12112_18_gram338_checked : box12112_18_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram338_run box12112_18_gram338_left_eq box12112_18_gram338_right_eq box12112_18_gram339_checked box12112_18_gram340_checked

def box12112_18_gram334 : Tree 12 := .split 10 0x9271867391828132713272838152513292712130 3 6 (-42788507160522) box12112_18_gram335 box12112_18_gram338
private theorem box12112_18_gram334_checked : box12112_18_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram334_run box12112_18_gram334_left_eq box12112_18_gram334_right_eq box12112_18_gram335_checked box12112_18_gram338_checked

private def box12112_18_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram333_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130))).map Grid.toRows)
private def box12112_18_gram341_run0 : Option (Grid 12) := box12112_18_gram341_run0Rows.map Grid.ofRows
private theorem box12112_18_gram341_run0_eq : (box12112_18_gram333_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130)) = box12112_18_gram341_run0 := by decide +kernel

private theorem box12112_18_gram341_run : box12112_18_gram333_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130) = box12112_18_gram341_run0 :=
  box12112_18_gram341_run0_eq

private def box12112_18_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram341_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram341_left : Option (Grid 12) := box12112_18_gram341_leftRows.map Grid.ofRows
private theorem box12112_18_gram341_left_eq : splitChild? row12112Orientation.signs box12112_18_gram341_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram341_left := by decide +kernel

private def box12112_18_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram341_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram341_right : Option (Grid 12) := box12112_18_gram341_rightRows.map Grid.ofRows
private theorem box12112_18_gram341_right_eq : splitChild? row12112Orientation.signs box12112_18_gram341_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram341_right := by decide +kernel

private def box12112_18_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram341_left.bind (run row12112Orientation.signs 13 0x9285926595826582956265988296928692858673956286326532))).map Grid.toRows)
private def box12112_18_gram342_run0 : Option (Grid 12) := box12112_18_gram342_run0Rows.map Grid.ofRows
private theorem box12112_18_gram342_run0_eq : (box12112_18_gram341_left.bind (run row12112Orientation.signs 13 0x9285926595826582956265988296928692858673956286326532)) = box12112_18_gram342_run0 := by decide +kernel

private theorem box12112_18_gram342_run : box12112_18_gram341_left.bind (run row12112Orientation.signs 13 0x9285926595826582956265988296928692858673956286326532) = box12112_18_gram342_run0 :=
  box12112_18_gram342_run0_eq

def box12112_18_gram342 : Tree 12 := .close 13 0x9285926595826582956265988296928692858673956286326532
private theorem box12112_18_gram342_checked : box12112_18_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram342_run (by decide +kernel)

private def box12112_18_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram341_right.bind (run row12112Orientation.signs 4 0x7063902176836032))).map Grid.toRows)
private def box12112_18_gram343_run0 : Option (Grid 12) := box12112_18_gram343_run0Rows.map Grid.ofRows
private theorem box12112_18_gram343_run0_eq : (box12112_18_gram341_right.bind (run row12112Orientation.signs 4 0x7063902176836032)) = box12112_18_gram343_run0 := by decide +kernel

private theorem box12112_18_gram343_run : box12112_18_gram341_right.bind (run row12112Orientation.signs 4 0x7063902176836032) = box12112_18_gram343_run0 :=
  box12112_18_gram343_run0_eq

private def box12112_18_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram343_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram343_left : Option (Grid 12) := box12112_18_gram343_leftRows.map Grid.ofRows
private theorem box12112_18_gram343_left_eq : splitChild? row12112Orientation.signs box12112_18_gram343_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram343_left := by decide +kernel

private def box12112_18_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram343_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram343_right : Option (Grid 12) := box12112_18_gram343_rightRows.map Grid.ofRows
private theorem box12112_18_gram343_right_eq : splitChild? row12112Orientation.signs box12112_18_gram343_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram343_right := by decide +kernel

private def box12112_18_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram343_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_18_gram344_run0 : Option (Grid 12) := box12112_18_gram344_run0Rows.map Grid.ofRows
private theorem box12112_18_gram344_run0_eq : (box12112_18_gram343_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_18_gram344_run0 := by decide +kernel

private theorem box12112_18_gram344_run : box12112_18_gram343_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_18_gram344_run0 :=
  box12112_18_gram344_run0_eq

def box12112_18_gram344 : Tree 12 := .close 2 0x82968632
private theorem box12112_18_gram344_checked : box12112_18_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram344_run (by decide +kernel)

private def box12112_18_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram343_right.bind (run row12112Orientation.signs 22 0x9286928586929562863282969286927186908673907391829362763265328132713270329071813072838032))).map Grid.toRows)
private def box12112_18_gram345_run0 : Option (Grid 12) := box12112_18_gram345_run0Rows.map Grid.ofRows
private theorem box12112_18_gram345_run0_eq : (box12112_18_gram343_right.bind (run row12112Orientation.signs 22 0x9286928586929562863282969286927186908673907391829362763265328132713270329071813072838032)) = box12112_18_gram345_run0 := by decide +kernel

private theorem box12112_18_gram345_run : box12112_18_gram343_right.bind (run row12112Orientation.signs 22 0x9286928586929562863282969286927186908673907391829362763265328132713270329071813072838032) = box12112_18_gram345_run0 :=
  box12112_18_gram345_run0_eq

def box12112_18_gram345 : Tree 12 := .close 22 0x9286928586929562863282969286927186908673907391829362763265328132713270329071813072838032
private theorem box12112_18_gram345_checked : box12112_18_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram345_run (by decide +kernel)

def box12112_18_gram343 : Tree 12 := .split 4 0x7063902176836032 2 8 (-103808708221116) box12112_18_gram344 box12112_18_gram345
private theorem box12112_18_gram343_checked : box12112_18_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram343_run box12112_18_gram343_left_eq box12112_18_gram343_right_eq box12112_18_gram344_checked box12112_18_gram345_checked

def box12112_18_gram341 : Tree 12 := .split 8 0x92719183936292717283863281322130 3 6 (-42788507160522) box12112_18_gram342 box12112_18_gram343
private theorem box12112_18_gram341_checked : box12112_18_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram341_run box12112_18_gram341_left_eq box12112_18_gram341_right_eq box12112_18_gram342_checked box12112_18_gram343_checked

def box12112_18_gram333 : Tree 12 := .split 0 0x0 2 3 (71772893514652) box12112_18_gram334 box12112_18_gram341
private theorem box12112_18_gram333_checked : box12112_18_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram332_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram333_run box12112_18_gram333_left_eq box12112_18_gram333_right_eq box12112_18_gram334_checked box12112_18_gram341_checked

private def box12112_18_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram332_right.bind (run row12112Orientation.signs 2 0x42857283))).map Grid.toRows)
private def box12112_18_gram346_run0 : Option (Grid 12) := box12112_18_gram346_run0Rows.map Grid.ofRows
private theorem box12112_18_gram346_run0_eq : (box12112_18_gram332_right.bind (run row12112Orientation.signs 2 0x42857283)) = box12112_18_gram346_run0 := by decide +kernel

private theorem box12112_18_gram346_run : box12112_18_gram332_right.bind (run row12112Orientation.signs 2 0x42857283) = box12112_18_gram346_run0 :=
  box12112_18_gram346_run0_eq

private def box12112_18_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram346_run0 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram346_left : Option (Grid 12) := box12112_18_gram346_leftRows.map Grid.ofRows
private theorem box12112_18_gram346_left_eq : splitChild? row12112Orientation.signs box12112_18_gram346_run0 0 0 2 3 (71772893514652) false = box12112_18_gram346_left := by decide +kernel

private def box12112_18_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram346_run0 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram346_right : Option (Grid 12) := box12112_18_gram346_rightRows.map Grid.ofRows
private theorem box12112_18_gram346_right_eq : splitChild? row12112Orientation.signs box12112_18_gram346_run0 0 0 2 3 (71772893514652) true = box12112_18_gram346_right := by decide +kernel

private def box12112_18_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram346_left.bind (run row12112Orientation.signs 7 0x4210865265328132513292712130))).map Grid.toRows)
private def box12112_18_gram347_run0 : Option (Grid 12) := box12112_18_gram347_run0Rows.map Grid.ofRows
private theorem box12112_18_gram347_run0_eq : (box12112_18_gram346_left.bind (run row12112Orientation.signs 7 0x4210865265328132513292712130)) = box12112_18_gram347_run0 := by decide +kernel

private theorem box12112_18_gram347_run : box12112_18_gram346_left.bind (run row12112Orientation.signs 7 0x4210865265328132513292712130) = box12112_18_gram347_run0 :=
  box12112_18_gram347_run0_eq

private def box12112_18_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram347_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram347_left : Option (Grid 12) := box12112_18_gram347_leftRows.map Grid.ofRows
private theorem box12112_18_gram347_left_eq : splitChild? row12112Orientation.signs box12112_18_gram347_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram347_left := by decide +kernel

private def box12112_18_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram347_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram347_right : Option (Grid 12) := box12112_18_gram347_rightRows.map Grid.ofRows
private theorem box12112_18_gram347_right_eq : splitChild? row12112Orientation.signs box12112_18_gram347_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram347_right := by decide +kernel

private def box12112_18_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram347_left.bind (run row12112Orientation.signs 2 0x93626132))).map Grid.toRows)
private def box12112_18_gram348_run0 : Option (Grid 12) := box12112_18_gram348_run0Rows.map Grid.ofRows
private theorem box12112_18_gram348_run0_eq : (box12112_18_gram347_left.bind (run row12112Orientation.signs 2 0x93626132)) = box12112_18_gram348_run0 := by decide +kernel

private theorem box12112_18_gram348_run : box12112_18_gram347_left.bind (run row12112Orientation.signs 2 0x93626132) = box12112_18_gram348_run0 :=
  box12112_18_gram348_run0_eq

private def box12112_18_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram348_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram348_left : Option (Grid 12) := box12112_18_gram348_leftRows.map Grid.ofRows
private theorem box12112_18_gram348_left_eq : splitChild? row12112Orientation.signs box12112_18_gram348_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram348_left := by decide +kernel

private def box12112_18_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram348_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram348_right : Option (Grid 12) := box12112_18_gram348_rightRows.map Grid.ofRows
private theorem box12112_18_gram348_right_eq : splitChild? row12112Orientation.signs box12112_18_gram348_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram348_right := by decide +kernel

private def box12112_18_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram348_left.bind (run row12112Orientation.signs 19 0x8641843143216480431040814251403154969563958293624381928353825182863281328032))).map Grid.toRows)
private def box12112_18_gram349_run0 : Option (Grid 12) := box12112_18_gram349_run0Rows.map Grid.ofRows
private theorem box12112_18_gram349_run0_eq : (box12112_18_gram348_left.bind (run row12112Orientation.signs 19 0x8641843143216480431040814251403154969563958293624381928353825182863281328032)) = box12112_18_gram349_run0 := by decide +kernel

private theorem box12112_18_gram349_run : box12112_18_gram348_left.bind (run row12112Orientation.signs 19 0x8641843143216480431040814251403154969563958293624381928353825182863281328032) = box12112_18_gram349_run0 :=
  box12112_18_gram349_run0_eq

def box12112_18_gram349 : Tree 12 := .close 19 0x8641843143216480431040814251403154969563958293624381928353825182863281328032
private theorem box12112_18_gram349_checked : box12112_18_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram348_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram349_run (by decide +kernel)

private def box12112_18_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram348_right.bind (run row12112Orientation.signs 16 0x6194918464535482425184215496428595639582658253829182518286328132))).map Grid.toRows)
private def box12112_18_gram350_run0 : Option (Grid 12) := box12112_18_gram350_run0Rows.map Grid.ofRows
private theorem box12112_18_gram350_run0_eq : (box12112_18_gram348_right.bind (run row12112Orientation.signs 16 0x6194918464535482425184215496428595639582658253829182518286328132)) = box12112_18_gram350_run0 := by decide +kernel

private theorem box12112_18_gram350_run : box12112_18_gram348_right.bind (run row12112Orientation.signs 16 0x6194918464535482425184215496428595639582658253829182518286328132) = box12112_18_gram350_run0 :=
  box12112_18_gram350_run0_eq

def box12112_18_gram350 : Tree 12 := .close 16 0x6194918464535482425184215496428595639582658253829182518286328132
private theorem box12112_18_gram350_checked : box12112_18_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram348_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram350_run (by decide +kernel)

def box12112_18_gram348 : Tree 12 := .split 2 0x93626132 2 8 (-80811193547058) box12112_18_gram349 box12112_18_gram350
private theorem box12112_18_gram348_checked : box12112_18_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram348_run box12112_18_gram348_left_eq box12112_18_gram348_right_eq box12112_18_gram349_checked box12112_18_gram350_checked

private def box12112_18_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram347_right.bind (run row12112Orientation.signs 7 0x4321439842858461936286326132))).map Grid.toRows)
private def box12112_18_gram351_run0 : Option (Grid 12) := box12112_18_gram351_run0Rows.map Grid.ofRows
private theorem box12112_18_gram351_run0_eq : (box12112_18_gram347_right.bind (run row12112Orientation.signs 7 0x4321439842858461936286326132)) = box12112_18_gram351_run0 := by decide +kernel

private theorem box12112_18_gram351_run : box12112_18_gram347_right.bind (run row12112Orientation.signs 7 0x4321439842858461936286326132) = box12112_18_gram351_run0 :=
  box12112_18_gram351_run0_eq

def box12112_18_gram351 : Tree 12 := .close 7 0x4321439842858461936286326132
private theorem box12112_18_gram351_checked : box12112_18_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram351_run (by decide +kernel)

def box12112_18_gram347 : Tree 12 := .split 7 0x4210865265328132513292712130 3 6 (-42788507160522) box12112_18_gram348 box12112_18_gram351
private theorem box12112_18_gram347_checked : box12112_18_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram347_run box12112_18_gram347_left_eq box12112_18_gram347_right_eq box12112_18_gram348_checked box12112_18_gram351_checked

private def box12112_18_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram346_right.bind (run row12112Orientation.signs 6 0x867376327132421072832130))).map Grid.toRows)
private def box12112_18_gram352_run0 : Option (Grid 12) := box12112_18_gram352_run0Rows.map Grid.ofRows
private theorem box12112_18_gram352_run0_eq : (box12112_18_gram346_right.bind (run row12112Orientation.signs 6 0x867376327132421072832130)) = box12112_18_gram352_run0 := by decide +kernel

private theorem box12112_18_gram352_run : box12112_18_gram346_right.bind (run row12112Orientation.signs 6 0x867376327132421072832130) = box12112_18_gram352_run0 :=
  box12112_18_gram352_run0_eq

private def box12112_18_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram352_run0 0 0 3 6 (-42788507160522) false).map Grid.toRows)
private def box12112_18_gram352_left : Option (Grid 12) := box12112_18_gram352_leftRows.map Grid.ofRows
private theorem box12112_18_gram352_left_eq : splitChild? row12112Orientation.signs box12112_18_gram352_run0 0 0 3 6 (-42788507160522) false = box12112_18_gram352_left := by decide +kernel

private def box12112_18_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram352_run0 0 0 3 6 (-42788507160522) true).map Grid.toRows)
private def box12112_18_gram352_right : Option (Grid 12) := box12112_18_gram352_rightRows.map Grid.ofRows
private theorem box12112_18_gram352_right_eq : splitChild? row12112Orientation.signs box12112_18_gram352_run0 0 0 3 6 (-42788507160522) true = box12112_18_gram352_right := by decide +kernel

private def box12112_18_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram352_left.bind (run row12112Orientation.signs 6 0x956293629271928686326532))).map Grid.toRows)
private def box12112_18_gram353_run0 : Option (Grid 12) := box12112_18_gram353_run0Rows.map Grid.ofRows
private theorem box12112_18_gram353_run0_eq : (box12112_18_gram352_left.bind (run row12112Orientation.signs 6 0x956293629271928686326532)) = box12112_18_gram353_run0 := by decide +kernel

private theorem box12112_18_gram353_run : box12112_18_gram352_left.bind (run row12112Orientation.signs 6 0x956293629271928686326532) = box12112_18_gram353_run0 :=
  box12112_18_gram353_run0_eq

private def box12112_18_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram353_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram353_left : Option (Grid 12) := box12112_18_gram353_leftRows.map Grid.ofRows
private theorem box12112_18_gram353_left_eq : splitChild? row12112Orientation.signs box12112_18_gram353_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram353_left := by decide +kernel

private def box12112_18_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram353_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram353_right : Option (Grid 12) := box12112_18_gram353_rightRows.map Grid.ofRows
private theorem box12112_18_gram353_right_eq : splitChild? row12112Orientation.signs box12112_18_gram353_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram353_right := by decide +kernel

private def box12112_18_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram353_left.bind (run row12112Orientation.signs 27 0x321021977296928692857683718395638163869265929582918293629271659861989586928672837183956365825382918286328132))).map Grid.toRows)
private def box12112_18_gram354_run0 : Option (Grid 12) := box12112_18_gram354_run0Rows.map Grid.ofRows
private theorem box12112_18_gram354_run0_eq : (box12112_18_gram353_left.bind (run row12112Orientation.signs 27 0x321021977296928692857683718395638163869265929582918293629271659861989586928672837183956365825382918286328132)) = box12112_18_gram354_run0 := by decide +kernel

private theorem box12112_18_gram354_run : box12112_18_gram353_left.bind (run row12112Orientation.signs 27 0x321021977296928692857683718395638163869265929582918293629271659861989586928672837183956365825382918286328132) = box12112_18_gram354_run0 :=
  box12112_18_gram354_run0_eq

def box12112_18_gram354 : Tree 12 := .close 27 0x321021977296928692857683718395638163869265929582918293629271659861989586928672837183956365825382918286328132
private theorem box12112_18_gram354_checked : box12112_18_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram354_run (by decide +kernel)

private def box12112_18_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram353_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_18_gram355_run0 : Option (Grid 12) := box12112_18_gram355_run0Rows.map Grid.ofRows
private theorem box12112_18_gram355_run0_eq : (box12112_18_gram353_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_18_gram355_run0 := by decide +kernel

private theorem box12112_18_gram355_run : box12112_18_gram353_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_18_gram355_run0 :=
  box12112_18_gram355_run0_eq

def box12112_18_gram355 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_18_gram355_checked : box12112_18_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram353_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram355_run (by decide +kernel)

def box12112_18_gram353 : Tree 12 := .split 6 0x956293629271928686326532 2 8 (-80811193547058) box12112_18_gram354 box12112_18_gram355
private theorem box12112_18_gram353_checked : box12112_18_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram353_run box12112_18_gram353_left_eq box12112_18_gram353_right_eq box12112_18_gram354_checked box12112_18_gram355_checked

private def box12112_18_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram352_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_18_gram356_run0 : Option (Grid 12) := box12112_18_gram356_run0Rows.map Grid.ofRows
private theorem box12112_18_gram356_run0_eq : (box12112_18_gram352_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_18_gram356_run0 := by decide +kernel

private theorem box12112_18_gram356_run : box12112_18_gram352_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_18_gram356_run0 :=
  box12112_18_gram356_run0_eq

private def box12112_18_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram356_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram356_left : Option (Grid 12) := box12112_18_gram356_leftRows.map Grid.ofRows
private theorem box12112_18_gram356_left_eq : splitChild? row12112Orientation.signs box12112_18_gram356_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram356_left := by decide +kernel

private def box12112_18_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram356_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram356_right : Option (Grid 12) := box12112_18_gram356_rightRows.map Grid.ofRows
private theorem box12112_18_gram356_right_eq : splitChild? row12112Orientation.signs box12112_18_gram356_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram356_right := by decide +kernel

private def box12112_18_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram356_left.bind (run row12112Orientation.signs 10 0x6310619464838491439191829362928686328132))).map Grid.toRows)
private def box12112_18_gram357_run0 : Option (Grid 12) := box12112_18_gram357_run0Rows.map Grid.ofRows
private theorem box12112_18_gram357_run0_eq : (box12112_18_gram356_left.bind (run row12112Orientation.signs 10 0x6310619464838491439191829362928686328132)) = box12112_18_gram357_run0 := by decide +kernel

private theorem box12112_18_gram357_run : box12112_18_gram356_left.bind (run row12112Orientation.signs 10 0x6310619464838491439191829362928686328132) = box12112_18_gram357_run0 :=
  box12112_18_gram357_run0_eq

def box12112_18_gram357 : Tree 12 := .close 10 0x6310619464838491439191829362928686328132
private theorem box12112_18_gram357_checked : box12112_18_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram357_run (by decide +kernel)

private def box12112_18_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram356_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132))).map Grid.toRows)
private def box12112_18_gram358_run0 : Option (Grid 12) := box12112_18_gram358_run0Rows.map Grid.ofRows
private theorem box12112_18_gram358_run0_eq : (box12112_18_gram356_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132)) = box12112_18_gram358_run0 := by decide +kernel

private theorem box12112_18_gram358_run : box12112_18_gram356_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132) = box12112_18_gram358_run0 :=
  box12112_18_gram358_run0_eq

def box12112_18_gram358 : Tree 12 := .close 9 0x619491849182842164804285806386328132
private theorem box12112_18_gram358_checked : box12112_18_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram358_run (by decide +kernel)

def box12112_18_gram356 : Tree 12 := .split 2 0x61326032 2 8 (-80811193547058) box12112_18_gram357 box12112_18_gram358
private theorem box12112_18_gram356_checked : box12112_18_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram356_run box12112_18_gram356_left_eq box12112_18_gram356_right_eq box12112_18_gram357_checked box12112_18_gram358_checked

def box12112_18_gram352 : Tree 12 := .split 6 0x867376327132421072832130 3 6 (-42788507160522) box12112_18_gram353 box12112_18_gram356
private theorem box12112_18_gram352_checked : box12112_18_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram346_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram352_run box12112_18_gram352_left_eq box12112_18_gram352_right_eq box12112_18_gram353_checked box12112_18_gram356_checked

def box12112_18_gram346 : Tree 12 := .split 2 0x42857283 2 3 (71772893514652) box12112_18_gram347 box12112_18_gram352
private theorem box12112_18_gram346_checked : box12112_18_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram346_run box12112_18_gram346_left_eq box12112_18_gram346_right_eq box12112_18_gram347_checked box12112_18_gram352_checked

def box12112_18_gram332 : Tree 12 := .split 6 0x613051207263506365326032 2 8 (-92309950884087) box12112_18_gram333 box12112_18_gram346
private theorem box12112_18_gram332_checked : box12112_18_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram316_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram332_run box12112_18_gram332_left_eq box12112_18_gram332_right_eq box12112_18_gram333_checked box12112_18_gram346_checked

def box12112_18_gram316 : Tree 12 := .split 0 0x0 3 6 (-54697365799326) box12112_18_gram317 box12112_18_gram332
theorem box12112_18_gram316_checked : box12112_18_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram316_run box12112_18_gram316_left_eq box12112_18_gram316_right_eq box12112_18_gram317_checked box12112_18_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
