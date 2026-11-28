module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_24_gram621_run : box12112_24_gram620_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram620_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram620_left

private def box12112_24_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram620_left 0 0 3 6 (42905690736319) false).map Grid.toRows)
private def box12112_24_gram621_left : Option (Grid 12) := box12112_24_gram621_leftRows.map Grid.ofRows
private theorem box12112_24_gram621_left_eq : splitChild? row12112Orientation.signs box12112_24_gram620_left 0 0 3 6 (42905690736319) false = box12112_24_gram621_left := by decide +kernel

private def box12112_24_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram620_left 0 0 3 6 (42905690736319) true).map Grid.toRows)
private def box12112_24_gram621_right : Option (Grid 12) := box12112_24_gram621_rightRows.map Grid.ofRows
private theorem box12112_24_gram621_right_eq : splitChild? row12112Orientation.signs box12112_24_gram620_left 0 0 3 6 (42905690736319) true = box12112_24_gram621_right := by decide +kernel

private theorem box12112_24_gram622_run : box12112_24_gram621_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram621_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram621_left

private def box12112_24_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram621_left 0 0 2 8 (-185678623163834) false).map Grid.toRows)
private def box12112_24_gram622_left : Option (Grid 12) := box12112_24_gram622_leftRows.map Grid.ofRows
private theorem box12112_24_gram622_left_eq : splitChild? row12112Orientation.signs box12112_24_gram621_left 0 0 2 8 (-185678623163834) false = box12112_24_gram622_left := by decide +kernel

private def box12112_24_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram621_left 0 0 2 8 (-185678623163834) true).map Grid.toRows)
private def box12112_24_gram622_right : Option (Grid 12) := box12112_24_gram622_rightRows.map Grid.ofRows
private theorem box12112_24_gram622_right_eq : splitChild? row12112Orientation.signs box12112_24_gram621_left 0 0 2 8 (-185678623163834) true = box12112_24_gram622_right := by decide +kernel

private def box12112_24_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram622_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram623_run0 : Option (Grid 12) := box12112_24_gram623_run0Rows.map Grid.ofRows
private theorem box12112_24_gram623_run0_eq : (box12112_24_gram622_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram623_run0 := by decide +kernel

private theorem box12112_24_gram623_run : box12112_24_gram622_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram623_run0 :=
  box12112_24_gram623_run0_eq

def box12112_24_gram623 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram623_checked : box12112_24_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram622_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram623_run (by decide +kernel)

private theorem box12112_24_gram624_run : box12112_24_gram622_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram622_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram622_right

private def box12112_24_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram622_right 0 0 2 3 (44757621734630) false).map Grid.toRows)
private def box12112_24_gram624_left : Option (Grid 12) := box12112_24_gram624_leftRows.map Grid.ofRows
private theorem box12112_24_gram624_left_eq : splitChild? row12112Orientation.signs box12112_24_gram622_right 0 0 2 3 (44757621734630) false = box12112_24_gram624_left := by decide +kernel

private def box12112_24_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram622_right 0 0 2 3 (44757621734630) true).map Grid.toRows)
private def box12112_24_gram624_right : Option (Grid 12) := box12112_24_gram624_rightRows.map Grid.ofRows
private theorem box12112_24_gram624_right_eq : splitChild? row12112Orientation.signs box12112_24_gram622_right 0 0 2 3 (44757621734630) true = box12112_24_gram624_right := by decide +kernel

private theorem box12112_24_gram625_run : box12112_24_gram624_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram624_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram624_left

private def box12112_24_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram624_left 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram625_left : Option (Grid 12) := box12112_24_gram625_leftRows.map Grid.ofRows
private theorem box12112_24_gram625_left_eq : splitChild? row12112Orientation.signs box12112_24_gram624_left 0 0 3 6 (31084252076401) false = box12112_24_gram625_left := by decide +kernel

private def box12112_24_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram624_left 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram625_right : Option (Grid 12) := box12112_24_gram625_rightRows.map Grid.ofRows
private theorem box12112_24_gram625_right_eq : splitChild? row12112Orientation.signs box12112_24_gram624_left 0 0 3 6 (31084252076401) true = box12112_24_gram625_right := by decide +kernel

private def box12112_24_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram625_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram626_run0 : Option (Grid 12) := box12112_24_gram626_run0Rows.map Grid.ofRows
private theorem box12112_24_gram626_run0_eq : (box12112_24_gram625_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram626_run0 := by decide +kernel

private theorem box12112_24_gram626_run : box12112_24_gram625_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram626_run0 :=
  box12112_24_gram626_run0_eq

private def box12112_24_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram626_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram626_left : Option (Grid 12) := box12112_24_gram626_leftRows.map Grid.ofRows
private theorem box12112_24_gram626_left_eq : splitChild? row12112Orientation.signs box12112_24_gram626_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram626_left := by decide +kernel

private def box12112_24_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram626_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram626_right : Option (Grid 12) := box12112_24_gram626_rightRows.map Grid.ofRows
private theorem box12112_24_gram626_right_eq : splitChild? row12112Orientation.signs box12112_24_gram626_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram626_right := by decide +kernel

private def box12112_24_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram626_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram627_run0 : Option (Grid 12) := box12112_24_gram627_run0Rows.map Grid.ofRows
private theorem box12112_24_gram627_run0_eq : (box12112_24_gram626_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram627_run0 := by decide +kernel

private theorem box12112_24_gram627_run : box12112_24_gram626_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram627_run0 :=
  box12112_24_gram627_run0_eq

def box12112_24_gram627 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram627_checked : box12112_24_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram626_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram627_run (by decide +kernel)

private def box12112_24_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram626_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_24_gram628_run0 : Option (Grid 12) := box12112_24_gram628_run0Rows.map Grid.ofRows
private theorem box12112_24_gram628_run0_eq : (box12112_24_gram626_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632)) = box12112_24_gram628_run0 := by decide +kernel

private theorem box12112_24_gram628_run : box12112_24_gram626_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632) = box12112_24_gram628_run0 :=
  box12112_24_gram628_run0_eq

private def box12112_24_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram628_run0 0 0 2 3 (35672891609544) false).map Grid.toRows)
private def box12112_24_gram628_left : Option (Grid 12) := box12112_24_gram628_leftRows.map Grid.ofRows
private theorem box12112_24_gram628_left_eq : splitChild? row12112Orientation.signs box12112_24_gram628_run0 0 0 2 3 (35672891609544) false = box12112_24_gram628_left := by decide +kernel

private def box12112_24_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram628_run0 0 0 2 3 (35672891609544) true).map Grid.toRows)
private def box12112_24_gram628_right : Option (Grid 12) := box12112_24_gram628_rightRows.map Grid.ofRows
private theorem box12112_24_gram628_right_eq : splitChild? row12112Orientation.signs box12112_24_gram628_run0 0 0 2 3 (35672891609544) true = box12112_24_gram628_right := by decide +kernel

private def box12112_24_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram628_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743264327132743142318130431042967285926543b264514251405154bab372917280627532b43271324251431054ba958692868673b563b263b372506276324051421054ba7283b563b26351635382b372653281326132513260322130))).map Grid.toRows)
private def box12112_24_gram629_run0 : Option (Grid 12) := box12112_24_gram629_run0Rows.map Grid.ofRows
private theorem box12112_24_gram629_run0_eq : (box12112_24_gram628_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743264327132743142318130431042967285926543b264514251405154bab372917280627532b43271324251431054ba958692868673b563b263b372506276324051421054ba7283b563b26351635382b372653281326132513260322130)) = box12112_24_gram629_run0 := by decide +kernel

private def box12112_24_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram629_run0.bind (run row12112Orientation.signs 20 0x81966194917474b2b432743264327132743142318130431042967285926543b264514251405154ba))).map Grid.toRows)
private def box12112_24_gram629_run32 : Option (Grid 12) := box12112_24_gram629_run32Rows.map Grid.ofRows
private theorem box12112_24_gram629_run32_eq : (box12112_24_gram629_run0.bind (run row12112Orientation.signs 20 0x81966194917474b2b432743264327132743142318130431042967285926543b264514251405154ba)) = box12112_24_gram629_run32 := by decide +kernel

private theorem box12112_24_gram629_run : box12112_24_gram628_left.bind (run row12112Orientation.signs 52 0x81966194917474b2b432743264327132743142318130431042967285926543b264514251405154bab372917280627532b43271324251431054ba958692868673b563b263b372506276324051421054ba7283b563b26351635382b372653281326132513260322130) = box12112_24_gram629_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x81966194917474b2b432743264327132743142318130431042967285926543b264514251405154bab372917280627532b43271324251431054ba958692868673b563b263b372506276324051421054ba7283b563b26351635382b372653281326132513260322130 box12112_24_gram629_run0_eq (box12112_24_gram629_run32_eq)

def box12112_24_gram629 : Tree 12 := .close 52 0x81966194917474b2b432743264327132743142318130431042967285926543b264514251405154bab372917280627532b43271324251431054ba958692868673b563b263b372506276324051421054ba7283b563b26351635382b372653281326132513260322130
private theorem box12112_24_gram629_checked : box12112_24_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram628_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram629_run (by decide +kernel)

private def box12112_24_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram628_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram630_run0 : Option (Grid 12) := box12112_24_gram630_run0Rows.map Grid.ofRows
private theorem box12112_24_gram630_run0_eq : (box12112_24_gram628_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram630_run0 := by decide +kernel

private theorem box12112_24_gram630_run : box12112_24_gram628_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram630_run0 :=
  box12112_24_gram630_run0_eq

def box12112_24_gram630 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram630_checked : box12112_24_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram628_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram630_run (by decide +kernel)

def box12112_24_gram628 : Tree 12 := .split 12 0xb263b372b263b372b263b37272857563b263768350828632 2 3 (35672891609544) box12112_24_gram629 box12112_24_gram630
private theorem box12112_24_gram628_checked : box12112_24_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram626_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram628_run box12112_24_gram628_left_eq box12112_24_gram628_right_eq box12112_24_gram629_checked box12112_24_gram630_checked

def box12112_24_gram626 : Tree 12 := .split 1 0x6532 2 8 (-174315018758165) box12112_24_gram627 box12112_24_gram628
private theorem box12112_24_gram626_checked : box12112_24_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram625_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram626_run box12112_24_gram626_left_eq box12112_24_gram626_right_eq box12112_24_gram627_checked box12112_24_gram628_checked

private def box12112_24_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram625_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram631_run0 : Option (Grid 12) := box12112_24_gram631_run0Rows.map Grid.ofRows
private theorem box12112_24_gram631_run0_eq : (box12112_24_gram625_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram631_run0 := by decide +kernel

private theorem box12112_24_gram631_run : box12112_24_gram625_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram631_run0 :=
  box12112_24_gram631_run0_eq

private def box12112_24_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram631_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram631_left : Option (Grid 12) := box12112_24_gram631_leftRows.map Grid.ofRows
private theorem box12112_24_gram631_left_eq : splitChild? row12112Orientation.signs box12112_24_gram631_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram631_left := by decide +kernel

private def box12112_24_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram631_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram631_right : Option (Grid 12) := box12112_24_gram631_rightRows.map Grid.ofRows
private theorem box12112_24_gram631_right_eq : splitChild? row12112Orientation.signs box12112_24_gram631_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram631_right := by decide +kernel

private def box12112_24_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram631_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram632_run0 : Option (Grid 12) := box12112_24_gram632_run0Rows.map Grid.ofRows
private theorem box12112_24_gram632_run0_eq : (box12112_24_gram631_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram632_run0 := by decide +kernel

private theorem box12112_24_gram632_run : box12112_24_gram631_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram632_run0 :=
  box12112_24_gram632_run0_eq

def box12112_24_gram632 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram632_checked : box12112_24_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram631_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram632_run (by decide +kernel)

private def box12112_24_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram631_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b2637683538250828632))).map Grid.toRows)
private def box12112_24_gram633_run0 : Option (Grid 12) := box12112_24_gram633_run0Rows.map Grid.ofRows
private theorem box12112_24_gram633_run0_eq : (box12112_24_gram631_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b2637683538250828632)) = box12112_24_gram633_run0 := by decide +kernel

private theorem box12112_24_gram633_run : box12112_24_gram631_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b2637683538250828632) = box12112_24_gram633_run0 :=
  box12112_24_gram633_run0_eq

private def box12112_24_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram633_run0 0 0 2 3 (35672891609544) false).map Grid.toRows)
private def box12112_24_gram633_left : Option (Grid 12) := box12112_24_gram633_leftRows.map Grid.ofRows
private theorem box12112_24_gram633_left_eq : splitChild? row12112Orientation.signs box12112_24_gram633_run0 0 0 2 3 (35672891609544) false = box12112_24_gram633_left := by decide +kernel

private def box12112_24_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram633_run0 0 0 2 3 (35672891609544) true).map Grid.toRows)
private def box12112_24_gram633_right : Option (Grid 12) := box12112_24_gram633_rightRows.map Grid.ofRows
private theorem box12112_24_gram633_right_eq : splitChild? row12112Orientation.signs box12112_24_gram633_run0 0 0 2 3 (35672891609544) true = box12112_24_gram633_right := by decide +kernel

private def box12112_24_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram633_left.bind (run row12112Orientation.signs 32 0x319881966194917474b2b4327432743164314231431042969265b26343b2b37291729362b4327132645142514051431054ba9586928672858673b563b263b37276327532b43242514051431054ba7285b563b263b372753265324051421054ba72857283b5637563b26351635382b37250628632653281326132513260322130))).map Grid.toRows)
private def box12112_24_gram634_run0 : Option (Grid 12) := box12112_24_gram634_run0Rows.map Grid.ofRows
private theorem box12112_24_gram634_run0_eq : (box12112_24_gram633_left.bind (run row12112Orientation.signs 32 0x319881966194917474b2b4327432743164314231431042969265b26343b2b37291729362b4327132645142514051431054ba9586928672858673b563b263b37276327532b43242514051431054ba7285b563b263b372753265324051421054ba72857283b5637563b26351635382b37250628632653281326132513260322130)) = box12112_24_gram634_run0 := by decide +kernel

private def box12112_24_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram634_run0.bind (run row12112Orientation.signs 32 0x319881966194917474b2b4327432743164314231431042969265b26343b2b37291729362b4327132645142514051431054ba9586928672858673b563b263b372))).map Grid.toRows)
private def box12112_24_gram634_run32 : Option (Grid 12) := box12112_24_gram634_run32Rows.map Grid.ofRows
private theorem box12112_24_gram634_run32_eq : (box12112_24_gram634_run0.bind (run row12112Orientation.signs 32 0x319881966194917474b2b4327432743164314231431042969265b26343b2b37291729362b4327132645142514051431054ba9586928672858673b563b263b372)) = box12112_24_gram634_run32 := by decide +kernel

private theorem box12112_24_gram634_run : box12112_24_gram633_left.bind (run row12112Orientation.signs 64 0x319881966194917474b2b4327432743164314231431042969265b26343b2b37291729362b4327132645142514051431054ba9586928672858673b563b263b37276327532b43242514051431054ba7285b563b263b372753265324051421054ba72857283b5637563b26351635382b37250628632653281326132513260322130) = box12112_24_gram634_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x319881966194917474b2b4327432743164314231431042969265b26343b2b37291729362b4327132645142514051431054ba9586928672858673b563b263b37276327532b43242514051431054ba7285b563b263b372753265324051421054ba72857283b5637563b26351635382b37250628632653281326132513260322130 box12112_24_gram634_run0_eq (box12112_24_gram634_run32_eq)

def box12112_24_gram634 : Tree 12 := .close 64 0x319881966194917474b2b4327432743164314231431042969265b26343b2b37291729362b4327132645142514051431054ba9586928672858673b563b263b37276327532b43242514051431054ba7285b563b263b372753265324051421054ba72857283b5637563b26351635382b37250628632653281326132513260322130
private theorem box12112_24_gram634_checked : box12112_24_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram633_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram634_run (by decide +kernel)

private def box12112_24_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram633_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram635_run0 : Option (Grid 12) := box12112_24_gram635_run0Rows.map Grid.ofRows
private theorem box12112_24_gram635_run0_eq : (box12112_24_gram633_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram635_run0 := by decide +kernel

private theorem box12112_24_gram635_run : box12112_24_gram633_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram635_run0 :=
  box12112_24_gram635_run0_eq

def box12112_24_gram635 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram635_checked : box12112_24_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram633_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram635_run (by decide +kernel)

def box12112_24_gram633 : Tree 12 := .split 13 0xb263b372b263b372b263b37272857563b2637683538250828632 2 3 (35672891609544) box12112_24_gram634 box12112_24_gram635
private theorem box12112_24_gram633_checked : box12112_24_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram631_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram633_run box12112_24_gram633_left_eq box12112_24_gram633_right_eq box12112_24_gram634_checked box12112_24_gram635_checked

def box12112_24_gram631 : Tree 12 := .split 1 0x6532 2 8 (-174315018758165) box12112_24_gram632 box12112_24_gram633
private theorem box12112_24_gram631_checked : box12112_24_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram625_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram631_run box12112_24_gram631_left_eq box12112_24_gram631_right_eq box12112_24_gram632_checked box12112_24_gram633_checked

def box12112_24_gram625 : Tree 12 := .split 0 0x0 3 6 (31084252076401) box12112_24_gram626 box12112_24_gram631
private theorem box12112_24_gram625_checked : box12112_24_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram624_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram625_run box12112_24_gram625_left_eq box12112_24_gram625_right_eq box12112_24_gram626_checked box12112_24_gram631_checked

private def box12112_24_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram624_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram636_run0 : Option (Grid 12) := box12112_24_gram636_run0Rows.map Grid.ofRows
private theorem box12112_24_gram636_run0_eq : (box12112_24_gram624_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram636_run0 := by decide +kernel

private theorem box12112_24_gram636_run : box12112_24_gram624_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram636_run0 :=
  box12112_24_gram636_run0_eq

def box12112_24_gram636 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram636_checked : box12112_24_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram624_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram636_run (by decide +kernel)

def box12112_24_gram624 : Tree 12 := .split 0 0x0 2 3 (44757621734630) box12112_24_gram625 box12112_24_gram636
private theorem box12112_24_gram624_checked : box12112_24_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram622_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram624_run box12112_24_gram624_left_eq box12112_24_gram624_right_eq box12112_24_gram625_checked box12112_24_gram636_checked

def box12112_24_gram622 : Tree 12 := .split 0 0x0 2 8 (-185678623163834) box12112_24_gram623 box12112_24_gram624
private theorem box12112_24_gram622_checked : box12112_24_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram621_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram622_run box12112_24_gram622_left_eq box12112_24_gram622_right_eq box12112_24_gram623_checked box12112_24_gram624_checked

private theorem box12112_24_gram637_run : box12112_24_gram621_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram621_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram621_right

private def box12112_24_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram621_right 0 0 2 8 (-185678623163834) false).map Grid.toRows)
private def box12112_24_gram637_left : Option (Grid 12) := box12112_24_gram637_leftRows.map Grid.ofRows
private theorem box12112_24_gram637_left_eq : splitChild? row12112Orientation.signs box12112_24_gram621_right 0 0 2 8 (-185678623163834) false = box12112_24_gram637_left := by decide +kernel

private def box12112_24_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram621_right 0 0 2 8 (-185678623163834) true).map Grid.toRows)
private def box12112_24_gram637_right : Option (Grid 12) := box12112_24_gram637_rightRows.map Grid.ofRows
private theorem box12112_24_gram637_right_eq : splitChild? row12112Orientation.signs box12112_24_gram621_right 0 0 2 8 (-185678623163834) true = box12112_24_gram637_right := by decide +kernel

private def box12112_24_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram637_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram638_run0 : Option (Grid 12) := box12112_24_gram638_run0Rows.map Grid.ofRows
private theorem box12112_24_gram638_run0_eq : (box12112_24_gram637_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram638_run0 := by decide +kernel

private theorem box12112_24_gram638_run : box12112_24_gram637_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram638_run0 :=
  box12112_24_gram638_run0_eq

def box12112_24_gram638 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram638_checked : box12112_24_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram637_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram638_run (by decide +kernel)

private theorem box12112_24_gram639_run : box12112_24_gram637_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram637_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram637_right

private def box12112_24_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram637_right 0 0 2 3 (44240235362232) false).map Grid.toRows)
private def box12112_24_gram639_left : Option (Grid 12) := box12112_24_gram639_leftRows.map Grid.ofRows
private theorem box12112_24_gram639_left_eq : splitChild? row12112Orientation.signs box12112_24_gram637_right 0 0 2 3 (44240235362232) false = box12112_24_gram639_left := by decide +kernel

private def box12112_24_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram637_right 0 0 2 3 (44240235362232) true).map Grid.toRows)
private def box12112_24_gram639_right : Option (Grid 12) := box12112_24_gram639_rightRows.map Grid.ofRows
private theorem box12112_24_gram639_right_eq : splitChild? row12112Orientation.signs box12112_24_gram637_right 0 0 2 3 (44240235362232) true = box12112_24_gram639_right := by decide +kernel

private def box12112_24_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram639_left.bind (run row12112Orientation.signs 5 0x7283b173516265322130))).map Grid.toRows)
private def box12112_24_gram640_run0 : Option (Grid 12) := box12112_24_gram640_run0Rows.map Grid.ofRows
private theorem box12112_24_gram640_run0_eq : (box12112_24_gram639_left.bind (run row12112Orientation.signs 5 0x7283b173516265322130)) = box12112_24_gram640_run0 := by decide +kernel

private theorem box12112_24_gram640_run : box12112_24_gram639_left.bind (run row12112Orientation.signs 5 0x7283b173516265322130) = box12112_24_gram640_run0 :=
  box12112_24_gram640_run0_eq

private def box12112_24_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram640_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram640_left : Option (Grid 12) := box12112_24_gram640_leftRows.map Grid.ofRows
private theorem box12112_24_gram640_left_eq : splitChild? row12112Orientation.signs box12112_24_gram640_run0 0 0 3 6 (54727129396237) false = box12112_24_gram640_left := by decide +kernel

private def box12112_24_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram640_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram640_right : Option (Grid 12) := box12112_24_gram640_rightRows.map Grid.ofRows
private theorem box12112_24_gram640_right_eq : splitChild? row12112Orientation.signs box12112_24_gram640_run0 0 0 3 6 (54727129396237) true = box12112_24_gram640_right := by decide +kernel

private theorem box12112_24_gram641_run : box12112_24_gram640_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram640_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram640_left

private def box12112_24_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram640_left 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram641_left : Option (Grid 12) := box12112_24_gram641_leftRows.map Grid.ofRows
private theorem box12112_24_gram641_left_eq : splitChild? row12112Orientation.signs box12112_24_gram640_left 0 0 2 8 (-174315018758165) false = box12112_24_gram641_left := by decide +kernel

private def box12112_24_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram640_left 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram641_right : Option (Grid 12) := box12112_24_gram641_rightRows.map Grid.ofRows
private theorem box12112_24_gram641_right_eq : splitChild? row12112Orientation.signs box12112_24_gram640_left 0 0 2 8 (-174315018758165) true = box12112_24_gram641_right := by decide +kernel

private def box12112_24_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram641_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram642_run0 : Option (Grid 12) := box12112_24_gram642_run0Rows.map Grid.ofRows
private theorem box12112_24_gram642_run0_eq : (box12112_24_gram641_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram642_run0 := by decide +kernel

private theorem box12112_24_gram642_run : box12112_24_gram641_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram642_run0 :=
  box12112_24_gram642_run0_eq

def box12112_24_gram642 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram642_checked : box12112_24_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram641_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram642_run (by decide +kernel)

private def box12112_24_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram641_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b2636532768353825082b3728632))).map Grid.toRows)
private def box12112_24_gram643_run0 : Option (Grid 12) := box12112_24_gram643_run0Rows.map Grid.ofRows
private theorem box12112_24_gram643_run0_eq : (box12112_24_gram641_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b2636532768353825082b3728632)) = box12112_24_gram643_run0 := by decide +kernel

private theorem box12112_24_gram643_run : box12112_24_gram641_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b37272857563b2636532768353825082b3728632) = box12112_24_gram643_run0 :=
  box12112_24_gram643_run0_eq

private def box12112_24_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram643_run0 0 0 2 3 (35414198423345) false).map Grid.toRows)
private def box12112_24_gram643_left : Option (Grid 12) := box12112_24_gram643_leftRows.map Grid.ofRows
private theorem box12112_24_gram643_left_eq : splitChild? row12112Orientation.signs box12112_24_gram643_run0 0 0 2 3 (35414198423345) false = box12112_24_gram643_left := by decide +kernel

private def box12112_24_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram643_run0 0 0 2 3 (35414198423345) true).map Grid.toRows)
private def box12112_24_gram643_right : Option (Grid 12) := box12112_24_gram643_rightRows.map Grid.ofRows
private theorem box12112_24_gram643_right_eq : splitChild? row12112Orientation.signs box12112_24_gram643_run0 0 0 2 3 (35414198423345) true = box12112_24_gram643_right := by decide +kernel

private def box12112_24_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram643_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a3414310a3b843b2b372a3524251405154baa2b8a3b6a8b5a285b563b263a6b2b372a152b832b4324310a2b8a8b5a2857285b563b263b372b8327532653242514051421054baa8b572857283b5637563b263516376b25382b372b832653261322130))).map Grid.toRows)
private def box12112_24_gram644_run0 : Option (Grid 12) := box12112_24_gram644_run0Rows.map Grid.ofRows
private theorem box12112_24_gram644_run0_eq : (box12112_24_gram643_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a3414310a3b843b2b372a3524251405154baa2b8a3b6a8b5a285b563b263a6b2b372a152b832b4324310a2b8a8b5a2857285b563b263b372b8327532653242514051421054baa8b572857283b5637563b263516376b25382b372b832653261322130)) = box12112_24_gram644_run0 := by decide +kernel

private def box12112_24_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram644_run0.bind (run row12112Orientation.signs 22 0x51bab1a4b432b132a132a3414310a3b843b2b372a3524251405154baa2b8a3b6a8b5a285b563b263a6b2b372))).map Grid.toRows)
private def box12112_24_gram644_run32 : Option (Grid 12) := box12112_24_gram644_run32Rows.map Grid.ofRows
private theorem box12112_24_gram644_run32_eq : (box12112_24_gram644_run0.bind (run row12112Orientation.signs 22 0x51bab1a4b432b132a132a3414310a3b843b2b372a3524251405154baa2b8a3b6a8b5a285b563b263a6b2b372)) = box12112_24_gram644_run32 := by decide +kernel

private theorem box12112_24_gram644_run : box12112_24_gram643_left.bind (run row12112Orientation.signs 54 0x51bab1a4b432b132a132a3414310a3b843b2b372a3524251405154baa2b8a3b6a8b5a285b563b263a6b2b372a152b832b4324310a2b8a8b5a2857285b563b263b372b8327532653242514051421054baa8b572857283b5637563b263516376b25382b372b832653261322130) = box12112_24_gram644_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x51bab1a4b432b132a132a3414310a3b843b2b372a3524251405154baa2b8a3b6a8b5a285b563b263a6b2b372a152b832b4324310a2b8a8b5a2857285b563b263b372b8327532653242514051421054baa8b572857283b5637563b263516376b25382b372b832653261322130 box12112_24_gram644_run0_eq (box12112_24_gram644_run32_eq)

def box12112_24_gram644 : Tree 12 := .close 54 0x51bab1a4b432b132a132a3414310a3b843b2b372a3524251405154baa2b8a3b6a8b5a285b563b263a6b2b372a152b832b4324310a2b8a8b5a2857285b563b263b372b8327532653242514051421054baa8b572857283b5637563b263516376b25382b372b832653261322130
private theorem box12112_24_gram644_checked : box12112_24_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram643_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram644_run (by decide +kernel)

private def box12112_24_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram643_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram645_run0 : Option (Grid 12) := box12112_24_gram645_run0Rows.map Grid.ofRows
private theorem box12112_24_gram645_run0_eq : (box12112_24_gram643_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram645_run0 := by decide +kernel

private theorem box12112_24_gram645_run : box12112_24_gram643_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram645_run0 :=
  box12112_24_gram645_run0_eq

def box12112_24_gram645 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram645_checked : box12112_24_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram643_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram645_run (by decide +kernel)

def box12112_24_gram643 : Tree 12 := .split 15 0xb263b372b263b372b263b37272857563b2636532768353825082b3728632 2 3 (35414198423345) box12112_24_gram644 box12112_24_gram645
private theorem box12112_24_gram643_checked : box12112_24_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram641_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram643_run box12112_24_gram643_left_eq box12112_24_gram643_right_eq box12112_24_gram644_checked box12112_24_gram645_checked

def box12112_24_gram641 : Tree 12 := .split 0 0x0 2 8 (-174315018758165) box12112_24_gram642 box12112_24_gram643
private theorem box12112_24_gram641_checked : box12112_24_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram640_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram641_run box12112_24_gram641_left_eq box12112_24_gram641_right_eq box12112_24_gram642_checked box12112_24_gram643_checked

private def box12112_24_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram640_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_24_gram646_run0 : Option (Grid 12) := box12112_24_gram646_run0Rows.map Grid.ofRows
private theorem box12112_24_gram646_run0_eq : (box12112_24_gram640_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_24_gram646_run0 := by decide +kernel

private theorem box12112_24_gram646_run : box12112_24_gram640_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_24_gram646_run0 :=
  box12112_24_gram646_run0_eq

private def box12112_24_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram646_run0 0 0 2 8 (-174315018758165) false).map Grid.toRows)
private def box12112_24_gram646_left : Option (Grid 12) := box12112_24_gram646_leftRows.map Grid.ofRows
private theorem box12112_24_gram646_left_eq : splitChild? row12112Orientation.signs box12112_24_gram646_run0 0 0 2 8 (-174315018758165) false = box12112_24_gram646_left := by decide +kernel

private def box12112_24_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram646_run0 0 0 2 8 (-174315018758165) true).map Grid.toRows)
private def box12112_24_gram646_right : Option (Grid 12) := box12112_24_gram646_rightRows.map Grid.ofRows
private theorem box12112_24_gram646_right_eq : splitChild? row12112Orientation.signs box12112_24_gram646_run0 0 0 2 8 (-174315018758165) true = box12112_24_gram646_right := by decide +kernel

private def box12112_24_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram646_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_24_gram647_run0 : Option (Grid 12) := box12112_24_gram647_run0Rows.map Grid.ofRows
private theorem box12112_24_gram647_run0_eq : (box12112_24_gram646_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_24_gram647_run0 := by decide +kernel

private theorem box12112_24_gram647_run : box12112_24_gram646_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_24_gram647_run0 :=
  box12112_24_gram647_run0_eq

def box12112_24_gram647 : Tree 12 := .close 1 0x8120
private theorem box12112_24_gram647_checked : box12112_24_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram646_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram647_run (by decide +kernel)

private def box12112_24_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram646_right.bind (run row12112Orientation.signs 16 0xb263b372a28572857563b26376b2b372b263b37272857563b263516350827632))).map Grid.toRows)
private def box12112_24_gram648_run0 : Option (Grid 12) := box12112_24_gram648_run0Rows.map Grid.ofRows
private theorem box12112_24_gram648_run0_eq : (box12112_24_gram646_right.bind (run row12112Orientation.signs 16 0xb263b372a28572857563b26376b2b372b263b37272857563b263516350827632)) = box12112_24_gram648_run0 := by decide +kernel

private theorem box12112_24_gram648_run : box12112_24_gram646_right.bind (run row12112Orientation.signs 16 0xb263b372a28572857563b26376b2b372b263b37272857563b263516350827632) = box12112_24_gram648_run0 :=
  box12112_24_gram648_run0_eq

private def box12112_24_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram648_run0 0 0 2 3 (35414198423345) false).map Grid.toRows)
private def box12112_24_gram648_left : Option (Grid 12) := box12112_24_gram648_leftRows.map Grid.ofRows
private theorem box12112_24_gram648_left_eq : splitChild? row12112Orientation.signs box12112_24_gram648_run0 0 0 2 3 (35414198423345) false = box12112_24_gram648_left := by decide +kernel

private def box12112_24_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram648_run0 0 0 2 3 (35414198423345) true).map Grid.toRows)
private def box12112_24_gram648_right : Option (Grid 12) := box12112_24_gram648_rightRows.map Grid.ofRows
private theorem box12112_24_gram648_right_eq : splitChild? row12112Orientation.signs box12112_24_gram648_run0 0 0 2 3 (35414198423345) true = box12112_24_gram648_right := by decide +kernel

private def box12112_24_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram648_left.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b5a2857285b873b5637563b263b372b362a352a1524051421054baa2b8a3b6a8b5b873b563b26351635063a6b25382b372b362653251322130))).map Grid.toRows)
private def box12112_24_gram649_run0 : Option (Grid 12) := box12112_24_gram649_run0Rows.map Grid.ofRows
private theorem box12112_24_gram649_run0_eq : (box12112_24_gram648_left.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b5a2857285b873b5637563b263b372b362a352a1524051421054baa2b8a3b6a8b5b873b563b26351635063a6b25382b372b362653251322130)) = box12112_24_gram649_run0 := by decide +kernel

private def box12112_24_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram649_run0.bind (run row12112Orientation.signs 10 0x51bab1a4b563b372b432b132a1324251431054ba))).map Grid.toRows)
private def box12112_24_gram649_run32 : Option (Grid 12) := box12112_24_gram649_run32Rows.map Grid.ofRows
private theorem box12112_24_gram649_run32_eq : (box12112_24_gram649_run0.bind (run row12112Orientation.signs 10 0x51bab1a4b563b372b432b132a1324251431054ba)) = box12112_24_gram649_run32 := by decide +kernel

private theorem box12112_24_gram649_run : box12112_24_gram648_left.bind (run row12112Orientation.signs 42 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b5a2857285b873b5637563b263b372b362a352a1524051421054baa2b8a3b6a8b5b873b563b26351635063a6b25382b372b362653251322130) = box12112_24_gram649_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b5a2857285b873b5637563b263b372b362a352a1524051421054baa2b8a3b6a8b5b873b563b26351635063a6b25382b372b362653251322130 box12112_24_gram649_run0_eq (box12112_24_gram649_run32_eq)

def box12112_24_gram649 : Tree 12 := .close 42 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b5a2857285b873b5637563b263b372b362a352a1524051421054baa2b8a3b6a8b5b873b563b26351635063a6b25382b372b362653251322130
private theorem box12112_24_gram649_checked : box12112_24_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram648_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram649_run (by decide +kernel)

private def box12112_24_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram648_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram650_run0 : Option (Grid 12) := box12112_24_gram650_run0Rows.map Grid.ofRows
private theorem box12112_24_gram650_run0_eq : (box12112_24_gram648_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram650_run0 := by decide +kernel

private theorem box12112_24_gram650_run : box12112_24_gram648_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram650_run0 :=
  box12112_24_gram650_run0_eq

def box12112_24_gram650 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram650_checked : box12112_24_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram648_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram650_run (by decide +kernel)

def box12112_24_gram648 : Tree 12 := .split 16 0xb263b372a28572857563b26376b2b372b263b37272857563b263516350827632 2 3 (35414198423345) box12112_24_gram649 box12112_24_gram650
private theorem box12112_24_gram648_checked : box12112_24_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram646_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram648_run box12112_24_gram648_left_eq box12112_24_gram648_right_eq box12112_24_gram649_checked box12112_24_gram650_checked

def box12112_24_gram646 : Tree 12 := .split 1 0x6132 2 8 (-174315018758165) box12112_24_gram647 box12112_24_gram648
private theorem box12112_24_gram646_checked : box12112_24_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram640_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram646_run box12112_24_gram646_left_eq box12112_24_gram646_right_eq box12112_24_gram647_checked box12112_24_gram648_checked

def box12112_24_gram640 : Tree 12 := .split 5 0x7283b173516265322130 3 6 (54727129396237) box12112_24_gram641 box12112_24_gram646
private theorem box12112_24_gram640_checked : box12112_24_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram639_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram640_run box12112_24_gram640_left_eq box12112_24_gram640_right_eq box12112_24_gram641_checked box12112_24_gram646_checked

private def box12112_24_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram639_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram651_run0 : Option (Grid 12) := box12112_24_gram651_run0Rows.map Grid.ofRows
private theorem box12112_24_gram651_run0_eq : (box12112_24_gram639_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram651_run0 := by decide +kernel

private theorem box12112_24_gram651_run : box12112_24_gram639_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram651_run0 :=
  box12112_24_gram651_run0_eq

def box12112_24_gram651 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram651_checked : box12112_24_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram639_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram651_run (by decide +kernel)

def box12112_24_gram639 : Tree 12 := .split 0 0x0 2 3 (44240235362232) box12112_24_gram640 box12112_24_gram651
private theorem box12112_24_gram639_checked : box12112_24_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram637_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram639_run box12112_24_gram639_left_eq box12112_24_gram639_right_eq box12112_24_gram640_checked box12112_24_gram651_checked

def box12112_24_gram637 : Tree 12 := .split 0 0x0 2 8 (-185678623163834) box12112_24_gram638 box12112_24_gram639
private theorem box12112_24_gram637_checked : box12112_24_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram621_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram637_run box12112_24_gram637_left_eq box12112_24_gram637_right_eq box12112_24_gram638_checked box12112_24_gram639_checked

def box12112_24_gram621 : Tree 12 := .split 0 0x0 3 6 (42905690736319) box12112_24_gram622 box12112_24_gram637
theorem box12112_24_gram621_checked : box12112_24_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram620_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram621_run box12112_24_gram621_left_eq box12112_24_gram621_right_eq box12112_24_gram622_checked box12112_24_gram637_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
