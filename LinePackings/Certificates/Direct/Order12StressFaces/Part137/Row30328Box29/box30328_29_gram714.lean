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
private def box30328_29_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram713_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_29_gram714_run0 : Option (Grid 12) := box30328_29_gram714_run0Rows.map Grid.ofRows
private theorem box30328_29_gram714_run0_eq : (box30328_29_gram713_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_29_gram714_run0 := by decide +kernel

private theorem box30328_29_gram714_run : box30328_29_gram713_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_29_gram714_run0 :=
  box30328_29_gram714_run0_eq

private def box30328_29_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram714_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram714_left : Option (Grid 12) := box30328_29_gram714_leftRows.map Grid.ofRows
private theorem box30328_29_gram714_left_eq : splitChild? row30328Orientation.signs box30328_29_gram714_run0 0 0 0 5 (141828560338006) false = box30328_29_gram714_left := by decide +kernel

private def box30328_29_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram714_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram714_right : Option (Grid 12) := box30328_29_gram714_rightRows.map Grid.ofRows
private theorem box30328_29_gram714_right_eq : splitChild? row30328Orientation.signs box30328_29_gram714_run0 0 0 0 5 (141828560338006) true = box30328_29_gram714_right := by decide +kernel

private def box30328_29_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram714_left.bind (run row30328Orientation.signs 5 0x637232a0a0b5a372b052))).map Grid.toRows)
private def box30328_29_gram715_run0 : Option (Grid 12) := box30328_29_gram715_run0Rows.map Grid.ofRows
private theorem box30328_29_gram715_run0_eq : (box30328_29_gram714_left.bind (run row30328Orientation.signs 5 0x637232a0a0b5a372b052)) = box30328_29_gram715_run0 := by decide +kernel

private theorem box30328_29_gram715_run : box30328_29_gram714_left.bind (run row30328Orientation.signs 5 0x637232a0a0b5a372b052) = box30328_29_gram715_run0 :=
  box30328_29_gram715_run0_eq

private def box30328_29_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram715_run0 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram715_left : Option (Grid 12) := box30328_29_gram715_leftRows.map Grid.ofRows
private theorem box30328_29_gram715_left_eq : splitChild? row30328Orientation.signs box30328_29_gram715_run0 0 0 0 7 (141828560338006) false = box30328_29_gram715_left := by decide +kernel

private def box30328_29_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram715_run0 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram715_right : Option (Grid 12) := box30328_29_gram715_rightRows.map Grid.ofRows
private theorem box30328_29_gram715_right_eq : splitChild? row30328Orientation.signs box30328_29_gram715_run0 0 0 0 7 (141828560338006) true = box30328_29_gram715_right := by decide +kernel

private def box30328_29_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram715_left.bind (run row30328Orientation.signs 1 0x6572))).map Grid.toRows)
private def box30328_29_gram716_run0 : Option (Grid 12) := box30328_29_gram716_run0Rows.map Grid.ofRows
private theorem box30328_29_gram716_run0_eq : (box30328_29_gram715_left.bind (run row30328Orientation.signs 1 0x6572)) = box30328_29_gram716_run0 := by decide +kernel

private theorem box30328_29_gram716_run : box30328_29_gram715_left.bind (run row30328Orientation.signs 1 0x6572) = box30328_29_gram716_run0 :=
  box30328_29_gram716_run0_eq

private def box30328_29_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram716_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram716_left : Option (Grid 12) := box30328_29_gram716_leftRows.map Grid.ofRows
private theorem box30328_29_gram716_left_eq : splitChild? row30328Orientation.signs box30328_29_gram716_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram716_left := by decide +kernel

private def box30328_29_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram716_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram716_right : Option (Grid 12) := box30328_29_gram716_rightRows.map Grid.ofRows
private theorem box30328_29_gram716_right_eq : splitChild? row30328Orientation.signs box30328_29_gram716_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram716_right := by decide +kernel

private def box30328_29_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram716_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram717_run0 : Option (Grid 12) := box30328_29_gram717_run0Rows.map Grid.ofRows
private theorem box30328_29_gram717_run0_eq : (box30328_29_gram716_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram717_run0 := by decide +kernel

private theorem box30328_29_gram717_run : box30328_29_gram716_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram717_run0 :=
  box30328_29_gram717_run0_eq

def box30328_29_gram717 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram717_checked : box30328_29_gram717.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram716_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram717_run (by decide +kernel)

private def box30328_29_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram716_right.bind (run row30328Orientation.signs 4 0xb2a7a8b5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram718_run0 : Option (Grid 12) := box30328_29_gram718_run0Rows.map Grid.ofRows
private theorem box30328_29_gram718_run0_eq : (box30328_29_gram716_right.bind (run row30328Orientation.signs 4 0xb2a7a8b5b0a5ba75)) = box30328_29_gram718_run0 := by decide +kernel

private theorem box30328_29_gram718_run : box30328_29_gram716_right.bind (run row30328Orientation.signs 4 0xb2a7a8b5b0a5ba75) = box30328_29_gram718_run0 :=
  box30328_29_gram718_run0_eq

private def box30328_29_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram718_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram718_left : Option (Grid 12) := box30328_29_gram718_leftRows.map Grid.ofRows
private theorem box30328_29_gram718_left_eq : splitChild? row30328Orientation.signs box30328_29_gram718_run0 0 0 0 5 (130578416770589) false = box30328_29_gram718_left := by decide +kernel

private def box30328_29_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram718_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram718_right : Option (Grid 12) := box30328_29_gram718_rightRows.map Grid.ofRows
private theorem box30328_29_gram718_right_eq : splitChild? row30328Orientation.signs box30328_29_gram718_run0 0 0 0 5 (130578416770589) true = box30328_29_gram718_right := by decide +kernel

private def box30328_29_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram718_left.bind (run row30328Orientation.signs 30 0xa0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0b052b210b073b3a0a37232a0a0b5b0526052b2106572a372327072502150))).map Grid.toRows)
private def box30328_29_gram719_run0 : Option (Grid 12) := box30328_29_gram719_run0Rows.map Grid.ofRows
private theorem box30328_29_gram719_run0_eq : (box30328_29_gram718_left.bind (run row30328Orientation.signs 30 0xa0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0b052b210b073b3a0a37232a0a0b5b0526052b2106572a372327072502150)) = box30328_29_gram719_run0 := by decide +kernel

private theorem box30328_29_gram719_run : box30328_29_gram718_left.bind (run row30328Orientation.signs 30 0xa0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0b052b210b073b3a0a37232a0a0b5b0526052b2106572a372327072502150) = box30328_29_gram719_run0 :=
  box30328_29_gram719_run0_eq

private def box30328_29_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram719_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram719_left : Option (Grid 12) := box30328_29_gram719_leftRows.map Grid.ofRows
private theorem box30328_29_gram719_left_eq : splitChild? row30328Orientation.signs box30328_29_gram719_run0 0 0 0 7 (130578416770589) false = box30328_29_gram719_left := by decide +kernel

private def box30328_29_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram719_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram719_right : Option (Grid 12) := box30328_29_gram719_rightRows.map Grid.ofRows
private theorem box30328_29_gram719_right_eq : splitChild? row30328Orientation.signs box30328_29_gram719_run0 0 0 0 7 (130578416770589) true = box30328_29_gram719_right := by decide +kernel

private def box30328_29_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram719_left.bind (run row30328Orientation.signs 32 0x65838563637053607630652063b86073865363b886538650532063b88073875365b032a06370865053b7b073a372605265b065a0b3a032a0b0736572a372a072b052b3a07250b210))).map Grid.toRows)
private def box30328_29_gram720_run0 : Option (Grid 12) := box30328_29_gram720_run0Rows.map Grid.ofRows
private theorem box30328_29_gram720_run0_eq : (box30328_29_gram719_left.bind (run row30328Orientation.signs 32 0x65838563637053607630652063b86073865363b886538650532063b88073875365b032a06370865053b7b073a372605265b065a0b3a032a0b0736572a372a072b052b3a07250b210)) = box30328_29_gram720_run0 := by decide +kernel

private def box30328_29_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram720_run0.bind (run row30328Orientation.signs 4 0x6583856363705360))).map Grid.toRows)
private def box30328_29_gram720_run32 : Option (Grid 12) := box30328_29_gram720_run32Rows.map Grid.ofRows
private theorem box30328_29_gram720_run32_eq : (box30328_29_gram720_run0.bind (run row30328Orientation.signs 4 0x6583856363705360)) = box30328_29_gram720_run32 := by decide +kernel

private theorem box30328_29_gram720_run : box30328_29_gram719_left.bind (run row30328Orientation.signs 36 0x65838563637053607630652063b86073865363b886538650532063b88073875365b032a06370865053b7b073a372605265b065a0b3a032a0b0736572a372a072b052b3a07250b210) = box30328_29_gram720_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x65838563637053607630652063b86073865363b886538650532063b88073875365b032a06370865053b7b073a372605265b065a0b3a032a0b0736572a372a072b052b3a07250b210 box30328_29_gram720_run0_eq (box30328_29_gram720_run32_eq)

def box30328_29_gram720 : Tree 12 := .close 36 0x65838563637053607630652063b86073865363b886538650532063b88073875365b032a06370865053b7b073a372605265b065a0b3a032a0b0736572a372a072b052b3a07250b210
private theorem box30328_29_gram720_checked : box30328_29_gram720.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram719_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram720_run (by decide +kernel)

private def box30328_29_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram719_right.bind (run row30328Orientation.signs 32 0x817676b58194658398726372537291726172873286b065b0865082507120321082b697a692a680a6b27565a382a38673b0738073a8538753a6726572a372637253723172a072b3527152b052b271537032707250715082307230))).map Grid.toRows)
private def box30328_29_gram721_run0 : Option (Grid 12) := box30328_29_gram721_run0Rows.map Grid.ofRows
private theorem box30328_29_gram721_run0_eq : (box30328_29_gram719_right.bind (run row30328Orientation.signs 32 0x817676b58194658398726372537291726172873286b065b0865082507120321082b697a692a680a6b27565a382a38673b0738073a8538753a6726572a372637253723172a072b3527152b052b271537032707250715082307230)) = box30328_29_gram721_run0 := by decide +kernel

private def box30328_29_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram721_run0.bind (run row30328Orientation.signs 13 0x817676b58194658398726372537291726172873286b065b08650))).map Grid.toRows)
private def box30328_29_gram721_run32 : Option (Grid 12) := box30328_29_gram721_run32Rows.map Grid.ofRows
private theorem box30328_29_gram721_run32_eq : (box30328_29_gram721_run0.bind (run row30328Orientation.signs 13 0x817676b58194658398726372537291726172873286b065b08650)) = box30328_29_gram721_run32 := by decide +kernel

private theorem box30328_29_gram721_run : box30328_29_gram719_right.bind (run row30328Orientation.signs 45 0x817676b58194658398726372537291726172873286b065b0865082507120321082b697a692a680a6b27565a382a38673b0738073a8538753a6726572a372637253723172a072b3527152b052b271537032707250715082307230) = box30328_29_gram721_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x817676b58194658398726372537291726172873286b065b0865082507120321082b697a692a680a6b27565a382a38673b0738073a8538753a6726572a372637253723172a072b3527152b052b271537032707250715082307230 box30328_29_gram721_run0_eq (box30328_29_gram721_run32_eq)

def box30328_29_gram721 : Tree 12 := .close 45 0x817676b58194658398726372537291726172873286b065b0865082507120321082b697a692a680a6b27565a382a38673b0738073a8538753a6726572a372637253723172a072b3527152b052b271537032707250715082307230
private theorem box30328_29_gram721_checked : box30328_29_gram721.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram719_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram721_run (by decide +kernel)

def box30328_29_gram719 : Tree 12 := .split 30 0xa0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b3a0b052b210b073b3a0a37232a0a0b5b0526052b2106572a372327072502150 0 7 (130578416770589) box30328_29_gram720 box30328_29_gram721
private theorem box30328_29_gram719_checked : box30328_29_gram719.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram718_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram719_run box30328_29_gram719_left_eq box30328_29_gram719_right_eq box30328_29_gram720_checked box30328_29_gram721_checked

private def box30328_29_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram718_right.bind (run row30328Orientation.signs 32 0xb08680736073805286b08750825063b882b680b6827380738653875063b880b6b3a063708650605265b065a0b0a5a075807387536572a372b0526052b27153703270725071502150))).map Grid.toRows)
private def box30328_29_gram722_run0 : Option (Grid 12) := box30328_29_gram722_run0Rows.map Grid.ofRows
private theorem box30328_29_gram722_run0_eq : (box30328_29_gram718_right.bind (run row30328Orientation.signs 32 0xb08680736073805286b08750825063b882b680b6827380738653875063b880b6b3a063708650605265b065a0b0a5a075807387536572a372b0526052b27153703270725071502150)) = box30328_29_gram722_run0 := by decide +kernel

private def box30328_29_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram722_run0.bind (run row30328Orientation.signs 4 0xb086807360738052))).map Grid.toRows)
private def box30328_29_gram722_run32 : Option (Grid 12) := box30328_29_gram722_run32Rows.map Grid.ofRows
private theorem box30328_29_gram722_run32_eq : (box30328_29_gram722_run0.bind (run row30328Orientation.signs 4 0xb086807360738052)) = box30328_29_gram722_run32 := by decide +kernel

private theorem box30328_29_gram722_run : box30328_29_gram718_right.bind (run row30328Orientation.signs 36 0xb08680736073805286b08750825063b882b680b6827380738653875063b880b6b3a063708650605265b065a0b0a5a075807387536572a372b0526052b27153703270725071502150) = box30328_29_gram722_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xb08680736073805286b08750825063b882b680b6827380738653875063b880b6b3a063708650605265b065a0b0a5a075807387536572a372b0526052b27153703270725071502150 box30328_29_gram722_run0_eq (box30328_29_gram722_run32_eq)

def box30328_29_gram722 : Tree 12 := .close 36 0xb08680736073805286b08750825063b882b680b6827380738653875063b880b6b3a063708650605265b065a0b0a5a075807387536572a372b0526052b27153703270725071502150
private theorem box30328_29_gram722_checked : box30328_29_gram722.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram718_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram722_run (by decide +kernel)

def box30328_29_gram718 : Tree 12 := .split 4 0xb2a7a8b5b0a5ba75 0 5 (130578416770589) box30328_29_gram719 box30328_29_gram722
private theorem box30328_29_gram718_checked : box30328_29_gram718.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram716_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram718_run box30328_29_gram718_left_eq box30328_29_gram718_right_eq box30328_29_gram719_checked box30328_29_gram722_checked

def box30328_29_gram716 : Tree 12 := .split 1 0x6572 5 7 (-189358586733260) box30328_29_gram717 box30328_29_gram718
private theorem box30328_29_gram716_checked : box30328_29_gram716.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram715_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram716_run box30328_29_gram716_left_eq box30328_29_gram716_right_eq box30328_29_gram717_checked box30328_29_gram718_checked

private def box30328_29_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram715_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram723_run0 : Option (Grid 12) := box30328_29_gram723_run0Rows.map Grid.ofRows
private theorem box30328_29_gram723_run0_eq : (box30328_29_gram715_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram723_run0 := by decide +kernel

private theorem box30328_29_gram723_run : box30328_29_gram715_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram723_run0 :=
  box30328_29_gram723_run0_eq

def box30328_29_gram723 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram723_checked : box30328_29_gram723.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram715_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram723_run (by decide +kernel)

def box30328_29_gram715 : Tree 12 := .split 5 0x637232a0a0b5a372b052 0 7 (141828560338006) box30328_29_gram716 box30328_29_gram723
private theorem box30328_29_gram715_checked : box30328_29_gram715.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram714_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram715_run box30328_29_gram715_left_eq box30328_29_gram715_right_eq box30328_29_gram716_checked box30328_29_gram723_checked

private def box30328_29_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram714_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram724_run0 : Option (Grid 12) := box30328_29_gram724_run0Rows.map Grid.ofRows
private theorem box30328_29_gram724_run0_eq : (box30328_29_gram714_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram724_run0 := by decide +kernel

private theorem box30328_29_gram724_run : box30328_29_gram714_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram724_run0 :=
  box30328_29_gram724_run0_eq

def box30328_29_gram724 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram724_checked : box30328_29_gram724.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram714_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram724_run (by decide +kernel)

def box30328_29_gram714 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (141828560338006) box30328_29_gram715 box30328_29_gram724
theorem box30328_29_gram714_checked : box30328_29_gram714.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram713_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram714_run box30328_29_gram714_left_eq box30328_29_gram714_right_eq box30328_29_gram715_checked box30328_29_gram724_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
