module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram12_left.bind (run row27785Orientation.signs 8 0xb083a095b3845043954154a391435431))).map Grid.toRows)
private def box27785_14_gram13_run0 : Option (Grid 12) := box27785_14_gram13_run0Rows.map Grid.ofRows
private theorem box27785_14_gram13_run0_eq : (box27785_14_gram12_left.bind (run row27785Orientation.signs 8 0xb083a095b3845043954154a391435431)) = box27785_14_gram13_run0 := by decide +kernel

private theorem box27785_14_gram13_run : box27785_14_gram12_left.bind (run row27785Orientation.signs 8 0xb083a095b3845043954154a391435431) = box27785_14_gram13_run0 :=
  box27785_14_gram13_run0_eq

private def box27785_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram13_run0 0 0 4 8 (-89248125968001) false).map Grid.toRows)
private def box27785_14_gram13_left : Option (Grid 12) := box27785_14_gram13_leftRows.map Grid.ofRows
private theorem box27785_14_gram13_left_eq : splitChild? row27785Orientation.signs box27785_14_gram13_run0 0 0 4 8 (-89248125968001) false = box27785_14_gram13_left := by decide +kernel

private def box27785_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram13_run0 0 0 4 8 (-89248125968001) true).map Grid.toRows)
private def box27785_14_gram13_right : Option (Grid 12) := box27785_14_gram13_rightRows.map Grid.ofRows
private theorem box27785_14_gram13_right_eq : splitChild? row27785Orientation.signs box27785_14_gram13_run0 0 0 4 8 (-89248125968001) true = box27785_14_gram13_right := by decide +kernel

private def box27785_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram13_left.bind (run row27785Orientation.signs 2 0xb481b193))).map Grid.toRows)
private def box27785_14_gram14_run0 : Option (Grid 12) := box27785_14_gram14_run0Rows.map Grid.ofRows
private theorem box27785_14_gram14_run0_eq : (box27785_14_gram13_left.bind (run row27785Orientation.signs 2 0xb481b193)) = box27785_14_gram14_run0 := by decide +kernel

private theorem box27785_14_gram14_run : box27785_14_gram13_left.bind (run row27785Orientation.signs 2 0xb481b193) = box27785_14_gram14_run0 :=
  box27785_14_gram14_run0_eq

private def box27785_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram14_run0 0 0 3 4 (72703290262728) false).map Grid.toRows)
private def box27785_14_gram14_left : Option (Grid 12) := box27785_14_gram14_leftRows.map Grid.ofRows
private theorem box27785_14_gram14_left_eq : splitChild? row27785Orientation.signs box27785_14_gram14_run0 0 0 3 4 (72703290262728) false = box27785_14_gram14_left := by decide +kernel

private def box27785_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram14_run0 0 0 3 4 (72703290262728) true).map Grid.toRows)
private def box27785_14_gram14_right : Option (Grid 12) := box27785_14_gram14_rightRows.map Grid.ofRows
private theorem box27785_14_gram14_right_eq : splitChild? row27785Orientation.signs box27785_14_gram14_run0 0 0 3 4 (72703290262728) true = box27785_14_gram14_right := by decide +kernel

private def box27785_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram14_left.bind (run row27785Orientation.signs 2 0x43104093))).map Grid.toRows)
private def box27785_14_gram15_run0 : Option (Grid 12) := box27785_14_gram15_run0Rows.map Grid.ofRows
private theorem box27785_14_gram15_run0_eq : (box27785_14_gram14_left.bind (run row27785Orientation.signs 2 0x43104093)) = box27785_14_gram15_run0 := by decide +kernel

private theorem box27785_14_gram15_run : box27785_14_gram14_left.bind (run row27785Orientation.signs 2 0x43104093) = box27785_14_gram15_run0 :=
  box27785_14_gram15_run0_eq

def box27785_14_gram15 : Tree 12 := .close 2 0x43104093
private theorem box27785_14_gram15_checked : box27785_14_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram15_run (by decide +kernel)

private def box27785_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram14_right.bind (run row27785Orientation.signs 6 0xb193b3849143a04390434031))).map Grid.toRows)
private def box27785_14_gram16_run0 : Option (Grid 12) := box27785_14_gram16_run0Rows.map Grid.ofRows
private theorem box27785_14_gram16_run0_eq : (box27785_14_gram14_right.bind (run row27785Orientation.signs 6 0xb193b3849143a04390434031)) = box27785_14_gram16_run0 := by decide +kernel

private theorem box27785_14_gram16_run : box27785_14_gram14_right.bind (run row27785Orientation.signs 6 0xb193b3849143a04390434031) = box27785_14_gram16_run0 :=
  box27785_14_gram16_run0_eq

private def box27785_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram16_run0 0 0 4 8 (-99326419919549) false).map Grid.toRows)
private def box27785_14_gram16_left : Option (Grid 12) := box27785_14_gram16_leftRows.map Grid.ofRows
private theorem box27785_14_gram16_left_eq : splitChild? row27785Orientation.signs box27785_14_gram16_run0 0 0 4 8 (-99326419919549) false = box27785_14_gram16_left := by decide +kernel

private def box27785_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram16_run0 0 0 4 8 (-99326419919549) true).map Grid.toRows)
private def box27785_14_gram16_right : Option (Grid 12) := box27785_14_gram16_rightRows.map Grid.ofRows
private theorem box27785_14_gram16_right_eq : splitChild? row27785Orientation.signs box27785_14_gram16_run0 0 0 4 8 (-99326419919549) true = box27785_14_gram16_right := by decide +kernel

private def box27785_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram16_left.bind (run row27785Orientation.signs 30 0xa3b861b7ba7454a3ba40a3b8b7a8a095ba40a940a0959541a940b043b490a084804380b4b043b490a784b384b184a184b084a193b0438043b481a940))).map Grid.toRows)
private def box27785_14_gram17_run0 : Option (Grid 12) := box27785_14_gram17_run0Rows.map Grid.ofRows
private theorem box27785_14_gram17_run0_eq : (box27785_14_gram16_left.bind (run row27785Orientation.signs 30 0xa3b861b7ba7454a3ba40a3b8b7a8a095ba40a940a0959541a940b043b490a084804380b4b043b490a784b384b184a184b084a193b0438043b481a940)) = box27785_14_gram17_run0 := by decide +kernel

private theorem box27785_14_gram17_run : box27785_14_gram16_left.bind (run row27785Orientation.signs 30 0xa3b861b7ba7454a3ba40a3b8b7a8a095ba40a940a0959541a940b043b490a084804380b4b043b490a784b384b184a184b084a193b0438043b481a940) = box27785_14_gram17_run0 :=
  box27785_14_gram17_run0_eq

private def box27785_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram17_run0 0 0 3 4 (80499069332382) false).map Grid.toRows)
private def box27785_14_gram17_left : Option (Grid 12) := box27785_14_gram17_leftRows.map Grid.ofRows
private theorem box27785_14_gram17_left_eq : splitChild? row27785Orientation.signs box27785_14_gram17_run0 0 0 3 4 (80499069332382) false = box27785_14_gram17_left := by decide +kernel

private def box27785_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram17_run0 0 0 3 4 (80499069332382) true).map Grid.toRows)
private def box27785_14_gram17_right : Option (Grid 12) := box27785_14_gram17_rightRows.map Grid.ofRows
private theorem box27785_14_gram17_right_eq : splitChild? row27785Orientation.signs box27785_14_gram17_run0 0 0 3 4 (80499069332382) true = box27785_14_gram17_right := by decide +kernel

private def box27785_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram17_left.bind (run row27785Orientation.signs 24 0x75b675a454a3b593954176212180827054a8617585a475a453a471a470a4a384a08454a38543a1439143804353415431))).map Grid.toRows)
private def box27785_14_gram18_run0 : Option (Grid 12) := box27785_14_gram18_run0Rows.map Grid.ofRows
private theorem box27785_14_gram18_run0_eq : (box27785_14_gram17_left.bind (run row27785Orientation.signs 24 0x75b675a454a3b593954176212180827054a8617585a475a453a471a470a4a384a08454a38543a1439143804353415431)) = box27785_14_gram18_run0 := by decide +kernel

private theorem box27785_14_gram18_run : box27785_14_gram17_left.bind (run row27785Orientation.signs 24 0x75b675a454a3b593954176212180827054a8617585a475a453a471a470a4a384a08454a38543a1439143804353415431) = box27785_14_gram18_run0 :=
  box27785_14_gram18_run0_eq

def box27785_14_gram18 : Tree 12 := .close 24 0x75b675a454a3b593954176212180827054a8617585a475a453a471a470a4a384a08454a38543a1439143804353415431
private theorem box27785_14_gram18_checked : box27785_14_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram18_run (by decide +kernel)

private def box27785_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram17_right.bind (run row27785Orientation.signs 32 0x60b4607276b164b1b7a864b76485617585a475a471a454a3a14386b186717621ba40a3b8b7a864b76175ba84b1937621b49021808270ba40617575a471a470a4b384b08454a3a1439143b043a04380434031))).map Grid.toRows)
private def box27785_14_gram19_run0 : Option (Grid 12) := box27785_14_gram19_run0Rows.map Grid.ofRows
private theorem box27785_14_gram19_run0_eq : (box27785_14_gram17_right.bind (run row27785Orientation.signs 32 0x60b4607276b164b1b7a864b76485617585a475a471a454a3a14386b186717621ba40a3b8b7a864b76175ba84b1937621b49021808270ba40617575a471a470a4b384b08454a3a1439143b043a04380434031)) = box27785_14_gram19_run0 := by decide +kernel

private def box27785_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram19_run0.bind (run row27785Orientation.signs 9 0x60b4607276b164b1b7a864b76485617585a4))).map Grid.toRows)
private def box27785_14_gram19_run32 : Option (Grid 12) := box27785_14_gram19_run32Rows.map Grid.ofRows
private theorem box27785_14_gram19_run32_eq : (box27785_14_gram19_run0.bind (run row27785Orientation.signs 9 0x60b4607276b164b1b7a864b76485617585a4)) = box27785_14_gram19_run32 := by decide +kernel

private theorem box27785_14_gram19_run : box27785_14_gram17_right.bind (run row27785Orientation.signs 41 0x60b4607276b164b1b7a864b76485617585a475a471a454a3a14386b186717621ba40a3b8b7a864b76175ba84b1937621b49021808270ba40617575a471a470a4b384b08454a3a1439143b043a04380434031) = box27785_14_gram19_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0x60b4607276b164b1b7a864b76485617585a475a471a454a3a14386b186717621ba40a3b8b7a864b76175ba84b1937621b49021808270ba40617575a471a470a4b384b08454a3a1439143b043a04380434031 box27785_14_gram19_run0_eq (box27785_14_gram19_run32_eq)

def box27785_14_gram19 : Tree 12 := .close 41 0x60b4607276b164b1b7a864b76485617585a475a471a454a3a14386b186717621ba40a3b8b7a864b76175ba84b1937621b49021808270ba40617575a471a470a4b384b08454a3a1439143b043a04380434031
private theorem box27785_14_gram19_checked : box27785_14_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram19_run (by decide +kernel)

def box27785_14_gram17 : Tree 12 := .split 30 0xa3b861b7ba7454a3ba40a3b8b7a8a095ba40a940a0959541a940b043b490a084804380b4b043b490a784b384b184a184b084a193b0438043b481a940 3 4 (80499069332382) box27785_14_gram18 box27785_14_gram19
private theorem box27785_14_gram17_checked : box27785_14_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram17_run box27785_14_gram17_left_eq box27785_14_gram17_right_eq box27785_14_gram18_checked box27785_14_gram19_checked

private def box27785_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram16_right.bind (run row27785Orientation.signs 32 0xb853b341b49085b995b853b885b6b576b176b043b07276b1b7818671b2617621b1766175762121806175b5939843827195415341762121808270984061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a184a1938143))).map Grid.toRows)
private def box27785_14_gram20_run0 : Option (Grid 12) := box27785_14_gram20_run0Rows.map Grid.ofRows
private theorem box27785_14_gram20_run0_eq : (box27785_14_gram16_right.bind (run row27785Orientation.signs 32 0xb853b341b49085b995b853b885b6b576b176b043b07276b1b7818671b2617621b1766175762121806175b5939843827195415341762121808270984061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a184a1938143)) = box27785_14_gram20_run0 := by decide +kernel

private def box27785_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram20_run0.bind (run row27785Orientation.signs 17 0xb853b341b49085b995b853b885b6b576b176b043b07276b1b7818671b2617621b176))).map Grid.toRows)
private def box27785_14_gram20_run32 : Option (Grid 12) := box27785_14_gram20_run32Rows.map Grid.ofRows
private theorem box27785_14_gram20_run32_eq : (box27785_14_gram20_run0.bind (run row27785Orientation.signs 17 0xb853b341b49085b995b853b885b6b576b176b043b07276b1b7818671b2617621b176)) = box27785_14_gram20_run32 := by decide +kernel

private theorem box27785_14_gram20_run : box27785_14_gram16_right.bind (run row27785Orientation.signs 49 0xb853b341b49085b995b853b885b6b576b176b043b07276b1b7818671b2617621b1766175762121806175b5939843827195415341762121808270984061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a184a1938143) = box27785_14_gram20_run32 :=
  run_from_eq row27785Orientation.signs 32 17 0xb853b341b49085b995b853b885b6b576b176b043b07276b1b7818671b2617621b1766175762121806175b5939843827195415341762121808270984061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a184a1938143 box27785_14_gram20_run0_eq (box27785_14_gram20_run32_eq)

def box27785_14_gram20 : Tree 12 := .close 49 0xb853b341b49085b995b853b885b6b576b176b043b07276b1b7818671b2617621b1766175762121806175b5939843827195415341762121808270984061a5a68585a475a480a470a4a08454a38043b781a051803171a4a784a384b184a184a1938143
private theorem box27785_14_gram20_checked : box27785_14_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram20_run (by decide +kernel)

def box27785_14_gram16 : Tree 12 := .split 6 0xb193b3849143a04390434031 4 8 (-99326419919549) box27785_14_gram17 box27785_14_gram20
private theorem box27785_14_gram16_checked : box27785_14_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram16_run box27785_14_gram16_left_eq box27785_14_gram16_right_eq box27785_14_gram17_checked box27785_14_gram20_checked

def box27785_14_gram14 : Tree 12 := .split 2 0xb481b193 3 4 (72703290262728) box27785_14_gram15 box27785_14_gram16
private theorem box27785_14_gram14_checked : box27785_14_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram14_run box27785_14_gram14_left_eq box27785_14_gram14_right_eq box27785_14_gram15_checked box27785_14_gram16_checked

private def box27785_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram13_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_14_gram21_run0 : Option (Grid 12) := box27785_14_gram21_run0Rows.map Grid.ofRows
private theorem box27785_14_gram21_run0_eq : (box27785_14_gram13_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_14_gram21_run0 := by decide +kernel

private theorem box27785_14_gram21_run : box27785_14_gram13_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_14_gram21_run0 :=
  box27785_14_gram21_run0_eq

private def box27785_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram21_run0 0 0 3 4 (72703290262728) false).map Grid.toRows)
private def box27785_14_gram21_left : Option (Grid 12) := box27785_14_gram21_leftRows.map Grid.ofRows
private theorem box27785_14_gram21_left_eq : splitChild? row27785Orientation.signs box27785_14_gram21_run0 0 0 3 4 (72703290262728) false = box27785_14_gram21_left := by decide +kernel

private def box27785_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram21_run0 0 0 3 4 (72703290262728) true).map Grid.toRows)
private def box27785_14_gram21_right : Option (Grid 12) := box27785_14_gram21_rightRows.map Grid.ofRows
private theorem box27785_14_gram21_right_eq : splitChild? row27785Orientation.signs box27785_14_gram21_run0 0 0 3 4 (72703290262728) true = box27785_14_gram21_right := by decide +kernel

private def box27785_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram21_left.bind (run row27785Orientation.signs 2 0x43104093))).map Grid.toRows)
private def box27785_14_gram22_run0 : Option (Grid 12) := box27785_14_gram22_run0Rows.map Grid.ofRows
private theorem box27785_14_gram22_run0_eq : (box27785_14_gram21_left.bind (run row27785Orientation.signs 2 0x43104093)) = box27785_14_gram22_run0 := by decide +kernel

private theorem box27785_14_gram22_run : box27785_14_gram21_left.bind (run row27785Orientation.signs 2 0x43104093) = box27785_14_gram22_run0 :=
  box27785_14_gram22_run0_eq

def box27785_14_gram22 : Tree 12 := .close 2 0x43104093
private theorem box27785_14_gram22_checked : box27785_14_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram22_run (by decide +kernel)

private def box27785_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram21_right.bind (run row27785Orientation.signs 13 0x827171a4a184218082709840a14070a4a0848143a04380434031))).map Grid.toRows)
private def box27785_14_gram23_run0 : Option (Grid 12) := box27785_14_gram23_run0Rows.map Grid.ofRows
private theorem box27785_14_gram23_run0_eq : (box27785_14_gram21_right.bind (run row27785Orientation.signs 13 0x827171a4a184218082709840a14070a4a0848143a04380434031)) = box27785_14_gram23_run0 := by decide +kernel

private theorem box27785_14_gram23_run : box27785_14_gram21_right.bind (run row27785Orientation.signs 13 0x827171a4a184218082709840a14070a4a0848143a04380434031) = box27785_14_gram23_run0 :=
  box27785_14_gram23_run0_eq

private def box27785_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram23_run0 0 0 4 8 (-79169832016453) false).map Grid.toRows)
private def box27785_14_gram23_left : Option (Grid 12) := box27785_14_gram23_leftRows.map Grid.ofRows
private theorem box27785_14_gram23_left_eq : splitChild? row27785Orientation.signs box27785_14_gram23_run0 0 0 4 8 (-79169832016453) false = box27785_14_gram23_left := by decide +kernel

private def box27785_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram23_run0 0 0 4 8 (-79169832016453) true).map Grid.toRows)
private def box27785_14_gram23_right : Option (Grid 12) := box27785_14_gram23_rightRows.map Grid.ofRows
private theorem box27785_14_gram23_right_eq : splitChild? row27785Orientation.signs box27785_14_gram23_run0 0 0 4 8 (-79169832016453) true = box27785_14_gram23_right := by decide +kernel

private def box27785_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram23_left.bind (run row27785Orientation.signs 32 0x85b995b885b6b576b593b78186217621218095b8b576b1766175b5938543b78182719541534176212180617585a475a480a454a3b1938271a0517621218061a571a4a784b384a384b184a184a08498438143804382712180))).map Grid.toRows)
private def box27785_14_gram24_run0 : Option (Grid 12) := box27785_14_gram24_run0Rows.map Grid.ofRows
private theorem box27785_14_gram24_run0_eq : (box27785_14_gram23_left.bind (run row27785Orientation.signs 32 0x85b995b885b6b576b593b78186217621218095b8b576b1766175b5938543b78182719541534176212180617585a475a480a454a3b1938271a0517621218061a571a4a784b384a384b184a184a08498438143804382712180)) = box27785_14_gram24_run0 := by decide +kernel

private def box27785_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram24_run0.bind (run row27785Orientation.signs 12 0x85b995b885b6b576b593b78186217621218095b8b576b176))).map Grid.toRows)
private def box27785_14_gram24_run32 : Option (Grid 12) := box27785_14_gram24_run32Rows.map Grid.ofRows
private theorem box27785_14_gram24_run32_eq : (box27785_14_gram24_run0.bind (run row27785Orientation.signs 12 0x85b995b885b6b576b593b78186217621218095b8b576b176)) = box27785_14_gram24_run32 := by decide +kernel

private theorem box27785_14_gram24_run : box27785_14_gram23_left.bind (run row27785Orientation.signs 44 0x85b995b885b6b576b593b78186217621218095b8b576b1766175b5938543b78182719541534176212180617585a475a480a454a3b1938271a0517621218061a571a4a784b384a384b184a184a08498438143804382712180) = box27785_14_gram24_run32 :=
  run_from_eq row27785Orientation.signs 32 12 0x85b995b885b6b576b593b78186217621218095b8b576b1766175b5938543b78182719541534176212180617585a475a480a454a3b1938271a0517621218061a571a4a784b384a384b184a184a08498438143804382712180 box27785_14_gram24_run0_eq (box27785_14_gram24_run32_eq)

def box27785_14_gram24 : Tree 12 := .close 44 0x85b995b885b6b576b593b78186217621218095b8b576b1766175b5938543b78182719541534176212180617585a475a480a454a3b1938271a0517621218061a571a4a784b384a384b184a184a08498438143804382712180
private theorem box27785_14_gram24_checked : box27785_14_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram24_run (by decide +kernel)

private def box27785_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram23_right.bind (run row27785Orientation.signs 26 0x85b995b8b576b59385439541534176212180617585a475a454a382717621218061a571a4a784a384a18481939843804382712180))).map Grid.toRows)
private def box27785_14_gram25_run0 : Option (Grid 12) := box27785_14_gram25_run0Rows.map Grid.ofRows
private theorem box27785_14_gram25_run0_eq : (box27785_14_gram23_right.bind (run row27785Orientation.signs 26 0x85b995b8b576b59385439541534176212180617585a475a454a382717621218061a571a4a784a384a18481939843804382712180)) = box27785_14_gram25_run0 := by decide +kernel

private theorem box27785_14_gram25_run : box27785_14_gram23_right.bind (run row27785Orientation.signs 26 0x85b995b8b576b59385439541534176212180617585a475a454a382717621218061a571a4a784a384a18481939843804382712180) = box27785_14_gram25_run0 :=
  box27785_14_gram25_run0_eq

def box27785_14_gram25 : Tree 12 := .close 26 0x85b995b8b576b59385439541534176212180617585a475a454a382717621218061a571a4a784a384a18481939843804382712180
private theorem box27785_14_gram25_checked : box27785_14_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram25_run (by decide +kernel)

def box27785_14_gram23 : Tree 12 := .split 13 0x827171a4a184218082709840a14070a4a0848143a04380434031 4 8 (-79169832016453) box27785_14_gram24 box27785_14_gram25
private theorem box27785_14_gram23_checked : box27785_14_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram23_run box27785_14_gram23_left_eq box27785_14_gram23_right_eq box27785_14_gram24_checked box27785_14_gram25_checked

def box27785_14_gram21 : Tree 12 := .split 1 0xa784 3 4 (72703290262728) box27785_14_gram22 box27785_14_gram23
private theorem box27785_14_gram21_checked : box27785_14_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram21_run box27785_14_gram21_left_eq box27785_14_gram21_right_eq box27785_14_gram22_checked box27785_14_gram23_checked

def box27785_14_gram13 : Tree 12 := .split 8 0xb083a095b3845043954154a391435431 4 8 (-89248125968001) box27785_14_gram14 box27785_14_gram21
theorem box27785_14_gram13_checked : box27785_14_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram13_run box27785_14_gram13_left_eq box27785_14_gram13_right_eq box27785_14_gram14_checked box27785_14_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
