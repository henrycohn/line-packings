module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

/-! # Gram checks for row 27785 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram24_left.bind (run row27785Orientation.signs 7 0xb490b083b043a784b384b0838043))).map Grid.toRows)
private def box27785_15_gram25_run0 : Option (Grid 12) := box27785_15_gram25_run0Rows.map Grid.ofRows
private theorem box27785_15_gram25_run0_eq : (box27785_15_gram24_left.bind (run row27785Orientation.signs 7 0xb490b083b043a784b384b0838043)) = box27785_15_gram25_run0 := by decide +kernel

private theorem box27785_15_gram25_run : box27785_15_gram24_left.bind (run row27785Orientation.signs 7 0xb490b083b043a784b384b0838043) = box27785_15_gram25_run0 :=
  box27785_15_gram25_run0_eq

private def box27785_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram25_run0 0 0 3 4 (106878883896541) false).map Grid.toRows)
private def box27785_15_gram25_left : Option (Grid 12) := box27785_15_gram25_leftRows.map Grid.ofRows
private theorem box27785_15_gram25_left_eq : splitChild? row27785Orientation.signs box27785_15_gram25_run0 0 0 3 4 (106878883896541) false = box27785_15_gram25_left := by decide +kernel

private def box27785_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram25_run0 0 0 3 4 (106878883896541) true).map Grid.toRows)
private def box27785_15_gram25_right : Option (Grid 12) := box27785_15_gram25_rightRows.map Grid.ofRows
private theorem box27785_15_gram25_right_eq : splitChild? row27785Orientation.signs box27785_15_gram25_run0 0 0 3 4 (106878883896541) true = box27785_15_gram25_right := by decide +kernel

private def box27785_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram25_left.bind (run row27785Orientation.signs 6 0x97b49143b043904354314031))).map Grid.toRows)
private def box27785_15_gram26_run0 : Option (Grid 12) := box27785_15_gram26_run0Rows.map Grid.ofRows
private theorem box27785_15_gram26_run0_eq : (box27785_15_gram25_left.bind (run row27785Orientation.signs 6 0x97b49143b043904354314031)) = box27785_15_gram26_run0 := by decide +kernel

private theorem box27785_15_gram26_run : box27785_15_gram25_left.bind (run row27785Orientation.signs 6 0x97b49143b043904354314031) = box27785_15_gram26_run0 :=
  box27785_15_gram26_run0_eq

private def box27785_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram26_run0 0 0 4 8 (-99666703264143) false).map Grid.toRows)
private def box27785_15_gram26_left : Option (Grid 12) := box27785_15_gram26_leftRows.map Grid.ofRows
private theorem box27785_15_gram26_left_eq : splitChild? row27785Orientation.signs box27785_15_gram26_run0 0 0 4 8 (-99666703264143) false = box27785_15_gram26_left := by decide +kernel

private def box27785_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram26_run0 0 0 4 8 (-99666703264143) true).map Grid.toRows)
private def box27785_15_gram26_right : Option (Grid 12) := box27785_15_gram26_rightRows.map Grid.ofRows
private theorem box27785_15_gram26_right_eq : splitChild? row27785Orientation.signs box27785_15_gram26_run0 0 0 4 8 (-99666703264143) true = box27785_15_gram26_right := by decide +kernel

private def box27785_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram26_left.bind (run row27785Orientation.signs 31 0xa3b8b7a864b76072ba40b7a870a4a084ba4080b4ba84a084ba74a0436481b490a08781b480b470b4b193b083b49061b7a197a784b384b184a184b0848043))).map Grid.toRows)
private def box27785_15_gram27_run0 : Option (Grid 12) := box27785_15_gram27_run0Rows.map Grid.ofRows
private theorem box27785_15_gram27_run0_eq : (box27785_15_gram26_left.bind (run row27785Orientation.signs 31 0xa3b8b7a864b76072ba40b7a870a4a084ba4080b4ba84a084ba74a0436481b490a08781b480b470b4b193b083b49061b7a197a784b384b184a184b0848043)) = box27785_15_gram27_run0 := by decide +kernel

private theorem box27785_15_gram27_run : box27785_15_gram26_left.bind (run row27785Orientation.signs 31 0xa3b8b7a864b76072ba40b7a870a4a084ba4080b4ba84a084ba74a0436481b490a08781b480b470b4b193b083b49061b7a197a784b384b184a184b0848043) = box27785_15_gram27_run0 :=
  box27785_15_gram27_run0_eq

private def box27785_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram27_run0 0 0 3 4 (97760912140624) false).map Grid.toRows)
private def box27785_15_gram27_left : Option (Grid 12) := box27785_15_gram27_leftRows.map Grid.ofRows
private theorem box27785_15_gram27_left_eq : splitChild? row27785Orientation.signs box27785_15_gram27_run0 0 0 3 4 (97760912140624) false = box27785_15_gram27_left := by decide +kernel

private def box27785_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram27_run0 0 0 3 4 (97760912140624) true).map Grid.toRows)
private def box27785_15_gram27_right : Option (Grid 12) := box27785_15_gram27_rightRows.map Grid.ofRows
private theorem box27785_15_gram27_right_eq : splitChild? row27785Orientation.signs box27785_15_gram27_run0 0 0 3 4 (97760912140624) true = box27785_15_gram27_right := by decide +kernel

private def box27785_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram27_left.bind (run row27785Orientation.signs 27 0xb0646072706276b164b1b7a864b76175ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031))).map Grid.toRows)
private def box27785_15_gram28_run0 : Option (Grid 12) := box27785_15_gram28_run0Rows.map Grid.ofRows
private theorem box27785_15_gram28_run0_eq : (box27785_15_gram27_left.bind (run row27785Orientation.signs 27 0xb0646072706276b164b1b7a864b76175ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031)) = box27785_15_gram28_run0 := by decide +kernel

private theorem box27785_15_gram28_run : box27785_15_gram27_left.bind (run row27785Orientation.signs 27 0xb0646072706276b164b1b7a864b76175ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031) = box27785_15_gram28_run0 :=
  box27785_15_gram28_run0_eq

def box27785_15_gram28 : Tree 12 := .close 27 0xb0646072706276b164b1b7a864b76175ba84b490ba40762060b475a471a470a454a3b193b083a1439143b043a0439043804354314031
private theorem box27785_15_gram28_checked : box27785_15_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram28_run (by decide +kernel)

private def box27785_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram27_right.bind (run row27785Orientation.signs 31 0xa152a25121b02130a1b852b681b452a3b193a273b541b490b2703270b7a873b470b470a4ba84b3847384b084a084ba74b193b4839143b043904380434031))).map Grid.toRows)
private def box27785_15_gram29_run0 : Option (Grid 12) := box27785_15_gram29_run0Rows.map Grid.ofRows
private theorem box27785_15_gram29_run0_eq : (box27785_15_gram27_right.bind (run row27785Orientation.signs 31 0xa152a25121b02130a1b852b681b452a3b193a273b541b490b2703270b7a873b470b470a4ba84b3847384b084a084ba74b193b4839143b043904380434031)) = box27785_15_gram29_run0 := by decide +kernel

private theorem box27785_15_gram29_run : box27785_15_gram27_right.bind (run row27785Orientation.signs 31 0xa152a25121b02130a1b852b681b452a3b193a273b541b490b2703270b7a873b470b470a4ba84b3847384b084a084ba74b193b4839143b043904380434031) = box27785_15_gram29_run0 :=
  box27785_15_gram29_run0_eq

def box27785_15_gram29 : Tree 12 := .close 31 0xa152a25121b02130a1b852b681b452a3b193a273b541b490b2703270b7a873b470b470a4ba84b3847384b084a084ba74b193b4839143b043904380434031
private theorem box27785_15_gram29_checked : box27785_15_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram29_run (by decide +kernel)

def box27785_15_gram27 : Tree 12 := .split 31 0xa3b8b7a864b76072ba40b7a870a4a084ba4080b4ba84a084ba74a0436481b490a08781b480b470b4b193b083b49061b7a197a784b384b184a184b0848043 3 4 (97760912140624) box27785_15_gram28 box27785_15_gram29
private theorem box27785_15_gram27_checked : box27785_15_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram27_run box27785_15_gram27_left_eq box27785_15_gram27_right_eq box27785_15_gram28_checked box27785_15_gram29_checked

private def box27785_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram26_right.bind (run row27785Orientation.signs 4 0xa184b490a197a784))).map Grid.toRows)
private def box27785_15_gram30_run0 : Option (Grid 12) := box27785_15_gram30_run0Rows.map Grid.ofRows
private theorem box27785_15_gram30_run0_eq : (box27785_15_gram26_right.bind (run row27785Orientation.signs 4 0xa184b490a197a784)) = box27785_15_gram30_run0 := by decide +kernel

private theorem box27785_15_gram30_run : box27785_15_gram26_right.bind (run row27785Orientation.signs 4 0xa184b490a197a784) = box27785_15_gram30_run0 :=
  box27785_15_gram30_run0_eq

private def box27785_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram30_run0 0 0 3 4 (97760912140624) false).map Grid.toRows)
private def box27785_15_gram30_left : Option (Grid 12) := box27785_15_gram30_leftRows.map Grid.ofRows
private theorem box27785_15_gram30_left_eq : splitChild? row27785Orientation.signs box27785_15_gram30_run0 0 0 3 4 (97760912140624) false = box27785_15_gram30_left := by decide +kernel

private def box27785_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram30_run0 0 0 3 4 (97760912140624) true).map Grid.toRows)
private def box27785_15_gram30_right : Option (Grid 12) := box27785_15_gram30_rightRows.map Grid.ofRows
private theorem box27785_15_gram30_right_eq : splitChild? row27785Orientation.signs box27785_15_gram30_run0 0 0 3 4 (97760912140624) true = box27785_15_gram30_right := by decide +kernel

private def box27785_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram30_left.bind (run row27785Orientation.signs 18 0xba40813064b7b7848043b49080b4b08454a3b1939143b043a04390438043a04154314031))).map Grid.toRows)
private def box27785_15_gram31_run0 : Option (Grid 12) := box27785_15_gram31_run0Rows.map Grid.ofRows
private theorem box27785_15_gram31_run0_eq : (box27785_15_gram30_left.bind (run row27785Orientation.signs 18 0xba40813064b7b7848043b49080b4b08454a3b1939143b043a04390438043a04154314031)) = box27785_15_gram31_run0 := by decide +kernel

private theorem box27785_15_gram31_run : box27785_15_gram30_left.bind (run row27785Orientation.signs 18 0xba40813064b7b7848043b49080b4b08454a3b1939143b043a04390438043a04154314031) = box27785_15_gram31_run0 :=
  box27785_15_gram31_run0_eq

private def box27785_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram31_run0 0 0 4 8 (-94681679599105) false).map Grid.toRows)
private def box27785_15_gram31_left : Option (Grid 12) := box27785_15_gram31_leftRows.map Grid.ofRows
private theorem box27785_15_gram31_left_eq : splitChild? row27785Orientation.signs box27785_15_gram31_run0 0 0 4 8 (-94681679599105) false = box27785_15_gram31_left := by decide +kernel

private def box27785_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram31_run0 0 0 4 8 (-94681679599105) true).map Grid.toRows)
private def box27785_15_gram31_right : Option (Grid 12) := box27785_15_gram31_rightRows.map Grid.ofRows
private theorem box27785_15_gram31_right_eq : splitChild? row27785Orientation.signs box27785_15_gram31_run0 0 0 4 8 (-94681679599105) true = box27785_15_gram31_right := by decide +kernel

private def box27785_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram31_left.bind (run row27785Orientation.signs 29 0x60b4607276b164b164b7617575a454a37620a3b8b7a860b4ba84b19360726481b490ba4061b771a470a4a784b384b184a184b084a08481438043))).map Grid.toRows)
private def box27785_15_gram32_run0 : Option (Grid 12) := box27785_15_gram32_run0Rows.map Grid.ofRows
private theorem box27785_15_gram32_run0_eq : (box27785_15_gram31_left.bind (run row27785Orientation.signs 29 0x60b4607276b164b164b7617575a454a37620a3b8b7a860b4ba84b19360726481b490ba4061b771a470a4a784b384b184a184b084a08481438043)) = box27785_15_gram32_run0 := by decide +kernel

private theorem box27785_15_gram32_run : box27785_15_gram31_left.bind (run row27785Orientation.signs 29 0x60b4607276b164b164b7617575a454a37620a3b8b7a860b4ba84b19360726481b490ba4061b771a470a4a784b384b184a184b084a08481438043) = box27785_15_gram32_run0 :=
  box27785_15_gram32_run0_eq

def box27785_15_gram32 : Tree 12 := .close 29 0x60b4607276b164b164b7617575a454a37620a3b8b7a860b4ba84b19360726481b490ba4061b771a470a4a784b384b184a184b084a08481438043
private theorem box27785_15_gram32_checked : box27785_15_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram32_run (by decide +kernel)

private def box27785_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram31_right.bind (run row27785Orientation.signs 32 0x60b2b072607276b1b271b26161b721b6b176617560b4753264818671b27176213270b7a852b66485617585a475a4ba84738454a352a3a2738671b571b2717621b490218082703270b7a861b775a473a471a470a4ba84a784a3847384b184a184b084a084b08381438043))).map Grid.toRows)
private def box27785_15_gram33_run0 : Option (Grid 12) := box27785_15_gram33_run0Rows.map Grid.ofRows
private theorem box27785_15_gram33_run0_eq : (box27785_15_gram31_right.bind (run row27785Orientation.signs 32 0x60b2b072607276b1b271b26161b721b6b176617560b4753264818671b27176213270b7a852b66485617585a475a4ba84738454a352a3a2738671b571b2717621b490218082703270b7a861b775a473a471a470a4ba84a784a3847384b184a184b084a084b08381438043)) = box27785_15_gram33_run0 := by decide +kernel

private def box27785_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram33_run0.bind (run row27785Orientation.signs 21 0x60b2b072607276b1b271b26161b721b6b176617560b4753264818671b27176213270b7a852b664856175))).map Grid.toRows)
private def box27785_15_gram33_run32 : Option (Grid 12) := box27785_15_gram33_run32Rows.map Grid.ofRows
private theorem box27785_15_gram33_run32_eq : (box27785_15_gram33_run0.bind (run row27785Orientation.signs 21 0x60b2b072607276b1b271b26161b721b6b176617560b4753264818671b27176213270b7a852b664856175)) = box27785_15_gram33_run32 := by decide +kernel

private theorem box27785_15_gram33_run : box27785_15_gram31_right.bind (run row27785Orientation.signs 53 0x60b2b072607276b1b271b26161b721b6b176617560b4753264818671b27176213270b7a852b66485617585a475a4ba84738454a352a3a2738671b571b2717621b490218082703270b7a861b775a473a471a470a4ba84a784a3847384b184a184b084a084b08381438043) = box27785_15_gram33_run32 :=
  run_from_eq row27785Orientation.signs 32 21 0x60b2b072607276b1b271b26161b721b6b176617560b4753264818671b27176213270b7a852b66485617585a475a4ba84738454a352a3a2738671b571b2717621b490218082703270b7a861b775a473a471a470a4ba84a784a3847384b184a184b084a084b08381438043 box27785_15_gram33_run0_eq (box27785_15_gram33_run32_eq)

def box27785_15_gram33 : Tree 12 := .close 53 0x60b2b072607276b1b271b26161b721b6b176617560b4753264818671b27176213270b7a852b66485617585a475a4ba84738454a352a3a2738671b571b2717621b490218082703270b7a861b775a473a471a470a4ba84a784a3847384b184a184b084a084b08381438043
private theorem box27785_15_gram33_checked : box27785_15_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram33_run (by decide +kernel)

def box27785_15_gram31 : Tree 12 := .split 18 0xba40813064b7b7848043b49080b4b08454a3b1939143b043a04390438043a04154314031 4 8 (-94681679599105) box27785_15_gram32 box27785_15_gram33
private theorem box27785_15_gram31_checked : box27785_15_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram31_run box27785_15_gram31_left_eq box27785_15_gram31_right_eq box27785_15_gram32_checked box27785_15_gram33_checked

private def box27785_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram30_right.bind (run row27785Orientation.signs 32 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b470a4a0436072ba40a3b864b770a4ba84a0436481b490ba40a3b881b4ba84b784a084b193b083ba90b49080b4b384b084b4939143b043a04390438043a0414031))).map Grid.toRows)
private def box27785_15_gram34_run0 : Option (Grid 12) := box27785_15_gram34_run0Rows.map Grid.ofRows
private theorem box27785_15_gram34_run0_eq : (box27785_15_gram30_right.bind (run row27785Orientation.signs 32 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b470a4a0436072ba40a3b864b770a4ba84a0436481b490ba40a3b881b4ba84b784a084b193b083ba90b49080b4b384b084b4939143b043a04390438043a0414031)) = box27785_15_gram34_run0 := by decide +kernel

private def box27785_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram34_run0.bind (run row27785Orientation.signs 32 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b4))).map Grid.toRows)
private def box27785_15_gram34_run32 : Option (Grid 12) := box27785_15_gram34_run32Rows.map Grid.ofRows
private theorem box27785_15_gram34_run32_eq : (box27785_15_gram34_run0.bind (run row27785Orientation.signs 32 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b4)) = box27785_15_gram34_run32 := by decide +kernel

private def box27785_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram34_run32.bind (run row27785Orientation.signs 12 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8))).map Grid.toRows)
private def box27785_15_gram34_run64 : Option (Grid 12) := box27785_15_gram34_run64Rows.map Grid.ofRows
private theorem box27785_15_gram34_run64_eq : (box27785_15_gram34_run32.bind (run row27785Orientation.signs 12 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8)) = box27785_15_gram34_run64 := by decide +kernel

private theorem box27785_15_gram34_run : box27785_15_gram30_right.bind (run row27785Orientation.signs 76 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b470a4a0436072ba40a3b864b770a4ba84a0436481b490ba40a3b881b4ba84b784a084b193b083ba90b49080b4b384b084b4939143b043a04390438043a0414031) = box27785_15_gram34_run64 :=
  run_from_eq row27785Orientation.signs 32 44 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b470a4a0436072ba40a3b864b770a4ba84a0436481b490ba40a3b881b4ba84b784a084b193b083ba90b49080b4b384b084b4939143b043a04390438043a0414031 box27785_15_gram34_run0_eq (run_from_eq row27785Orientation.signs 32 12 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b4 box27785_15_gram34_run32_eq (box27785_15_gram34_run64_eq))

private def box27785_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram34_run64 0 0 4 8 (-94681679599105) false).map Grid.toRows)
private def box27785_15_gram34_left : Option (Grid 12) := box27785_15_gram34_leftRows.map Grid.ofRows
private theorem box27785_15_gram34_left_eq : splitChild? row27785Orientation.signs box27785_15_gram34_run64 0 0 4 8 (-94681679599105) false = box27785_15_gram34_left := by decide +kernel

private def box27785_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram34_run64 0 0 4 8 (-94681679599105) true).map Grid.toRows)
private def box27785_15_gram34_right : Option (Grid 12) := box27785_15_gram34_rightRows.map Grid.ofRows
private theorem box27785_15_gram34_right_eq : splitChild? row27785Orientation.signs box27785_15_gram34_run64 0 0 4 8 (-94681679599105) true = box27785_15_gram34_right := by decide +kernel

private def box27785_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram34_left.bind (run row27785Orientation.signs 25 0xb46064b76072706276b164b1b4907620b7a8617560b475a471a470a4ba84a784b184a184b084a08454a3a143a04380437620))).map Grid.toRows)
private def box27785_15_gram35_run0 : Option (Grid 12) := box27785_15_gram35_run0Rows.map Grid.ofRows
private theorem box27785_15_gram35_run0_eq : (box27785_15_gram34_left.bind (run row27785Orientation.signs 25 0xb46064b76072706276b164b1b4907620b7a8617560b475a471a470a4ba84a784b184a184b084a08454a3a143a04380437620)) = box27785_15_gram35_run0 := by decide +kernel

private theorem box27785_15_gram35_run : box27785_15_gram34_left.bind (run row27785Orientation.signs 25 0xb46064b76072706276b164b1b4907620b7a8617560b475a471a470a4ba84a784b184a184b084a08454a3a143a04380437620) = box27785_15_gram35_run0 :=
  box27785_15_gram35_run0_eq

def box27785_15_gram35 : Tree 12 := .close 25 0xb46064b76072706276b164b1b4907620b7a8617560b475a471a470a4ba84a784b184a184b084a08454a3a143a04380437620
private theorem box27785_15_gram35_checked : box27785_15_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram35_run (by decide +kernel)

private def box27785_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram34_right.bind (run row27785Orientation.signs 32 0x706276b1617560b475a4762064b760b471a470a454a3a143a043607276b164b7617575a353417620a3b8b7a860b475a473a471a470a4ba84a7847384a18454a3a143))).map Grid.toRows)
private def box27785_15_gram36_run0 : Option (Grid 12) := box27785_15_gram36_run0Rows.map Grid.ofRows
private theorem box27785_15_gram36_run0_eq : (box27785_15_gram34_right.bind (run row27785Orientation.signs 32 0x706276b1617560b475a4762064b760b471a470a454a3a143a043607276b164b7617575a353417620a3b8b7a860b475a473a471a470a4ba84a7847384a18454a3a143)) = box27785_15_gram36_run0 := by decide +kernel

private def box27785_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram36_run0.bind (run row27785Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27785_15_gram36_run32 : Option (Grid 12) := box27785_15_gram36_run32Rows.map Grid.ofRows
private theorem box27785_15_gram36_run32_eq : (box27785_15_gram36_run0.bind (run row27785Orientation.signs 1 0x7062)) = box27785_15_gram36_run32 := by decide +kernel

private theorem box27785_15_gram36_run : box27785_15_gram34_right.bind (run row27785Orientation.signs 33 0x706276b1617560b475a4762064b760b471a470a454a3a143a043607276b164b7617575a353417620a3b8b7a860b475a473a471a470a4ba84a7847384a18454a3a143) = box27785_15_gram36_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0x706276b1617560b475a4762064b760b471a470a454a3a143a043607276b164b7617575a353417620a3b8b7a860b475a473a471a470a4ba84a7847384a18454a3a143 box27785_15_gram36_run0_eq (box27785_15_gram36_run32_eq)

def box27785_15_gram36 : Tree 12 := .close 33 0x706276b1617560b475a4762064b760b471a470a454a3a143a043607276b164b7617575a353417620a3b8b7a860b475a473a471a470a4ba84a7847384a18454a3a143
private theorem box27785_15_gram36_checked : box27785_15_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram36_run (by decide +kernel)

def box27785_15_gram34 : Tree 12 := .split 76 0xa3b864b760b46072ba40762064b760b470a4a0437620a3b8b7a864b760b46072ba40762064b760b470a4762064b760b4a0437620a3b8b7a864b761b76072ba40762060b470a4a0436072a3b8b7a864b7ba407620b7a860b470a4a0436072ba40a3b864b770a4ba84a0436481b490ba40a3b881b4ba84b784a084b193b083ba90b49080b4b384b084b4939143b043a04390438043a0414031 4 8 (-94681679599105) box27785_15_gram35 box27785_15_gram36
private theorem box27785_15_gram34_checked : box27785_15_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram34_run box27785_15_gram34_left_eq box27785_15_gram34_right_eq box27785_15_gram35_checked box27785_15_gram36_checked

def box27785_15_gram30 : Tree 12 := .split 4 0xa184b490a197a784 3 4 (97760912140624) box27785_15_gram31 box27785_15_gram34
private theorem box27785_15_gram30_checked : box27785_15_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram30_run box27785_15_gram30_left_eq box27785_15_gram30_right_eq box27785_15_gram31_checked box27785_15_gram34_checked

def box27785_15_gram26 : Tree 12 := .split 6 0x97b49143b043904354314031 4 8 (-99666703264143) box27785_15_gram27 box27785_15_gram30
private theorem box27785_15_gram26_checked : box27785_15_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram26_run box27785_15_gram26_left_eq box27785_15_gram26_right_eq box27785_15_gram27_checked box27785_15_gram30_checked

private def box27785_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram25_right.bind (run row27785Orientation.signs 18 0x327043b980b4b490a098a08780b470b4b3847384b084ba74b4839843b043904380434031))).map Grid.toRows)
private def box27785_15_gram37_run0 : Option (Grid 12) := box27785_15_gram37_run0Rows.map Grid.ofRows
private theorem box27785_15_gram37_run0_eq : (box27785_15_gram25_right.bind (run row27785Orientation.signs 18 0x327043b980b4b490a098a08780b470b4b3847384b084ba74b4839843b043904380434031)) = box27785_15_gram37_run0 := by decide +kernel

private theorem box27785_15_gram37_run : box27785_15_gram25_right.bind (run row27785Orientation.signs 18 0x327043b980b4b490a098a08780b470b4b3847384b084ba74b4839843b043904380434031) = box27785_15_gram37_run0 :=
  box27785_15_gram37_run0_eq

private def box27785_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram37_run0 0 0 4 8 (-99666703264143) false).map Grid.toRows)
private def box27785_15_gram37_left : Option (Grid 12) := box27785_15_gram37_leftRows.map Grid.ofRows
private theorem box27785_15_gram37_left_eq : splitChild? row27785Orientation.signs box27785_15_gram37_run0 0 0 4 8 (-99666703264143) false = box27785_15_gram37_left := by decide +kernel

private def box27785_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram37_run0 0 0 4 8 (-99666703264143) true).map Grid.toRows)
private def box27785_15_gram37_right : Option (Grid 12) := box27785_15_gram37_rightRows.map Grid.ofRows
private theorem box27785_15_gram37_right_eq : splitChild? row27785Orientation.signs box27785_15_gram37_run0 0 0 4 8 (-99666703264143) true = box27785_15_gram37_right := by decide +kernel

private def box27785_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram37_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_15_gram38_run0 : Option (Grid 12) := box27785_15_gram38_run0Rows.map Grid.ofRows
private theorem box27785_15_gram38_run0_eq : (box27785_15_gram37_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_15_gram38_run0 := by decide +kernel

private theorem box27785_15_gram38_run : box27785_15_gram37_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_15_gram38_run0 :=
  box27785_15_gram38_run0_eq

def box27785_15_gram38 : Tree 12 := .close 1 0x8043
private theorem box27785_15_gram38_checked : box27785_15_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram38_run (by decide +kernel)

private def box27785_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram37_right.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b475a4ba847384a08454a3b193b083a2739143b04390438043403132a043b9a27332a0b490a3b873b8b7a8a28780b4ba84a7847384a084b083b043904380434031))).map Grid.toRows)
private def box27785_15_gram39_run0 : Option (Grid 12) := box27785_15_gram39_run0Rows.map Grid.ofRows
private theorem box27785_15_gram39_run0_eq : (box27785_15_gram37_right.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b475a4ba847384a08454a3b193b083a2739143b04390438043403132a043b9a27332a0b490a3b873b8b7a8a28780b4ba84a7847384a084b083b043904380434031)) = box27785_15_gram39_run0 := by decide +kernel

private def box27785_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram39_run0.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b4))).map Grid.toRows)
private def box27785_15_gram39_run32 : Option (Grid 12) := box27785_15_gram39_run32Rows.map Grid.ofRows
private theorem box27785_15_gram39_run32_eq : (box27785_15_gram39_run0.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b4)) = box27785_15_gram39_run32 := by decide +kernel

private def box27785_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram39_run32.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273))).map Grid.toRows)
private def box27785_15_gram39_run64 : Option (Grid 12) := box27785_15_gram39_run64Rows.map Grid.ofRows
private theorem box27785_15_gram39_run64_eq : (box27785_15_gram39_run32.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273)) = box27785_15_gram39_run64 := by decide +kernel

private def box27785_15_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram39_run64.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0))).map Grid.toRows)
private def box27785_15_gram39_run96 : Option (Grid 12) := box27785_15_gram39_run96Rows.map Grid.ofRows
private theorem box27785_15_gram39_run96_eq : (box27785_15_gram39_run64.bind (run row27785Orientation.signs 32 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0)) = box27785_15_gram39_run96 := by decide +kernel

private def box27785_15_gram39_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram39_run96.bind (run row27785Orientation.signs 31 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8))).map Grid.toRows)
private def box27785_15_gram39_run128 : Option (Grid 12) := box27785_15_gram39_run128Rows.map Grid.ofRows
private theorem box27785_15_gram39_run128_eq : (box27785_15_gram39_run96.bind (run row27785Orientation.signs 31 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8)) = box27785_15_gram39_run128 := by decide +kernel

private theorem box27785_15_gram39_run : box27785_15_gram37_right.bind (run row27785Orientation.signs 159 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b475a4ba847384a08454a3b193b083a2739143b04390438043403132a043b9a27332a0b490a3b873b8b7a8a28780b4ba84a7847384a084b083b043904380434031) = box27785_15_gram39_run128 :=
  run_from_eq row27785Orientation.signs 32 127 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b475a4ba847384a08454a3b193b083a2739143b04390438043403132a043b9a27332a0b490a3b873b8b7a8a28780b4ba84a7847384a084b083b043904380434031 box27785_15_gram39_run0_eq (run_from_eq row27785Orientation.signs 32 95 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b4 box27785_15_gram39_run32_eq (run_from_eq row27785Orientation.signs 32 63 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273 box27785_15_gram39_run64_eq (run_from_eq row27785Orientation.signs 32 31 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0 box27785_15_gram39_run96_eq (box27785_15_gram39_run128_eq))))

private def box27785_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram39_run128 0 0 3 4 (113864406407613) false).map Grid.toRows)
private def box27785_15_gram39_left : Option (Grid 12) := box27785_15_gram39_leftRows.map Grid.ofRows
private theorem box27785_15_gram39_left_eq : splitChild? row27785Orientation.signs box27785_15_gram39_run128 0 0 3 4 (113864406407613) false = box27785_15_gram39_left := by decide +kernel

private def box27785_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram39_run128 0 0 3 4 (113864406407613) true).map Grid.toRows)
private def box27785_15_gram39_right : Option (Grid 12) := box27785_15_gram39_rightRows.map Grid.ofRows
private theorem box27785_15_gram39_right_eq : splitChild? row27785Orientation.signs box27785_15_gram39_run128 0 0 3 4 (113864406407613) true = box27785_15_gram39_right := by decide +kernel

private def box27785_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram39_left.bind (run row27785Orientation.signs 32 0x7152753221b021b752b6b26571b475a352a3a273b57132a0b490b240a3b8b7a842b752b6b26573b471a4ba847384a184a08452a3b493b193b083b273a27391438143b043a043904380437532b571403142a032a0))).map Grid.toRows)
private def box27785_15_gram40_run0 : Option (Grid 12) := box27785_15_gram40_run0Rows.map Grid.ofRows
private theorem box27785_15_gram40_run0_eq : (box27785_15_gram39_left.bind (run row27785Orientation.signs 32 0x7152753221b021b752b6b26571b475a352a3a273b57132a0b490b240a3b8b7a842b752b6b26573b471a4ba847384a184a08452a3b493b193b083b273a27391438143b043a043904380437532b571403142a032a0)) = box27785_15_gram40_run0 := by decide +kernel

private def box27785_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram40_run0.bind (run row27785Orientation.signs 10 0x7152753221b021b752b6b26571b475a352a3a273))).map Grid.toRows)
private def box27785_15_gram40_run32 : Option (Grid 12) := box27785_15_gram40_run32Rows.map Grid.ofRows
private theorem box27785_15_gram40_run32_eq : (box27785_15_gram40_run0.bind (run row27785Orientation.signs 10 0x7152753221b021b752b6b26571b475a352a3a273)) = box27785_15_gram40_run32 := by decide +kernel

private theorem box27785_15_gram40_run : box27785_15_gram39_left.bind (run row27785Orientation.signs 42 0x7152753221b021b752b6b26571b475a352a3a273b57132a0b490b240a3b8b7a842b752b6b26573b471a4ba847384a184a08452a3b493b193b083b273a27391438143b043a043904380437532b571403142a032a0) = box27785_15_gram40_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0x7152753221b021b752b6b26571b475a352a3a273b57132a0b490b240a3b8b7a842b752b6b26573b471a4ba847384a184a08452a3b493b193b083b273a27391438143b043a043904380437532b571403142a032a0 box27785_15_gram40_run0_eq (box27785_15_gram40_run32_eq)

def box27785_15_gram40 : Tree 12 := .close 42 0x7152753221b021b752b6b26571b475a352a3a273b57132a0b490b240a3b8b7a842b752b6b26573b471a4ba847384a184a08452a3b493b193b083b273a27391438143b043a043904380437532b571403142a032a0
private theorem box27785_15_gram40_checked : box27785_15_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram40_run (by decide +kernel)

private def box27785_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram39_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_15_gram41_run0 : Option (Grid 12) := box27785_15_gram41_run0Rows.map Grid.ofRows
private theorem box27785_15_gram41_run0_eq : (box27785_15_gram39_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_15_gram41_run0 := by decide +kernel

private theorem box27785_15_gram41_run : box27785_15_gram39_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_15_gram41_run0 :=
  box27785_15_gram41_run0_eq

def box27785_15_gram41 : Tree 12 := .close 1 0x8043
private theorem box27785_15_gram41_checked : box27785_15_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram41_run (by decide +kernel)

def box27785_15_gram39 : Tree 12 := .split 159 0x73b8a1b8b7a852b681b4ba84a084b273a273a2537532b57132a0b49052b680b471a4a08475a3b193b273a2739143b04390437532b571403132a043b9a3b8a1b852b681b471a4ba84a08452a3b273a273a2537532b57132a0b49052b680437532b571403143b9a3b873b8a1b8b7a852b671a4ba84b273a2737532b57132a0b490a1b852b681b471a47384a08475a352a3b193b083b273a273a2539143b043904380437532b571403132a043b9a3b873b8a1b8b7a852b671a4ba84b273a273753232a0b490a3b873b8a1b8b7a852b681b4ba847384a08452a3b193b083b273a2739143b04390438043b541403132a043b9a27332a0b490a3b873b8b7a880b475a4ba847384a08454a3b193b083a2739143b04390438043403132a043b9a27332a0b490a3b873b8b7a8a28780b4ba84a7847384a084b083b043904380434031 3 4 (113864406407613) box27785_15_gram40 box27785_15_gram41
private theorem box27785_15_gram39_checked : box27785_15_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram39_run box27785_15_gram39_left_eq box27785_15_gram39_right_eq box27785_15_gram40_checked box27785_15_gram41_checked

def box27785_15_gram37 : Tree 12 := .split 18 0x327043b980b4b490a098a08780b470b4b3847384b084ba74b4839843b043904380434031 4 8 (-99666703264143) box27785_15_gram38 box27785_15_gram39
private theorem box27785_15_gram37_checked : box27785_15_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram37_run box27785_15_gram37_left_eq box27785_15_gram37_right_eq box27785_15_gram38_checked box27785_15_gram39_checked

def box27785_15_gram25 : Tree 12 := .split 7 0xb490b083b043a784b384b0838043 3 4 (106878883896541) box27785_15_gram26 box27785_15_gram37
theorem box27785_15_gram25_checked : box27785_15_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram25_run box27785_15_gram25_left_eq box27785_15_gram25_right_eq box27785_15_gram26_checked box27785_15_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
