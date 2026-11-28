module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds

/-! # Gram checks for row 27136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram18_left.bind (run row27136Orientation.signs 3 0x649771947043))).map Grid.toRows)
private def box27136_8_gram19_run0 : Option (Grid 12) := box27136_8_gram19_run0Rows.map Grid.ofRows
private theorem box27136_8_gram19_run0_eq : (box27136_8_gram18_left.bind (run row27136Orientation.signs 3 0x649771947043)) = box27136_8_gram19_run0 := by decide +kernel

private theorem box27136_8_gram19_run : box27136_8_gram18_left.bind (run row27136Orientation.signs 3 0x649771947043) = box27136_8_gram19_run0 :=
  box27136_8_gram19_run0_eq

private def box27136_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram19_run0 0 0 3 7 (149444901823357) false).map Grid.toRows)
private def box27136_8_gram19_left : Option (Grid 12) := box27136_8_gram19_leftRows.map Grid.ofRows
private theorem box27136_8_gram19_left_eq : splitChild? row27136Orientation.signs box27136_8_gram19_run0 0 0 3 7 (149444901823357) false = box27136_8_gram19_left := by decide +kernel

private def box27136_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram19_run0 0 0 3 7 (149444901823357) true).map Grid.toRows)
private def box27136_8_gram19_right : Option (Grid 12) := box27136_8_gram19_rightRows.map Grid.ofRows
private theorem box27136_8_gram19_right_eq : splitChild? row27136Orientation.signs box27136_8_gram19_run0 0 0 3 7 (149444901823357) true = box27136_8_gram19_right := by decide +kernel

private theorem box27136_8_gram20_run : box27136_8_gram19_left.bind (run row27136Orientation.signs 0 0x0) = box27136_8_gram19_left :=
  run_from_zero row27136Orientation.signs 0 box27136_8_gram19_left

private def box27136_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram19_left 0 0 4 7 (-90229853952007) false).map Grid.toRows)
private def box27136_8_gram20_left : Option (Grid 12) := box27136_8_gram20_leftRows.map Grid.ofRows
private theorem box27136_8_gram20_left_eq : splitChild? row27136Orientation.signs box27136_8_gram19_left 0 0 4 7 (-90229853952007) false = box27136_8_gram20_left := by decide +kernel

private def box27136_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram19_left 0 0 4 7 (-90229853952007) true).map Grid.toRows)
private def box27136_8_gram20_right : Option (Grid 12) := box27136_8_gram20_rightRows.map Grid.ofRows
private theorem box27136_8_gram20_right_eq : splitChild? row27136Orientation.signs box27136_8_gram19_left 0 0 4 7 (-90229853952007) true = box27136_8_gram20_right := by decide +kernel

private def box27136_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram20_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_8_gram21_run0 : Option (Grid 12) := box27136_8_gram21_run0Rows.map Grid.ofRows
private theorem box27136_8_gram21_run0_eq : (box27136_8_gram20_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_8_gram21_run0 := by decide +kernel

private theorem box27136_8_gram21_run : box27136_8_gram20_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_8_gram21_run0 :=
  box27136_8_gram21_run0_eq

def box27136_8_gram21 : Tree 12 := .close 1 0x7043
private theorem box27136_8_gram21_checked : box27136_8_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram21_run (by decide +kernel)

private def box27136_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram20_right.bind (run row27136Orientation.signs 7 0xa041a174904371a4a194a9749374))).map Grid.toRows)
private def box27136_8_gram22_run0 : Option (Grid 12) := box27136_8_gram22_run0Rows.map Grid.ofRows
private theorem box27136_8_gram22_run0_eq : (box27136_8_gram20_right.bind (run row27136Orientation.signs 7 0xa041a174904371a4a194a9749374)) = box27136_8_gram22_run0 := by decide +kernel

private theorem box27136_8_gram22_run : box27136_8_gram20_right.bind (run row27136Orientation.signs 7 0xa041a174904371a4a194a9749374) = box27136_8_gram22_run0 :=
  box27136_8_gram22_run0_eq

private def box27136_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram22_run0 0 0 3 7 (133139212386386) false).map Grid.toRows)
private def box27136_8_gram22_left : Option (Grid 12) := box27136_8_gram22_leftRows.map Grid.ofRows
private theorem box27136_8_gram22_left_eq : splitChild? row27136Orientation.signs box27136_8_gram22_run0 0 0 3 7 (133139212386386) false = box27136_8_gram22_left := by decide +kernel

private def box27136_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram22_run0 0 0 3 7 (133139212386386) true).map Grid.toRows)
private def box27136_8_gram22_right : Option (Grid 12) := box27136_8_gram22_rightRows.map Grid.ofRows
private theorem box27136_8_gram22_right_eq : splitChild? row27136Orientation.signs box27136_8_gram22_run0 0 0 3 7 (133139212386386) true = box27136_8_gram22_right := by decide +kernel

private def box27136_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram22_left.bind (run row27136Orientation.signs 5 0x21902180b78382738073))).map Grid.toRows)
private def box27136_8_gram23_run0 : Option (Grid 12) := box27136_8_gram23_run0Rows.map Grid.ofRows
private theorem box27136_8_gram23_run0_eq : (box27136_8_gram22_left.bind (run row27136Orientation.signs 5 0x21902180b78382738073)) = box27136_8_gram23_run0 := by decide +kernel

private theorem box27136_8_gram23_run : box27136_8_gram22_left.bind (run row27136Orientation.signs 5 0x21902180b78382738073) = box27136_8_gram23_run0 :=
  box27136_8_gram23_run0_eq

private def box27136_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram23_run0 0 0 4 7 (-78896717359688) false).map Grid.toRows)
private def box27136_8_gram23_left : Option (Grid 12) := box27136_8_gram23_leftRows.map Grid.ofRows
private theorem box27136_8_gram23_left_eq : splitChild? row27136Orientation.signs box27136_8_gram23_run0 0 0 4 7 (-78896717359688) false = box27136_8_gram23_left := by decide +kernel

private def box27136_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram23_run0 0 0 4 7 (-78896717359688) true).map Grid.toRows)
private def box27136_8_gram23_right : Option (Grid 12) := box27136_8_gram23_rightRows.map Grid.ofRows
private theorem box27136_8_gram23_right_eq : splitChild? row27136Orientation.signs box27136_8_gram23_run0 0 0 4 7 (-78896717359688) true = box27136_8_gram23_right := by decide +kernel

private def box27136_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram23_left.bind (run row27136Orientation.signs 32 0x70627691978161b0b0a960a9a697b1a5b084a974a174a074a6b38143804376926072849197819271b4a02190b430b0a997a471a4639471947094a97493749174a0749074b4838473b0737043))).map Grid.toRows)
private def box27136_8_gram24_run0 : Option (Grid 12) := box27136_8_gram24_run0Rows.map Grid.ofRows
private theorem box27136_8_gram24_run0_eq : (box27136_8_gram23_left.bind (run row27136Orientation.signs 32 0x70627691978161b0b0a960a9a697b1a5b084a974a174a074a6b38143804376926072849197819271b4a02190b430b0a997a471a4639471947094a97493749174a0749074b4838473b0737043)) = box27136_8_gram24_run0 := by decide +kernel

private def box27136_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram24_run0.bind (run row27136Orientation.signs 6 0x70627691978161b0b0a960a9))).map Grid.toRows)
private def box27136_8_gram24_run32 : Option (Grid 12) := box27136_8_gram24_run32Rows.map Grid.ofRows
private theorem box27136_8_gram24_run32_eq : (box27136_8_gram24_run0.bind (run row27136Orientation.signs 6 0x70627691978161b0b0a960a9)) = box27136_8_gram24_run32 := by decide +kernel

private theorem box27136_8_gram24_run : box27136_8_gram23_left.bind (run row27136Orientation.signs 38 0x70627691978161b0b0a960a9a697b1a5b084a974a174a074a6b38143804376926072849197819271b4a02190b430b0a997a471a4639471947094a97493749174a0749074b4838473b0737043) = box27136_8_gram24_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x70627691978161b0b0a960a9a697b1a5b084a974a174a074a6b38143804376926072849197819271b4a02190b430b0a997a471a4639471947094a97493749174a0749074b4838473b0737043 box27136_8_gram24_run0_eq (box27136_8_gram24_run32_eq)

def box27136_8_gram24 : Tree 12 := .close 38 0x70627691978161b0b0a960a9a697b1a5b084a974a174a074a6b38143804376926072849197819271b4a02190b430b0a997a471a4639471947094a97493749174a0749074b4838473b0737043
private theorem box27136_8_gram24_checked : box27136_8_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27136_8_gram24_run (by decide +kernel)

private def box27136_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram23_right.bind (run row27136Orientation.signs 32 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b37692927142312190321042a7b2969276a2b37692927121903210b2969276b9a37692927121909276a9747692978192719041219092769174907476929781927171a470a493749174a074))).map Grid.toRows)
private def box27136_8_gram25_run0 : Option (Grid 12) := box27136_8_gram25_run0Rows.map Grid.ofRows
private theorem box27136_8_gram25_run0_eq : (box27136_8_gram23_right.bind (run row27136Orientation.signs 32 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b37692927142312190321042a7b2969276a2b37692927121903210b2969276b9a37692927121909276a9747692978192719041219092769174907476929781927171a470a493749174a074)) = box27136_8_gram25_run0 := by decide +kernel

private def box27136_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram25_run0.bind (run row27136Orientation.signs 32 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b376929271423121903210))).map Grid.toRows)
private def box27136_8_gram25_run32 : Option (Grid 12) := box27136_8_gram25_run32Rows.map Grid.ofRows
private theorem box27136_8_gram25_run32_eq : (box27136_8_gram25_run0.bind (run row27136Orientation.signs 32 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b376929271423121903210)) = box27136_8_gram25_run32 := by decide +kernel

private def box27136_8_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram25_run32.bind (run row27136Orientation.signs 32 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7))).map Grid.toRows)
private def box27136_8_gram25_run64 : Option (Grid 12) := box27136_8_gram25_run64Rows.map Grid.ofRows
private theorem box27136_8_gram25_run64_eq : (box27136_8_gram25_run32.bind (run row27136Orientation.signs 32 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7)) = box27136_8_gram25_run64 := by decide +kernel

private theorem box27136_8_gram25_run : box27136_8_gram23_right.bind (run row27136Orientation.signs 96 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b37692927142312190321042a7b2969276a2b37692927121903210b2969276b9a37692927121909276a9747692978192719041219092769174907476929781927171a470a493749174a074) = box27136_8_gram25_run64 :=
  run_from_eq row27136Orientation.signs 32 64 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b37692927142312190321042a7b2969276a2b37692927121903210b2969276b9a37692927121909276a9747692978192719041219092769174907476929781927171a470a493749174a074 box27136_8_gram25_run0_eq (run_from_eq row27136Orientation.signs 32 32 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b376929271423121903210 box27136_8_gram25_run32_eq (box27136_8_gram25_run64_eq))

def box27136_8_gram25 : Tree 12 := .close 96 0x92bab2a992a792b6b296a2749274a2b3b2a342313240214032ba42a7b296a274a2b342312190324092a742a7b2969276a274a2b3769242312190324092a742a7b296a274a2b3324092a742a7b296a274a2b3927142312190324042a7b2969276a274a2b3769292712190324042a7b2969276a274a2b37692927142312190321042a7b2969276a2b37692927121903210b2969276b9a37692927121909276a9747692978192719041219092769174907476929781927171a470a493749174a074
private theorem box27136_8_gram25_checked : box27136_8_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram25_run (by decide +kernel)

def box27136_8_gram23 : Tree 12 := .split 5 0x21902180b78382738073 4 7 (-78896717359688) box27136_8_gram24 box27136_8_gram25
private theorem box27136_8_gram23_checked : box27136_8_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram23_run box27136_8_gram23_left_eq box27136_8_gram23_right_eq box27136_8_gram24_checked box27136_8_gram25_checked

private def box27136_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram22_right.bind (run row27136Orientation.signs 26 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a376926072978192712190327097407130639493749174907471437043))).map Grid.toRows)
private def box27136_8_gram26_run0 : Option (Grid 12) := box27136_8_gram26_run0Rows.map Grid.ofRows
private theorem box27136_8_gram26_run0_eq : (box27136_8_gram22_right.bind (run row27136Orientation.signs 26 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a376926072978192712190327097407130639493749174907471437043)) = box27136_8_gram26_run0 := by decide +kernel

private theorem box27136_8_gram26_run : box27136_8_gram22_right.bind (run row27136Orientation.signs 26 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a376926072978192712190327097407130639493749174907471437043) = box27136_8_gram26_run0 :=
  box27136_8_gram26_run0_eq

def box27136_8_gram26 : Tree 12 := .close 26 0x632063ba32ba63a960a9a697a297b2969276a974a6b3b9a376926072978192712190327097407130639493749174907471437043
private theorem box27136_8_gram26_checked : box27136_8_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram26_run (by decide +kernel)

def box27136_8_gram22 : Tree 12 := .split 7 0xa041a174904371a4a194a9749374 3 7 (133139212386386) box27136_8_gram23 box27136_8_gram26
private theorem box27136_8_gram22_checked : box27136_8_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram22_run box27136_8_gram22_left_eq box27136_8_gram22_right_eq box27136_8_gram23_checked box27136_8_gram26_checked

def box27136_8_gram20 : Tree 12 := .split 0 0x0 4 7 (-90229853952007) box27136_8_gram21 box27136_8_gram22
private theorem box27136_8_gram20_checked : box27136_8_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram20_run box27136_8_gram20_left_eq box27136_8_gram20_right_eq box27136_8_gram21_checked box27136_8_gram22_checked

private def box27136_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram19_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_8_gram27_run0 : Option (Grid 12) := box27136_8_gram27_run0Rows.map Grid.ofRows
private theorem box27136_8_gram27_run0_eq : (box27136_8_gram19_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_8_gram27_run0 := by decide +kernel

private theorem box27136_8_gram27_run : box27136_8_gram19_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_8_gram27_run0 :=
  box27136_8_gram27_run0_eq

def box27136_8_gram27 : Tree 12 := .close 1 0x7043
private theorem box27136_8_gram27_checked : box27136_8_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27136_8_gram27_run (by decide +kernel)

def box27136_8_gram19 : Tree 12 := .split 3 0x649771947043 3 7 (149444901823357) box27136_8_gram20 box27136_8_gram27
theorem box27136_8_gram19_checked : box27136_8_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram19_run box27136_8_gram19_left_eq box27136_8_gram19_right_eq box27136_8_gram20_checked box27136_8_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
