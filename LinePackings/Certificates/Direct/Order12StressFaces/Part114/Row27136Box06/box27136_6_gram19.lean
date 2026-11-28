module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06.Bounds

/-! # Gram checks for row 27136 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram18_left.bind (run row27136Orientation.signs 2 0x64977194))).map Grid.toRows)
private def box27136_6_gram19_run0 : Option (Grid 12) := box27136_6_gram19_run0Rows.map Grid.ofRows
private theorem box27136_6_gram19_run0_eq : (box27136_6_gram18_left.bind (run row27136Orientation.signs 2 0x64977194)) = box27136_6_gram19_run0 := by decide +kernel

private theorem box27136_6_gram19_run : box27136_6_gram18_left.bind (run row27136Orientation.signs 2 0x64977194) = box27136_6_gram19_run0 :=
  box27136_6_gram19_run0_eq

private def box27136_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram19_run0 0 0 3 7 (150712426496905) false).map Grid.toRows)
private def box27136_6_gram19_left : Option (Grid 12) := box27136_6_gram19_leftRows.map Grid.ofRows
private theorem box27136_6_gram19_left_eq : splitChild? row27136Orientation.signs box27136_6_gram19_run0 0 0 3 7 (150712426496905) false = box27136_6_gram19_left := by decide +kernel

private def box27136_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram19_run0 0 0 3 7 (150712426496905) true).map Grid.toRows)
private def box27136_6_gram19_right : Option (Grid 12) := box27136_6_gram19_rightRows.map Grid.ofRows
private theorem box27136_6_gram19_right_eq : splitChild? row27136Orientation.signs box27136_6_gram19_run0 0 0 3 7 (150712426496905) true = box27136_6_gram19_right := by decide +kernel

private theorem box27136_6_gram20_run : box27136_6_gram19_left.bind (run row27136Orientation.signs 0 0x0) = box27136_6_gram19_left :=
  run_from_zero row27136Orientation.signs 0 box27136_6_gram19_left

private def box27136_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram19_left 0 0 4 7 (-89152886138337) false).map Grid.toRows)
private def box27136_6_gram20_left : Option (Grid 12) := box27136_6_gram20_leftRows.map Grid.ofRows
private theorem box27136_6_gram20_left_eq : splitChild? row27136Orientation.signs box27136_6_gram19_left 0 0 4 7 (-89152886138337) false = box27136_6_gram20_left := by decide +kernel

private def box27136_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram19_left 0 0 4 7 (-89152886138337) true).map Grid.toRows)
private def box27136_6_gram20_right : Option (Grid 12) := box27136_6_gram20_rightRows.map Grid.ofRows
private theorem box27136_6_gram20_right_eq : splitChild? row27136Orientation.signs box27136_6_gram19_left 0 0 4 7 (-89152886138337) true = box27136_6_gram20_right := by decide +kernel

private def box27136_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram20_left.bind (run row27136Orientation.signs 22 0xba63a6926372a6327632a29092703270a9409740734063a9a697a297a09797a463947094a974937490747043))).map Grid.toRows)
private def box27136_6_gram21_run0 : Option (Grid 12) := box27136_6_gram21_run0Rows.map Grid.ofRows
private theorem box27136_6_gram21_run0_eq : (box27136_6_gram20_left.bind (run row27136Orientation.signs 22 0xba63a6926372a6327632a29092703270a9409740734063a9a697a297a09797a463947094a974937490747043)) = box27136_6_gram21_run0 := by decide +kernel

private theorem box27136_6_gram21_run : box27136_6_gram20_left.bind (run row27136Orientation.signs 22 0xba63a6926372a6327632a29092703270a9409740734063a9a697a297a09797a463947094a974937490747043) = box27136_6_gram21_run0 :=
  box27136_6_gram21_run0_eq

def box27136_6_gram21 : Tree 12 := .close 22 0xba63a6926372a6327632a29092703270a9409740734063a9a697a297a09797a463947094a974937490747043
private theorem box27136_6_gram21_checked : box27136_6_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram21_run (by decide +kernel)

private def box27136_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram20_right.bind (run row27136Orientation.signs 8 0xa041a174b9a3904371a4a194a9749374))).map Grid.toRows)
private def box27136_6_gram22_run0 : Option (Grid 12) := box27136_6_gram22_run0Rows.map Grid.ofRows
private theorem box27136_6_gram22_run0_eq : (box27136_6_gram20_right.bind (run row27136Orientation.signs 8 0xa041a174b9a3904371a4a194a9749374)) = box27136_6_gram22_run0 := by decide +kernel

private theorem box27136_6_gram22_run : box27136_6_gram20_right.bind (run row27136Orientation.signs 8 0xa041a174b9a3904371a4a194a9749374) = box27136_6_gram22_run0 :=
  box27136_6_gram22_run0_eq

private def box27136_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram22_run0 0 0 3 7 (133079903690931) false).map Grid.toRows)
private def box27136_6_gram22_left : Option (Grid 12) := box27136_6_gram22_leftRows.map Grid.ofRows
private theorem box27136_6_gram22_left_eq : splitChild? row27136Orientation.signs box27136_6_gram22_run0 0 0 3 7 (133079903690931) false = box27136_6_gram22_left := by decide +kernel

private def box27136_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram22_run0 0 0 3 7 (133079903690931) true).map Grid.toRows)
private def box27136_6_gram22_right : Option (Grid 12) := box27136_6_gram22_rightRows.map Grid.ofRows
private theorem box27136_6_gram22_right_eq : splitChild? row27136Orientation.signs box27136_6_gram22_run0 0 0 3 7 (133079903690931) true = box27136_6_gram22_right := by decide +kernel

private def box27136_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram22_left.bind (run row27136Orientation.signs 6 0x21808043b783847382738073))).map Grid.toRows)
private def box27136_6_gram23_run0 : Option (Grid 12) := box27136_6_gram23_run0Rows.map Grid.ofRows
private theorem box27136_6_gram23_run0_eq : (box27136_6_gram22_left.bind (run row27136Orientation.signs 6 0x21808043b783847382738073)) = box27136_6_gram23_run0 := by decide +kernel

private theorem box27136_6_gram23_run : box27136_6_gram22_left.bind (run row27136Orientation.signs 6 0x21808043b783847382738073) = box27136_6_gram23_run0 :=
  box27136_6_gram23_run0_eq

private def box27136_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram23_run0 0 0 4 7 (-77638089796277) false).map Grid.toRows)
private def box27136_6_gram23_left : Option (Grid 12) := box27136_6_gram23_leftRows.map Grid.ofRows
private theorem box27136_6_gram23_left_eq : splitChild? row27136Orientation.signs box27136_6_gram23_run0 0 0 4 7 (-77638089796277) false = box27136_6_gram23_left := by decide +kernel

private def box27136_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram23_run0 0 0 4 7 (-77638089796277) true).map Grid.toRows)
private def box27136_6_gram23_right : Option (Grid 12) := box27136_6_gram23_rightRows.map Grid.ofRows
private theorem box27136_6_gram23_right_eq : splitChild? row27136Orientation.signs box27136_6_gram23_run0 0 0 4 7 (-77638089796277) true = box27136_6_gram23_right := by decide +kernel

private def box27136_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram23_left.bind (run row27136Orientation.signs 29 0x9762769161b092baa2b9b2a9b0a960a9a697a297b296927661b5b1a5a974a1747692607297819271219097a471a471949174a0749074b0737043))).map Grid.toRows)
private def box27136_6_gram24_run0 : Option (Grid 12) := box27136_6_gram24_run0Rows.map Grid.ofRows
private theorem box27136_6_gram24_run0_eq : (box27136_6_gram23_left.bind (run row27136Orientation.signs 29 0x9762769161b092baa2b9b2a9b0a960a9a697a297b296927661b5b1a5a974a1747692607297819271219097a471a471949174a0749074b0737043)) = box27136_6_gram24_run0 := by decide +kernel

private theorem box27136_6_gram24_run : box27136_6_gram23_left.bind (run row27136Orientation.signs 29 0x9762769161b092baa2b9b2a9b0a960a9a697a297b296927661b5b1a5a974a1747692607297819271219097a471a471949174a0749074b0737043) = box27136_6_gram24_run0 :=
  box27136_6_gram24_run0_eq

def box27136_6_gram24 : Tree 12 := .close 29 0x9762769161b092baa2b9b2a9b0a960a9a697a297b296927661b5b1a5a974a1747692607297819271219097a471a471949174a0749074b0737043
private theorem box27136_6_gram24_checked : box27136_6_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27136_6_gram24_run (by decide +kernel)

private def box27136_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram23_right.bind (run row27136Orientation.signs 32 0x412042a7a274a2b342313240213032ba42a7b296a274a2b3927142312190324042a7b2969276a2b3b9a3769292712190b29697819271904121903270927670a4a9749174a074b9a390437692978192717041219093ba71a4a974))).map Grid.toRows)
private def box27136_6_gram25_run0 : Option (Grid 12) := box27136_6_gram25_run0Rows.map Grid.ofRows
private theorem box27136_6_gram25_run0_eq : (box27136_6_gram23_right.bind (run row27136Orientation.signs 32 0x412042a7a274a2b342313240213032ba42a7b296a274a2b3927142312190324042a7b2969276a2b3b9a3769292712190b29697819271904121903270927670a4a9749174a074b9a390437692978192717041219093ba71a4a974)) = box27136_6_gram25_run0 := by decide +kernel

private def box27136_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram25_run0.bind (run row27136Orientation.signs 13 0x412042a7a274a2b342313240213032ba42a7b296a274a2b39271))).map Grid.toRows)
private def box27136_6_gram25_run32 : Option (Grid 12) := box27136_6_gram25_run32Rows.map Grid.ofRows
private theorem box27136_6_gram25_run32_eq : (box27136_6_gram25_run0.bind (run row27136Orientation.signs 13 0x412042a7a274a2b342313240213032ba42a7b296a274a2b39271)) = box27136_6_gram25_run32 := by decide +kernel

private theorem box27136_6_gram25_run : box27136_6_gram23_right.bind (run row27136Orientation.signs 45 0x412042a7a274a2b342313240213032ba42a7b296a274a2b3927142312190324042a7b2969276a2b3b9a3769292712190b29697819271904121903270927670a4a9749174a074b9a390437692978192717041219093ba71a4a974) = box27136_6_gram25_run32 :=
  run_from_eq row27136Orientation.signs 32 13 0x412042a7a274a2b342313240213032ba42a7b296a274a2b3927142312190324042a7b2969276a2b3b9a3769292712190b29697819271904121903270927670a4a9749174a074b9a390437692978192717041219093ba71a4a974 box27136_6_gram25_run0_eq (box27136_6_gram25_run32_eq)

def box27136_6_gram25 : Tree 12 := .close 45 0x412042a7a274a2b342313240213032ba42a7b296a274a2b3927142312190324042a7b2969276a2b3b9a3769292712190b29697819271904121903270927670a4a9749174a074b9a390437692978192717041219093ba71a4a974
private theorem box27136_6_gram25_checked : box27136_6_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram25_run (by decide +kernel)

def box27136_6_gram23 : Tree 12 := .split 6 0x21808043b783847382738073 4 7 (-77638089796277) box27136_6_gram24 box27136_6_gram25
private theorem box27136_6_gram23_checked : box27136_6_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram23_run box27136_6_gram23_left_eq box27136_6_gram23_right_eq box27136_6_gram24_checked box27136_6_gram25_checked

private def box27136_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram22_right.bind (run row27136Orientation.signs 25 0x70437032732032baa297b2969276a974b9a37692978192818271219021809270827032707130937491749074807371437043))).map Grid.toRows)
private def box27136_6_gram26_run0 : Option (Grid 12) := box27136_6_gram26_run0Rows.map Grid.ofRows
private theorem box27136_6_gram26_run0_eq : (box27136_6_gram22_right.bind (run row27136Orientation.signs 25 0x70437032732032baa297b2969276a974b9a37692978192818271219021809270827032707130937491749074807371437043)) = box27136_6_gram26_run0 := by decide +kernel

private theorem box27136_6_gram26_run : box27136_6_gram22_right.bind (run row27136Orientation.signs 25 0x70437032732032baa297b2969276a974b9a37692978192818271219021809270827032707130937491749074807371437043) = box27136_6_gram26_run0 :=
  box27136_6_gram26_run0_eq

def box27136_6_gram26 : Tree 12 := .close 25 0x70437032732032baa297b2969276a974b9a37692978192818271219021809270827032707130937491749074807371437043
private theorem box27136_6_gram26_checked : box27136_6_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram26_run (by decide +kernel)

def box27136_6_gram22 : Tree 12 := .split 8 0xa041a174b9a3904371a4a194a9749374 3 7 (133079903690931) box27136_6_gram23 box27136_6_gram26
private theorem box27136_6_gram22_checked : box27136_6_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27136_6_gram22_run box27136_6_gram22_left_eq box27136_6_gram22_right_eq box27136_6_gram23_checked box27136_6_gram26_checked

def box27136_6_gram20 : Tree 12 := .split 0 0x0 4 7 (-89152886138337) box27136_6_gram21 box27136_6_gram22
private theorem box27136_6_gram20_checked : box27136_6_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram20_run box27136_6_gram20_left_eq box27136_6_gram20_right_eq box27136_6_gram21_checked box27136_6_gram22_checked

private def box27136_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram19_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_6_gram27_run0 : Option (Grid 12) := box27136_6_gram27_run0Rows.map Grid.ofRows
private theorem box27136_6_gram27_run0_eq : (box27136_6_gram19_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_6_gram27_run0 := by decide +kernel

private theorem box27136_6_gram27_run : box27136_6_gram19_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_6_gram27_run0 :=
  box27136_6_gram27_run0_eq

def box27136_6_gram27 : Tree 12 := .close 1 0x7043
private theorem box27136_6_gram27_checked : box27136_6_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27136_6_gram27_run (by decide +kernel)

def box27136_6_gram19 : Tree 12 := .split 2 0x64977194 3 7 (150712426496905) box27136_6_gram20 box27136_6_gram27
theorem box27136_6_gram19_checked : box27136_6_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27136_6_gram19_run box27136_6_gram19_left_eq box27136_6_gram19_right_eq box27136_6_gram20_checked box27136_6_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
