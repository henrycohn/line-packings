module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.Bounds

/-! # Gram checks for row 27136 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram14_left.bind (run row27136Orientation.signs 2 0x64977194))).map Grid.toRows)
private def box27136_5_gram15_run0 : Option (Grid 12) := box27136_5_gram15_run0Rows.map Grid.ofRows
private theorem box27136_5_gram15_run0_eq : (box27136_5_gram14_left.bind (run row27136Orientation.signs 2 0x64977194)) = box27136_5_gram15_run0 := by decide +kernel

private theorem box27136_5_gram15_run : box27136_5_gram14_left.bind (run row27136Orientation.signs 2 0x64977194) = box27136_5_gram15_run0 :=
  box27136_5_gram15_run0_eq

private def box27136_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram15_run0 0 0 3 7 (151269535686787) false).map Grid.toRows)
private def box27136_5_gram15_left : Option (Grid 12) := box27136_5_gram15_leftRows.map Grid.ofRows
private theorem box27136_5_gram15_left_eq : splitChild? row27136Orientation.signs box27136_5_gram15_run0 0 0 3 7 (151269535686787) false = box27136_5_gram15_left := by decide +kernel

private def box27136_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram15_run0 0 0 3 7 (151269535686787) true).map Grid.toRows)
private def box27136_5_gram15_right : Option (Grid 12) := box27136_5_gram15_rightRows.map Grid.ofRows
private theorem box27136_5_gram15_right_eq : splitChild? row27136Orientation.signs box27136_5_gram15_run0 0 0 3 7 (151269535686787) true = box27136_5_gram15_right := by decide +kernel

private def box27136_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram15_left.bind (run row27136Orientation.signs 1 0x8473))).map Grid.toRows)
private def box27136_5_gram16_run0 : Option (Grid 12) := box27136_5_gram16_run0Rows.map Grid.ofRows
private theorem box27136_5_gram16_run0_eq : (box27136_5_gram15_left.bind (run row27136Orientation.signs 1 0x8473)) = box27136_5_gram16_run0 := by decide +kernel

private theorem box27136_5_gram16_run : box27136_5_gram15_left.bind (run row27136Orientation.signs 1 0x8473) = box27136_5_gram16_run0 :=
  box27136_5_gram16_run0_eq

private def box27136_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram16_run0 0 0 4 7 (-88603842179923) false).map Grid.toRows)
private def box27136_5_gram16_left : Option (Grid 12) := box27136_5_gram16_leftRows.map Grid.ofRows
private theorem box27136_5_gram16_left_eq : splitChild? row27136Orientation.signs box27136_5_gram16_run0 0 0 4 7 (-88603842179923) false = box27136_5_gram16_left := by decide +kernel

private def box27136_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram16_run0 0 0 4 7 (-88603842179923) true).map Grid.toRows)
private def box27136_5_gram16_right : Option (Grid 12) := box27136_5_gram16_rightRows.map Grid.ofRows
private theorem box27136_5_gram16_right_eq : splitChild? row27136Orientation.signs box27136_5_gram16_run0 0 0 4 7 (-88603842179923) true = box27136_5_gram16_right := by decide +kernel

private def box27136_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram16_left.bind (run row27136Orientation.signs 20 0xa296a976a6b3769292712190713063a9a697a29797a4639471947094a97493749174907471437043))).map Grid.toRows)
private def box27136_5_gram17_run0 : Option (Grid 12) := box27136_5_gram17_run0Rows.map Grid.ofRows
private theorem box27136_5_gram17_run0_eq : (box27136_5_gram16_left.bind (run row27136Orientation.signs 20 0xa296a976a6b3769292712190713063a9a697a29797a4639471947094a97493749174907471437043)) = box27136_5_gram17_run0 := by decide +kernel

private theorem box27136_5_gram17_run : box27136_5_gram16_left.bind (run row27136Orientation.signs 20 0xa296a976a6b3769292712190713063a9a697a29797a4639471947094a97493749174907471437043) = box27136_5_gram17_run0 :=
  box27136_5_gram17_run0_eq

def box27136_5_gram17 : Tree 12 := .close 20 0xa296a976a6b3769292712190713063a9a697a29797a4639471947094a97493749174907471437043
private theorem box27136_5_gram17_checked : box27136_5_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram17_run (by decide +kernel)

private def box27136_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram16_right.bind (run row27136Orientation.signs 10 0x904380438491a04193baa174b9a371a4a194a974))).map Grid.toRows)
private def box27136_5_gram18_run0 : Option (Grid 12) := box27136_5_gram18_run0Rows.map Grid.ofRows
private theorem box27136_5_gram18_run0_eq : (box27136_5_gram16_right.bind (run row27136Orientation.signs 10 0x904380438491a04193baa174b9a371a4a194a974)) = box27136_5_gram18_run0 := by decide +kernel

private theorem box27136_5_gram18_run : box27136_5_gram16_right.bind (run row27136Orientation.signs 10 0x904380438491a04193baa174b9a371a4a194a974) = box27136_5_gram18_run0 :=
  box27136_5_gram18_run0_eq

private def box27136_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram18_run0 0 0 3 7 (133012912336750) false).map Grid.toRows)
private def box27136_5_gram18_left : Option (Grid 12) := box27136_5_gram18_leftRows.map Grid.ofRows
private theorem box27136_5_gram18_left_eq : splitChild? row27136Orientation.signs box27136_5_gram18_run0 0 0 3 7 (133012912336750) false = box27136_5_gram18_left := by decide +kernel

private def box27136_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram18_run0 0 0 3 7 (133012912336750) true).map Grid.toRows)
private def box27136_5_gram18_right : Option (Grid 12) := box27136_5_gram18_rightRows.map Grid.ofRows
private theorem box27136_5_gram18_right_eq : splitChild? row27136Orientation.signs box27136_5_gram18_run0 0 0 3 7 (133012912336750) true = box27136_5_gram18_right := by decide +kernel

private def box27136_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram18_left.bind (run row27136Orientation.signs 3 0x218082738073))).map Grid.toRows)
private def box27136_5_gram19_run0 : Option (Grid 12) := box27136_5_gram19_run0Rows.map Grid.ofRows
private theorem box27136_5_gram19_run0_eq : (box27136_5_gram18_left.bind (run row27136Orientation.signs 3 0x218082738073)) = box27136_5_gram19_run0 := by decide +kernel

private theorem box27136_5_gram19_run : box27136_5_gram18_left.bind (run row27136Orientation.signs 3 0x218082738073) = box27136_5_gram19_run0 :=
  box27136_5_gram19_run0_eq

private def box27136_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram19_run0 0 0 4 7 (-77000460856217) false).map Grid.toRows)
private def box27136_5_gram19_left : Option (Grid 12) := box27136_5_gram19_leftRows.map Grid.ofRows
private theorem box27136_5_gram19_left_eq : splitChild? row27136Orientation.signs box27136_5_gram19_run0 0 0 4 7 (-77000460856217) false = box27136_5_gram19_left := by decide +kernel

private def box27136_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram19_run0 0 0 4 7 (-77000460856217) true).map Grid.toRows)
private def box27136_5_gram19_right : Option (Grid 12) := box27136_5_gram19_rightRows.map Grid.ofRows
private theorem box27136_5_gram19_right_eq : splitChild? row27136Orientation.signs box27136_5_gram19_run0 0 0 4 7 (-77000460856217) true = box27136_5_gram19_right := by decide +kernel

private def box27136_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram19_left.bind (run row27136Orientation.signs 19 0x732032bab3a9a297b2969276a974b9a3769297819271219097a471a47194a974917490747043))).map Grid.toRows)
private def box27136_5_gram20_run0 : Option (Grid 12) := box27136_5_gram20_run0Rows.map Grid.ofRows
private theorem box27136_5_gram20_run0_eq : (box27136_5_gram19_left.bind (run row27136Orientation.signs 19 0x732032bab3a9a297b2969276a974b9a3769297819271219097a471a47194a974917490747043)) = box27136_5_gram20_run0 := by decide +kernel

private theorem box27136_5_gram20_run : box27136_5_gram19_left.bind (run row27136Orientation.signs 19 0x732032bab3a9a297b2969276a974b9a3769297819271219097a471a47194a974917490747043) = box27136_5_gram20_run0 :=
  box27136_5_gram20_run0_eq

def box27136_5_gram20 : Tree 12 := .close 19 0x732032bab3a9a297b2969276a974b9a3769297819271219097a471a47194a974917490747043
private theorem box27136_5_gram20_checked : box27136_5_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box27136_5_gram20_run (by decide +kernel)

private def box27136_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram19_right.bind (run row27136Orientation.signs 32 0xb96292bab2a992a7b2969276a274a2b3b9a3769292714231219093ba32ba92a742a7b2969276a974a2b3b9a3904376929781927121903270714093bab296927670a4a9749174a074b9a39043769297819271a0417041219093ba71a4a974a174))).map Grid.toRows)
private def box27136_5_gram21_run0 : Option (Grid 12) := box27136_5_gram21_run0Rows.map Grid.ofRows
private theorem box27136_5_gram21_run0_eq : (box27136_5_gram19_right.bind (run row27136Orientation.signs 32 0xb96292bab2a992a7b2969276a274a2b3b9a3769292714231219093ba32ba92a742a7b2969276a974a2b3b9a3904376929781927121903270714093bab296927670a4a9749174a074b9a39043769297819271a0417041219093ba71a4a974a174)) = box27136_5_gram21_run0 := by decide +kernel

private def box27136_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram21_run0.bind (run row27136Orientation.signs 16 0xb96292bab2a992a7b2969276a274a2b3b9a3769292714231219093ba32ba92a7))).map Grid.toRows)
private def box27136_5_gram21_run32 : Option (Grid 12) := box27136_5_gram21_run32Rows.map Grid.ofRows
private theorem box27136_5_gram21_run32_eq : (box27136_5_gram21_run0.bind (run row27136Orientation.signs 16 0xb96292bab2a992a7b2969276a274a2b3b9a3769292714231219093ba32ba92a7)) = box27136_5_gram21_run32 := by decide +kernel

private theorem box27136_5_gram21_run : box27136_5_gram19_right.bind (run row27136Orientation.signs 48 0xb96292bab2a992a7b2969276a274a2b3b9a3769292714231219093ba32ba92a742a7b2969276a974a2b3b9a3904376929781927121903270714093bab296927670a4a9749174a074b9a39043769297819271a0417041219093ba71a4a974a174) = box27136_5_gram21_run32 :=
  run_from_eq row27136Orientation.signs 32 16 0xb96292bab2a992a7b2969276a274a2b3b9a3769292714231219093ba32ba92a742a7b2969276a974a2b3b9a3904376929781927121903270714093bab296927670a4a9749174a074b9a39043769297819271a0417041219093ba71a4a974a174 box27136_5_gram21_run0_eq (box27136_5_gram21_run32_eq)

def box27136_5_gram21 : Tree 12 := .close 48 0xb96292bab2a992a7b2969276a274a2b3b9a3769292714231219093ba32ba92a742a7b2969276a974a2b3b9a3904376929781927121903270714093bab296927670a4a9749174a074b9a39043769297819271a0417041219093ba71a4a974a174
private theorem box27136_5_gram21_checked : box27136_5_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram21_run (by decide +kernel)

def box27136_5_gram19 : Tree 12 := .split 3 0x218082738073 4 7 (-77000460856217) box27136_5_gram20 box27136_5_gram21
private theorem box27136_5_gram19_checked : box27136_5_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram19_run box27136_5_gram19_left_eq box27136_5_gram19_right_eq box27136_5_gram20_checked box27136_5_gram21_checked

private def box27136_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram18_right.bind (run row27136Orientation.signs 32 0x76a4a674a6b364b376926492b48297629281428182714231b4a02130632032ba63a960a9a697a297b2969276b084a974b9a381438043769260728491978192818271b4a021909270327071407130b0a9b498639493749174a07490748473b07371437043))).map Grid.toRows)
private def box27136_5_gram22_run0 : Option (Grid 12) := box27136_5_gram22_run0Rows.map Grid.ofRows
private theorem box27136_5_gram22_run0_eq : (box27136_5_gram18_right.bind (run row27136Orientation.signs 32 0x76a4a674a6b364b376926492b48297629281428182714231b4a02130632032ba63a960a9a697a297b2969276b084a974b9a381438043769260728491978192818271b4a021909270327071407130b0a9b498639493749174a07490748473b07371437043)) = box27136_5_gram22_run0 := by decide +kernel

private def box27136_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram22_run0.bind (run row27136Orientation.signs 18 0x76a4a674a6b364b376926492b48297629281428182714231b4a02130632032ba63a960a9))).map Grid.toRows)
private def box27136_5_gram22_run32 : Option (Grid 12) := box27136_5_gram22_run32Rows.map Grid.ofRows
private theorem box27136_5_gram22_run32_eq : (box27136_5_gram22_run0.bind (run row27136Orientation.signs 18 0x76a4a674a6b364b376926492b48297629281428182714231b4a02130632032ba63a960a9)) = box27136_5_gram22_run32 := by decide +kernel

private theorem box27136_5_gram22_run : box27136_5_gram18_right.bind (run row27136Orientation.signs 50 0x76a4a674a6b364b376926492b48297629281428182714231b4a02130632032ba63a960a9a697a297b2969276b084a974b9a381438043769260728491978192818271b4a021909270327071407130b0a9b498639493749174a07490748473b07371437043) = box27136_5_gram22_run32 :=
  run_from_eq row27136Orientation.signs 32 18 0x76a4a674a6b364b376926492b48297629281428182714231b4a02130632032ba63a960a9a697a297b2969276b084a974b9a381438043769260728491978192818271b4a021909270327071407130b0a9b498639493749174a07490748473b07371437043 box27136_5_gram22_run0_eq (box27136_5_gram22_run32_eq)

def box27136_5_gram22 : Tree 12 := .close 50 0x76a4a674a6b364b376926492b48297629281428182714231b4a02130632032ba63a960a9a697a297b2969276b084a974b9a381438043769260728491978192818271b4a021909270327071407130b0a9b498639493749174a07490748473b07371437043
private theorem box27136_5_gram22_checked : box27136_5_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram22_run (by decide +kernel)

def box27136_5_gram18 : Tree 12 := .split 10 0x904380438491a04193baa174b9a371a4a194a974 3 7 (133012912336750) box27136_5_gram19 box27136_5_gram22
private theorem box27136_5_gram18_checked : box27136_5_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram18_run box27136_5_gram18_left_eq box27136_5_gram18_right_eq box27136_5_gram19_checked box27136_5_gram22_checked

def box27136_5_gram16 : Tree 12 := .split 1 0x8473 4 7 (-88603842179923) box27136_5_gram17 box27136_5_gram18
private theorem box27136_5_gram16_checked : box27136_5_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram16_run box27136_5_gram16_left_eq box27136_5_gram16_right_eq box27136_5_gram17_checked box27136_5_gram18_checked

private def box27136_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram15_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_5_gram23_run0 : Option (Grid 12) := box27136_5_gram23_run0Rows.map Grid.ofRows
private theorem box27136_5_gram23_run0_eq : (box27136_5_gram15_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_5_gram23_run0 := by decide +kernel

private theorem box27136_5_gram23_run : box27136_5_gram15_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_5_gram23_run0 :=
  box27136_5_gram23_run0_eq

def box27136_5_gram23 : Tree 12 := .close 1 0x7043
private theorem box27136_5_gram23_checked : box27136_5_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box27136_5_gram23_run (by decide +kernel)

def box27136_5_gram15 : Tree 12 := .split 2 0x64977194 3 7 (151269535686787) box27136_5_gram16 box27136_5_gram23
theorem box27136_5_gram15_checked : box27136_5_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box27136_5_gram15_run box27136_5_gram15_left_eq box27136_5_gram15_right_eq box27136_5_gram16_checked box27136_5_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
