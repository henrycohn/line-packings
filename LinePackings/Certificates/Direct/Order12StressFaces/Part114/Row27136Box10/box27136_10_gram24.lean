module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

/-! # Gram checks for row 27136 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram23_left.bind (run row27136Orientation.signs 8 0xb0a36394a094904364977194a9749374))).map Grid.toRows)
private def box27136_10_gram24_run0 : Option (Grid 12) := box27136_10_gram24_run0Rows.map Grid.ofRows
private theorem box27136_10_gram24_run0_eq : (box27136_10_gram23_left.bind (run row27136Orientation.signs 8 0xb0a36394a094904364977194a9749374)) = box27136_10_gram24_run0 := by decide +kernel

private theorem box27136_10_gram24_run : box27136_10_gram23_left.bind (run row27136Orientation.signs 8 0xb0a36394a094904364977194a9749374) = box27136_10_gram24_run0 :=
  box27136_10_gram24_run0_eq

private def box27136_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram24_run0 0 0 3 7 (140631616471862) false).map Grid.toRows)
private def box27136_10_gram24_left : Option (Grid 12) := box27136_10_gram24_leftRows.map Grid.ofRows
private theorem box27136_10_gram24_left_eq : splitChild? row27136Orientation.signs box27136_10_gram24_run0 0 0 3 7 (140631616471862) false = box27136_10_gram24_left := by decide +kernel

private def box27136_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram24_run0 0 0 3 7 (140631616471862) true).map Grid.toRows)
private def box27136_10_gram24_right : Option (Grid 12) := box27136_10_gram24_rightRows.map Grid.ofRows
private theorem box27136_10_gram24_right_eq : splitChild? row27136Orientation.signs box27136_10_gram24_run0 0 0 3 7 (140631616471862) true = box27136_10_gram24_right := by decide +kernel

private def box27136_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram24_left.bind (run row27136Orientation.signs 2 0x80438473))).map Grid.toRows)
private def box27136_10_gram25_run0 : Option (Grid 12) := box27136_10_gram25_run0Rows.map Grid.ofRows
private theorem box27136_10_gram25_run0_eq : (box27136_10_gram24_left.bind (run row27136Orientation.signs 2 0x80438473)) = box27136_10_gram25_run0 := by decide +kernel

private theorem box27136_10_gram25_run : box27136_10_gram24_left.bind (run row27136Orientation.signs 2 0x80438473) = box27136_10_gram25_run0 :=
  box27136_10_gram25_run0_eq

private def box27136_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram25_run0 0 0 4 7 (-68177853000670) false).map Grid.toRows)
private def box27136_10_gram25_left : Option (Grid 12) := box27136_10_gram25_leftRows.map Grid.ofRows
private theorem box27136_10_gram25_left_eq : splitChild? row27136Orientation.signs box27136_10_gram25_run0 0 0 4 7 (-68177853000670) false = box27136_10_gram25_left := by decide +kernel

private def box27136_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram25_run0 0 0 4 7 (-68177853000670) true).map Grid.toRows)
private def box27136_10_gram25_right : Option (Grid 12) := box27136_10_gram25_rightRows.map Grid.ofRows
private theorem box27136_10_gram25_right_eq : splitChild? row27136Orientation.signs box27136_10_gram25_run0 0 0 4 7 (-68177853000670) true = box27136_10_gram25_right := by decide +kernel

private def box27136_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram25_left.bind (run row27136Orientation.signs 15 0xa074a6b3a0416394a174b9a32180649771a4a1947194a974937482737043))).map Grid.toRows)
private def box27136_10_gram26_run0 : Option (Grid 12) := box27136_10_gram26_run0Rows.map Grid.ofRows
private theorem box27136_10_gram26_run0_eq : (box27136_10_gram25_left.bind (run row27136Orientation.signs 15 0xa074a6b3a0416394a174b9a32180649771a4a1947194a974937482737043)) = box27136_10_gram26_run0 := by decide +kernel

private theorem box27136_10_gram26_run : box27136_10_gram25_left.bind (run row27136Orientation.signs 15 0xa074a6b3a0416394a174b9a32180649771a4a1947194a974937482737043) = box27136_10_gram26_run0 :=
  box27136_10_gram26_run0_eq

private def box27136_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram26_run0 0 0 3 7 (129428272864710) false).map Grid.toRows)
private def box27136_10_gram26_left : Option (Grid 12) := box27136_10_gram26_leftRows.map Grid.ofRows
private theorem box27136_10_gram26_left_eq : splitChild? row27136Orientation.signs box27136_10_gram26_run0 0 0 3 7 (129428272864710) false = box27136_10_gram26_left := by decide +kernel

private def box27136_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram26_run0 0 0 3 7 (129428272864710) true).map Grid.toRows)
private def box27136_10_gram26_right : Option (Grid 12) := box27136_10_gram26_rightRows.map Grid.ofRows
private theorem box27136_10_gram26_right_eq : splitChild? row27136Orientation.signs box27136_10_gram26_run0 0 0 3 7 (129428272864710) true = box27136_10_gram26_right := by decide +kernel

private def box27136_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram26_left.bind (run row27136Orientation.signs 1 0xb783))).map Grid.toRows)
private def box27136_10_gram27_run0 : Option (Grid 12) := box27136_10_gram27_run0Rows.map Grid.ofRows
private theorem box27136_10_gram27_run0_eq : (box27136_10_gram26_left.bind (run row27136Orientation.signs 1 0xb783)) = box27136_10_gram27_run0 := by decide +kernel

private theorem box27136_10_gram27_run : box27136_10_gram26_left.bind (run row27136Orientation.signs 1 0xb783) = box27136_10_gram27_run0 :=
  box27136_10_gram27_run0_eq

private def box27136_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram27_run0 0 0 4 7 (-75473208690073) false).map Grid.toRows)
private def box27136_10_gram27_left : Option (Grid 12) := box27136_10_gram27_leftRows.map Grid.ofRows
private theorem box27136_10_gram27_left_eq : splitChild? row27136Orientation.signs box27136_10_gram27_run0 0 0 4 7 (-75473208690073) false = box27136_10_gram27_left := by decide +kernel

private def box27136_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram27_run0 0 0 4 7 (-75473208690073) true).map Grid.toRows)
private def box27136_10_gram27_right : Option (Grid 12) := box27136_10_gram27_rightRows.map Grid.ofRows
private theorem box27136_10_gram27_right_eq : splitChild? row27136Orientation.signs box27136_10_gram27_run0 0 0 4 7 (-75473208690073) true = box27136_10_gram27_right := by decide +kernel

private def box27136_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram27_left.bind (run row27136Orientation.signs 32 0xb1a5ba74b732b74032bab498b398b198b4a7ba97b2969271b9a02190b740b0a9b084a974a274a1749174a07497838143904380438491927142714231b4a021903270b49871a47194709493749174a07490748473b0737043))).map Grid.toRows)
private def box27136_10_gram28_run0 : Option (Grid 12) := box27136_10_gram28_run0Rows.map Grid.ofRows
private theorem box27136_10_gram28_run0_eq : (box27136_10_gram27_left.bind (run row27136Orientation.signs 32 0xb1a5ba74b732b74032bab498b398b198b4a7ba97b2969271b9a02190b740b0a9b084a974a274a1749174a07497838143904380438491927142714231b4a021903270b49871a47194709493749174a07490748473b0737043)) = box27136_10_gram28_run0 := by decide +kernel

private def box27136_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram28_run0.bind (run row27136Orientation.signs 12 0xb1a5ba74b732b74032bab498b398b198b4a7ba97b2969271))).map Grid.toRows)
private def box27136_10_gram28_run32 : Option (Grid 12) := box27136_10_gram28_run32Rows.map Grid.ofRows
private theorem box27136_10_gram28_run32_eq : (box27136_10_gram28_run0.bind (run row27136Orientation.signs 12 0xb1a5ba74b732b74032bab498b398b198b4a7ba97b2969271)) = box27136_10_gram28_run32 := by decide +kernel

private theorem box27136_10_gram28_run : box27136_10_gram27_left.bind (run row27136Orientation.signs 44 0xb1a5ba74b732b74032bab498b398b198b4a7ba97b2969271b9a02190b740b0a9b084a974a274a1749174a07497838143904380438491927142714231b4a021903270b49871a47194709493749174a07490748473b0737043) = box27136_10_gram28_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0xb1a5ba74b732b74032bab498b398b198b4a7ba97b2969271b9a02190b740b0a9b084a974a274a1749174a07497838143904380438491927142714231b4a021903270b49871a47194709493749174a07490748473b0737043 box27136_10_gram28_run0_eq (box27136_10_gram28_run32_eq)

def box27136_10_gram28 : Tree 12 := .close 44 0xb1a5ba74b732b74032bab498b398b198b4a7ba97b2969271b9a02190b740b0a9b084a974a274a1749174a07497838143904380438491927142714231b4a021903270b49871a47194709493749174a07490748473b0737043
private theorem box27136_10_gram28_checked : box27136_10_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram28_run (by decide +kernel)

private def box27136_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram27_right.bind (run row27136Orientation.signs 4 0x904371a49174a074))).map Grid.toRows)
private def box27136_10_gram29_run0 : Option (Grid 12) := box27136_10_gram29_run0Rows.map Grid.ofRows
private theorem box27136_10_gram29_run0_eq : (box27136_10_gram27_right.bind (run row27136Orientation.signs 4 0x904371a49174a074)) = box27136_10_gram29_run0 := by decide +kernel

private theorem box27136_10_gram29_run : box27136_10_gram27_right.bind (run row27136Orientation.signs 4 0x904371a49174a074) = box27136_10_gram29_run0 :=
  box27136_10_gram29_run0_eq

private def box27136_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram29_run0 0 0 3 7 (123826601061134) false).map Grid.toRows)
private def box27136_10_gram29_left : Option (Grid 12) := box27136_10_gram29_leftRows.map Grid.ofRows
private theorem box27136_10_gram29_left_eq : splitChild? row27136Orientation.signs box27136_10_gram29_run0 0 0 3 7 (123826601061134) false = box27136_10_gram29_left := by decide +kernel

private def box27136_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram29_run0 0 0 3 7 (123826601061134) true).map Grid.toRows)
private def box27136_10_gram29_right : Option (Grid 12) := box27136_10_gram29_rightRows.map Grid.ofRows
private theorem box27136_10_gram29_right_eq : splitChild? row27136Orientation.signs box27136_10_gram29_run0 0 0 3 7 (123826601061134) true = box27136_10_gram29_right := by decide +kernel

private def box27136_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram29_left.bind (run row27136Orientation.signs 17 0xb1a5ba74b781b7a0b4a0b0a9b498b19870a4a974a174a07484738173b07371437043))).map Grid.toRows)
private def box27136_10_gram30_run0 : Option (Grid 12) := box27136_10_gram30_run0Rows.map Grid.ofRows
private theorem box27136_10_gram30_run0_eq : (box27136_10_gram29_left.bind (run row27136Orientation.signs 17 0xb1a5ba74b781b7a0b4a0b0a9b498b19870a4a974a174a07484738173b07371437043)) = box27136_10_gram30_run0 := by decide +kernel

private theorem box27136_10_gram30_run : box27136_10_gram29_left.bind (run row27136Orientation.signs 17 0xb1a5ba74b781b7a0b4a0b0a9b498b19870a4a974a174a07484738173b07371437043) = box27136_10_gram30_run0 :=
  box27136_10_gram30_run0_eq

def box27136_10_gram30 : Tree 12 := .close 17 0xb1a5ba74b781b7a0b4a0b0a9b498b19870a4a974a174a07484738173b07371437043
private theorem box27136_10_gram30_checked : box27136_10_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram30_run (by decide +kernel)

private def box27136_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram29_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274a6b3a2b3769292714231219063a942a7a697b2969276a2b3b9a3769292712190b2969276a974b9a39783904376926072927121903270a9749374907497837043))).map Grid.toRows)
private def box27136_10_gram31_run0 : Option (Grid 12) := box27136_10_gram31_run0Rows.map Grid.ofRows
private theorem box27136_10_gram31_run0_eq : (box27136_10_gram29_right.bind (run row27136Orientation.signs 32 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274a6b3a2b3769292714231219063a942a7a697b2969276a2b3b9a3769292712190b2969276a974b9a39783904376926072927121903270a9749374907497837043)) = box27136_10_gram31_run0 := by decide +kernel

private def box27136_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram31_run0.bind (run row27136Orientation.signs 32 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274))).map Grid.toRows)
private def box27136_10_gram31_run32 : Option (Grid 12) := box27136_10_gram31_run32Rows.map Grid.ofRows
private theorem box27136_10_gram31_run32_eq : (box27136_10_gram31_run0.bind (run row27136Orientation.signs 32 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274)) = box27136_10_gram31_run32 := by decide +kernel

private def box27136_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram31_run32.bind (run row27136Orientation.signs 5 0x706276a960a9a697a074))).map Grid.toRows)
private def box27136_10_gram31_run64 : Option (Grid 12) := box27136_10_gram31_run64Rows.map Grid.ofRows
private theorem box27136_10_gram31_run64_eq : (box27136_10_gram31_run32.bind (run row27136Orientation.signs 5 0x706276a960a9a697a074)) = box27136_10_gram31_run64 := by decide +kernel

private theorem box27136_10_gram31_run : box27136_10_gram29_right.bind (run row27136Orientation.signs 69 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274a6b3a2b3769292714231219063a942a7a697b2969276a2b3b9a3769292712190b2969276a974b9a39783904376926072927121903270a9749374907497837043) = box27136_10_gram31_run64 :=
  run_from_eq row27136Orientation.signs 32 37 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274a6b3a2b3769292714231219063a942a7a697b2969276a2b3b9a3769292712190b2969276a974b9a39783904376926072927121903270a9749374907497837043 box27136_10_gram31_run0_eq (run_from_eq row27136Orientation.signs 32 5 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274 box27136_10_gram31_run32_eq (box27136_10_gram31_run64_eq))

def box27136_10_gram31 : Tree 12 := .close 69 0x706276a960a9a697a074a6b3906270627642423163a0219032ba76a964a963a960a992a742a7a6976497b2969276a274a6b3a2b37692423163a02190324092a742a7b29692766094a274a6b3a2b3769292714231219063a942a7a697b2969276a2b3b9a3769292712190b2969276a974b9a39783904376926072927121903270a9749374907497837043
private theorem box27136_10_gram31_checked : box27136_10_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram31_run (by decide +kernel)

def box27136_10_gram29 : Tree 12 := .split 4 0x904371a49174a074 3 7 (123826601061134) box27136_10_gram30 box27136_10_gram31
private theorem box27136_10_gram29_checked : box27136_10_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram29_run box27136_10_gram29_left_eq box27136_10_gram29_right_eq box27136_10_gram30_checked box27136_10_gram31_checked

def box27136_10_gram27 : Tree 12 := .split 1 0xb783 4 7 (-75473208690073) box27136_10_gram28 box27136_10_gram29
private theorem box27136_10_gram27_checked : box27136_10_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram27_run box27136_10_gram27_left_eq box27136_10_gram27_right_eq box27136_10_gram28_checked box27136_10_gram29_checked

private def box27136_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram26_right.bind (run row27136Orientation.signs 32 0x42ba42a7a297429792a6b296a29697819271b4a0a6902190b498a697a2979276a974a6b39783b0738143769260728491978192818271219063a99374917490748473817371437043))).map Grid.toRows)
private def box27136_10_gram32_run0 : Option (Grid 12) := box27136_10_gram32_run0Rows.map Grid.ofRows
private theorem box27136_10_gram32_run0_eq : (box27136_10_gram26_right.bind (run row27136Orientation.signs 32 0x42ba42a7a297429792a6b296a29697819271b4a0a6902190b498a697a2979276a974a6b39783b0738143769260728491978192818271219063a99374917490748473817371437043)) = box27136_10_gram32_run0 := by decide +kernel

private def box27136_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram32_run0.bind (run row27136Orientation.signs 4 0x42ba42a7a2974297))).map Grid.toRows)
private def box27136_10_gram32_run32 : Option (Grid 12) := box27136_10_gram32_run32Rows.map Grid.ofRows
private theorem box27136_10_gram32_run32_eq : (box27136_10_gram32_run0.bind (run row27136Orientation.signs 4 0x42ba42a7a2974297)) = box27136_10_gram32_run32 := by decide +kernel

private theorem box27136_10_gram32_run : box27136_10_gram26_right.bind (run row27136Orientation.signs 36 0x42ba42a7a297429792a6b296a29697819271b4a0a6902190b498a697a2979276a974a6b39783b0738143769260728491978192818271219063a99374917490748473817371437043) = box27136_10_gram32_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0x42ba42a7a297429792a6b296a29697819271b4a0a6902190b498a697a2979276a974a6b39783b0738143769260728491978192818271219063a99374917490748473817371437043 box27136_10_gram32_run0_eq (box27136_10_gram32_run32_eq)

def box27136_10_gram32 : Tree 12 := .close 36 0x42ba42a7a297429792a6b296a29697819271b4a0a6902190b498a697a2979276a974a6b39783b0738143769260728491978192818271219063a99374917490748473817371437043
private theorem box27136_10_gram32_checked : box27136_10_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram32_run (by decide +kernel)

def box27136_10_gram26 : Tree 12 := .split 15 0xa074a6b3a0416394a174b9a32180649771a4a1947194a974937482737043 3 7 (129428272864710) box27136_10_gram27 box27136_10_gram32
private theorem box27136_10_gram26_checked : box27136_10_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram26_run box27136_10_gram26_left_eq box27136_10_gram26_right_eq box27136_10_gram27_checked box27136_10_gram32_checked

private def box27136_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram25_right.bind (run row27136Orientation.signs 4 0xb9a371a4a194a974))).map Grid.toRows)
private def box27136_10_gram33_run0 : Option (Grid 12) := box27136_10_gram33_run0Rows.map Grid.ofRows
private theorem box27136_10_gram33_run0_eq : (box27136_10_gram25_right.bind (run row27136Orientation.signs 4 0xb9a371a4a194a974)) = box27136_10_gram33_run0 := by decide +kernel

private theorem box27136_10_gram33_run : box27136_10_gram25_right.bind (run row27136Orientation.signs 4 0xb9a371a4a194a974) = box27136_10_gram33_run0 :=
  box27136_10_gram33_run0_eq

private def box27136_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram33_run0 0 0 3 7 (129428272864710) false).map Grid.toRows)
private def box27136_10_gram33_left : Option (Grid 12) := box27136_10_gram33_leftRows.map Grid.ofRows
private theorem box27136_10_gram33_left_eq : splitChild? row27136Orientation.signs box27136_10_gram33_run0 0 0 3 7 (129428272864710) false = box27136_10_gram33_left := by decide +kernel

private def box27136_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram33_run0 0 0 3 7 (129428272864710) true).map Grid.toRows)
private def box27136_10_gram33_right : Option (Grid 12) := box27136_10_gram33_rightRows.map Grid.ofRows
private theorem box27136_10_gram33_right_eq : splitChild? row27136Orientation.signs box27136_10_gram33_run0 0 0 3 7 (129428272864710) true = box27136_10_gram33_right := by decide +kernel

private def box27136_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram33_left.bind (run row27136Orientation.signs 1 0x8273))).map Grid.toRows)
private def box27136_10_gram34_run0 : Option (Grid 12) := box27136_10_gram34_run0Rows.map Grid.ofRows
private theorem box27136_10_gram34_run0_eq : (box27136_10_gram33_left.bind (run row27136Orientation.signs 1 0x8273)) = box27136_10_gram34_run0 := by decide +kernel

private theorem box27136_10_gram34_run : box27136_10_gram33_left.bind (run row27136Orientation.signs 1 0x8273) = box27136_10_gram34_run0 :=
  box27136_10_gram34_run0_eq

private def box27136_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram34_run0 0 0 4 7 (-60882497311267) false).map Grid.toRows)
private def box27136_10_gram34_left : Option (Grid 12) := box27136_10_gram34_leftRows.map Grid.ofRows
private theorem box27136_10_gram34_left_eq : splitChild? row27136Orientation.signs box27136_10_gram34_run0 0 0 4 7 (-60882497311267) false = box27136_10_gram34_left := by decide +kernel

private def box27136_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram34_run0 0 0 4 7 (-60882497311267) true).map Grid.toRows)
private def box27136_10_gram34_right : Option (Grid 12) := box27136_10_gram34_rightRows.map Grid.ofRows
private theorem box27136_10_gram34_right_eq : splitChild? row27136Orientation.signs box27136_10_gram34_run0 0 0 4 7 (-60882497311267) true = box27136_10_gram34_right := by decide +kernel

private def box27136_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram34_left.bind (run row27136Orientation.signs 32 0x742042bab2a9b49842a7a2974297b2969276a974a2b3b9a3847376929781928184718271ba51b4a021803270a340b0a9b498b198b296b1a570a4a1749174a0748173b073714392718271218071a47194a094a97480737043))).map Grid.toRows)
private def box27136_10_gram35_run0 : Option (Grid 12) := box27136_10_gram35_run0Rows.map Grid.ofRows
private theorem box27136_10_gram35_run0_eq : (box27136_10_gram34_left.bind (run row27136Orientation.signs 32 0x742042bab2a9b49842a7a2974297b2969276a974a2b3b9a3847376929781928184718271ba51b4a021803270a340b0a9b498b198b296b1a570a4a1749174a0748173b073714392718271218071a47194a094a97480737043)) = box27136_10_gram35_run0 := by decide +kernel

private def box27136_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram35_run0.bind (run row27136Orientation.signs 12 0x742042bab2a9b49842a7a2974297b2969276a974a2b3b9a3))).map Grid.toRows)
private def box27136_10_gram35_run32 : Option (Grid 12) := box27136_10_gram35_run32Rows.map Grid.ofRows
private theorem box27136_10_gram35_run32_eq : (box27136_10_gram35_run0.bind (run row27136Orientation.signs 12 0x742042bab2a9b49842a7a2974297b2969276a974a2b3b9a3)) = box27136_10_gram35_run32 := by decide +kernel

private theorem box27136_10_gram35_run : box27136_10_gram34_left.bind (run row27136Orientation.signs 44 0x742042bab2a9b49842a7a2974297b2969276a974a2b3b9a3847376929781928184718271ba51b4a021803270a340b0a9b498b198b296b1a570a4a1749174a0748173b073714392718271218071a47194a094a97480737043) = box27136_10_gram35_run32 :=
  run_from_eq row27136Orientation.signs 32 12 0x742042bab2a9b49842a7a2974297b2969276a974a2b3b9a3847376929781928184718271ba51b4a021803270a340b0a9b498b198b296b1a570a4a1749174a0748173b073714392718271218071a47194a094a97480737043 box27136_10_gram35_run0_eq (box27136_10_gram35_run32_eq)

def box27136_10_gram35 : Tree 12 := .close 44 0x742042bab2a9b49842a7a2974297b2969276a974a2b3b9a3847376929781928184718271ba51b4a021803270a340b0a9b498b198b296b1a570a4a1749174a0748173b073714392718271218071a47194a094a97480737043
private theorem box27136_10_gram35_checked : box27136_10_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram35_run (by decide +kernel)

private def box27136_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram34_right.bind (run row27136Orientation.signs 14 0xa3b9b3a9a974a37493749781ba51a341b198b1a571a4a17481737143))).map Grid.toRows)
private def box27136_10_gram36_run0 : Option (Grid 12) := box27136_10_gram36_run0Rows.map Grid.ofRows
private theorem box27136_10_gram36_run0_eq : (box27136_10_gram34_right.bind (run row27136Orientation.signs 14 0xa3b9b3a9a974a37493749781ba51a341b198b1a571a4a17481737143)) = box27136_10_gram36_run0 := by decide +kernel

private theorem box27136_10_gram36_run : box27136_10_gram34_right.bind (run row27136Orientation.signs 14 0xa3b9b3a9a974a37493749781ba51a341b198b1a571a4a17481737143) = box27136_10_gram36_run0 :=
  box27136_10_gram36_run0_eq

def box27136_10_gram36 : Tree 12 := .close 14 0xa3b9b3a9a974a37493749781ba51a341b198b1a571a4a17481737143
private theorem box27136_10_gram36_checked : box27136_10_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram36_run (by decide +kernel)

def box27136_10_gram34 : Tree 12 := .split 1 0x8273 4 7 (-60882497311267) box27136_10_gram35 box27136_10_gram36
private theorem box27136_10_gram34_checked : box27136_10_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram34_run box27136_10_gram34_left_eq box27136_10_gram34_right_eq box27136_10_gram35_checked box27136_10_gram36_checked

private def box27136_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram33_right.bind (run row27136Orientation.signs 2 0x8273a041))).map Grid.toRows)
private def box27136_10_gram37_run0 : Option (Grid 12) := box27136_10_gram37_run0Rows.map Grid.ofRows
private theorem box27136_10_gram37_run0_eq : (box27136_10_gram33_right.bind (run row27136Orientation.signs 2 0x8273a041)) = box27136_10_gram37_run0 := by decide +kernel

private theorem box27136_10_gram37_run : box27136_10_gram33_right.bind (run row27136Orientation.signs 2 0x8273a041) = box27136_10_gram37_run0 :=
  box27136_10_gram37_run0_eq

private def box27136_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram37_run0 0 0 4 7 (-60882497311267) false).map Grid.toRows)
private def box27136_10_gram37_left : Option (Grid 12) := box27136_10_gram37_leftRows.map Grid.ofRows
private theorem box27136_10_gram37_left_eq : splitChild? row27136Orientation.signs box27136_10_gram37_run0 0 0 4 7 (-60882497311267) false = box27136_10_gram37_left := by decide +kernel

private def box27136_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram37_run0 0 0 4 7 (-60882497311267) true).map Grid.toRows)
private def box27136_10_gram37_right : Option (Grid 12) := box27136_10_gram37_rightRows.map Grid.ofRows
private theorem box27136_10_gram37_right_eq : splitChild? row27136Orientation.signs box27136_10_gram37_run0 0 0 4 7 (-60882497311267) true = box27136_10_gram37_right := by decide +kernel

private def box27136_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram37_left.bind (run row27136Orientation.signs 12 0xb29663947692927121902180649771949374907471437043))).map Grid.toRows)
private def box27136_10_gram38_run0 : Option (Grid 12) := box27136_10_gram38_run0Rows.map Grid.ofRows
private theorem box27136_10_gram38_run0_eq : (box27136_10_gram37_left.bind (run row27136Orientation.signs 12 0xb29663947692927121902180649771949374907471437043)) = box27136_10_gram38_run0 := by decide +kernel

private theorem box27136_10_gram38_run : box27136_10_gram37_left.bind (run row27136Orientation.signs 12 0xb29663947692927121902180649771949374907471437043) = box27136_10_gram38_run0 :=
  box27136_10_gram38_run0_eq

private def box27136_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram38_run0 0 0 3 7 (135029944668286) false).map Grid.toRows)
private def box27136_10_gram38_left : Option (Grid 12) := box27136_10_gram38_leftRows.map Grid.ofRows
private theorem box27136_10_gram38_left_eq : splitChild? row27136Orientation.signs box27136_10_gram38_run0 0 0 3 7 (135029944668286) false = box27136_10_gram38_left := by decide +kernel

private def box27136_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram38_run0 0 0 3 7 (135029944668286) true).map Grid.toRows)
private def box27136_10_gram38_right : Option (Grid 12) := box27136_10_gram38_rightRows.map Grid.ofRows
private theorem box27136_10_gram38_right_eq : splitChild? row27136Orientation.signs box27136_10_gram38_run0 0 0 3 7 (135029944668286) true = box27136_10_gram38_right := by decide +kernel

private def box27136_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram38_left.bind (run row27136Orientation.signs 5 0xb498a6b384738273b073))).map Grid.toRows)
private def box27136_10_gram39_run0 : Option (Grid 12) := box27136_10_gram39_run0Rows.map Grid.ofRows
private theorem box27136_10_gram39_run0_eq : (box27136_10_gram38_left.bind (run row27136Orientation.signs 5 0xb498a6b384738273b073)) = box27136_10_gram39_run0 := by decide +kernel

private theorem box27136_10_gram39_run : box27136_10_gram38_left.bind (run row27136Orientation.signs 5 0xb498a6b384738273b073) = box27136_10_gram39_run0 :=
  box27136_10_gram39_run0_eq

private def box27136_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram39_run0 0 0 4 7 (-64530175155969) false).map Grid.toRows)
private def box27136_10_gram39_left : Option (Grid 12) := box27136_10_gram39_leftRows.map Grid.ofRows
private theorem box27136_10_gram39_left_eq : splitChild? row27136Orientation.signs box27136_10_gram39_run0 0 0 4 7 (-64530175155969) false = box27136_10_gram39_left := by decide +kernel

private def box27136_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram39_run0 0 0 4 7 (-64530175155969) true).map Grid.toRows)
private def box27136_10_gram39_right : Option (Grid 12) := box27136_10_gram39_rightRows.map Grid.ofRows
private theorem box27136_10_gram39_right_eq : splitChild? row27136Orientation.signs box27136_10_gram39_run0 0 0 4 7 (-64530175155969) true = box27136_10_gram39_right := by decide +kernel

private def box27136_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram39_left.bind (run row27136Orientation.signs 24 0x706276a9a697a690762060a9a697a974a6b39783769260729271219063a9a974a37493749174a0749074714370437140))).map Grid.toRows)
private def box27136_10_gram40_run0 : Option (Grid 12) := box27136_10_gram40_run0Rows.map Grid.ofRows
private theorem box27136_10_gram40_run0_eq : (box27136_10_gram39_left.bind (run row27136Orientation.signs 24 0x706276a9a697a690762060a9a697a974a6b39783769260729271219063a9a974a37493749174a0749074714370437140)) = box27136_10_gram40_run0 := by decide +kernel

private theorem box27136_10_gram40_run : box27136_10_gram39_left.bind (run row27136Orientation.signs 24 0x706276a9a697a690762060a9a697a974a6b39783769260729271219063a9a974a37493749174a0749074714370437140) = box27136_10_gram40_run0 :=
  box27136_10_gram40_run0_eq

def box27136_10_gram40 : Tree 12 := .close 24 0x706276a9a697a690762060a9a697a974a6b39783769260729271219063a9a974a37493749174a0749074714370437140
private theorem box27136_10_gram40_checked : box27136_10_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram40_run (by decide +kernel)

private def box27136_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram39_right.bind (run row27136Orientation.signs 32 0xb2a9a9b8a2b8b9a8ba97a297b2969276b784a974a874b9a38473ba537692b7819781928184718271b7a0b4a02180a840a340b0a9b198a9749174a0748173807371437043))).map Grid.toRows)
private def box27136_10_gram41_run0 : Option (Grid 12) := box27136_10_gram41_run0Rows.map Grid.ofRows
private theorem box27136_10_gram41_run0_eq : (box27136_10_gram39_right.bind (run row27136Orientation.signs 32 0xb2a9a9b8a2b8b9a8ba97a297b2969276b784a974a874b9a38473ba537692b7819781928184718271b7a0b4a02180a840a340b0a9b198a9749174a0748173807371437043)) = box27136_10_gram41_run0 := by decide +kernel

private def box27136_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram41_run0.bind (run row27136Orientation.signs 2 0xb2a9a9b8))).map Grid.toRows)
private def box27136_10_gram41_run32 : Option (Grid 12) := box27136_10_gram41_run32Rows.map Grid.ofRows
private theorem box27136_10_gram41_run32_eq : (box27136_10_gram41_run0.bind (run row27136Orientation.signs 2 0xb2a9a9b8)) = box27136_10_gram41_run32 := by decide +kernel

private theorem box27136_10_gram41_run : box27136_10_gram39_right.bind (run row27136Orientation.signs 34 0xb2a9a9b8a2b8b9a8ba97a297b2969276b784a974a874b9a38473ba537692b7819781928184718271b7a0b4a02180a840a340b0a9b198a9749174a0748173807371437043) = box27136_10_gram41_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0xb2a9a9b8a2b8b9a8ba97a297b2969276b784a974a874b9a38473ba537692b7819781928184718271b7a0b4a02180a840a340b0a9b198a9749174a0748173807371437043 box27136_10_gram41_run0_eq (box27136_10_gram41_run32_eq)

def box27136_10_gram41 : Tree 12 := .close 34 0xb2a9a9b8a2b8b9a8ba97a297b2969276b784a974a874b9a38473ba537692b7819781928184718271b7a0b4a02180a840a340b0a9b198a9749174a0748173807371437043
private theorem box27136_10_gram41_checked : box27136_10_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram41_run (by decide +kernel)

def box27136_10_gram39 : Tree 12 := .split 5 0xb498a6b384738273b073 4 7 (-64530175155969) box27136_10_gram40 box27136_10_gram41
private theorem box27136_10_gram39_checked : box27136_10_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram39_run box27136_10_gram39_left_eq box27136_10_gram39_right_eq box27136_10_gram40_checked box27136_10_gram41_checked

private def box27136_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram38_right.bind (run row27136Orientation.signs 32 0xa96292818271a6908130213032baa697a297b2969276a974a6b3a2b3b9a3ba53904380437692607297819281827121803270714063a9a974a37493749174a074978384738173807371437043))).map Grid.toRows)
private def box27136_10_gram42_run0 : Option (Grid 12) := box27136_10_gram42_run0Rows.map Grid.ofRows
private theorem box27136_10_gram42_run0_eq : (box27136_10_gram38_right.bind (run row27136Orientation.signs 32 0xa96292818271a6908130213032baa697a297b2969276a974a6b3a2b3b9a3ba53904380437692607297819281827121803270714063a9a974a37493749174a074978384738173807371437043)) = box27136_10_gram42_run0 := by decide +kernel

private def box27136_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram42_run0.bind (run row27136Orientation.signs 6 0xa96292818271a69081302130))).map Grid.toRows)
private def box27136_10_gram42_run32 : Option (Grid 12) := box27136_10_gram42_run32Rows.map Grid.ofRows
private theorem box27136_10_gram42_run32_eq : (box27136_10_gram42_run0.bind (run row27136Orientation.signs 6 0xa96292818271a69081302130)) = box27136_10_gram42_run32 := by decide +kernel

private theorem box27136_10_gram42_run : box27136_10_gram38_right.bind (run row27136Orientation.signs 38 0xa96292818271a6908130213032baa697a297b2969276a974a6b3a2b3b9a3ba53904380437692607297819281827121803270714063a9a974a37493749174a074978384738173807371437043) = box27136_10_gram42_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0xa96292818271a6908130213032baa697a297b2969276a974a6b3a2b3b9a3ba53904380437692607297819281827121803270714063a9a974a37493749174a074978384738173807371437043 box27136_10_gram42_run0_eq (box27136_10_gram42_run32_eq)

def box27136_10_gram42 : Tree 12 := .close 38 0xa96292818271a6908130213032baa697a297b2969276a974a6b3a2b3b9a3ba53904380437692607297819281827121803270714063a9a974a37493749174a074978384738173807371437043
private theorem box27136_10_gram42_checked : box27136_10_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram42_run (by decide +kernel)

def box27136_10_gram38 : Tree 12 := .split 12 0xb29663947692927121902180649771949374907471437043 3 7 (135029944668286) box27136_10_gram39 box27136_10_gram42
private theorem box27136_10_gram38_checked : box27136_10_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram38_run box27136_10_gram38_left_eq box27136_10_gram38_right_eq box27136_10_gram39_checked box27136_10_gram42_checked

private def box27136_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram37_right.bind (run row27136Orientation.signs 2 0xa041a174))).map Grid.toRows)
private def box27136_10_gram43_run0 : Option (Grid 12) := box27136_10_gram43_run0Rows.map Grid.ofRows
private theorem box27136_10_gram43_run0_eq : (box27136_10_gram37_right.bind (run row27136Orientation.signs 2 0xa041a174)) = box27136_10_gram43_run0 := by decide +kernel

private theorem box27136_10_gram43_run : box27136_10_gram37_right.bind (run row27136Orientation.signs 2 0xa041a174) = box27136_10_gram43_run0 :=
  box27136_10_gram43_run0_eq

private def box27136_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram43_run0 0 0 3 7 (135029944668286) false).map Grid.toRows)
private def box27136_10_gram43_left : Option (Grid 12) := box27136_10_gram43_leftRows.map Grid.ofRows
private theorem box27136_10_gram43_left_eq : splitChild? row27136Orientation.signs box27136_10_gram43_run0 0 0 3 7 (135029944668286) false = box27136_10_gram43_left := by decide +kernel

private def box27136_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram43_run0 0 0 3 7 (135029944668286) true).map Grid.toRows)
private def box27136_10_gram43_right : Option (Grid 12) := box27136_10_gram43_rightRows.map Grid.ofRows
private theorem box27136_10_gram43_right_eq : splitChild? row27136Orientation.signs box27136_10_gram43_run0 0 0 3 7 (135029944668286) true = box27136_10_gram43_right := by decide +kernel

private def box27136_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram43_left.bind (run row27136Orientation.signs 32 0xba74b4a3ba53b7212180ba40b740b3a9b0a9b498b198b296b1a593849084a974a3749074b9a38473978192818271b4a02180a3408430b498a174a07482738173b073807371437043))).map Grid.toRows)
private def box27136_10_gram44_run0 : Option (Grid 12) := box27136_10_gram44_run0Rows.map Grid.ofRows
private theorem box27136_10_gram44_run0_eq : (box27136_10_gram43_left.bind (run row27136Orientation.signs 32 0xba74b4a3ba53b7212180ba40b740b3a9b0a9b498b198b296b1a593849084a974a3749074b9a38473978192818271b4a02180a3408430b498a174a07482738173b073807371437043)) = box27136_10_gram44_run0 := by decide +kernel

private def box27136_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram44_run0.bind (run row27136Orientation.signs 4 0xba74b4a3ba53b721))).map Grid.toRows)
private def box27136_10_gram44_run32 : Option (Grid 12) := box27136_10_gram44_run32Rows.map Grid.ofRows
private theorem box27136_10_gram44_run32_eq : (box27136_10_gram44_run0.bind (run row27136Orientation.signs 4 0xba74b4a3ba53b721)) = box27136_10_gram44_run32 := by decide +kernel

private theorem box27136_10_gram44_run : box27136_10_gram43_left.bind (run row27136Orientation.signs 36 0xba74b4a3ba53b7212180ba40b740b3a9b0a9b498b198b296b1a593849084a974a3749074b9a38473978192818271b4a02180a3408430b498a174a07482738173b073807371437043) = box27136_10_gram44_run32 :=
  run_from_eq row27136Orientation.signs 32 4 0xba74b4a3ba53b7212180ba40b740b3a9b0a9b498b198b296b1a593849084a974a3749074b9a38473978192818271b4a02180a3408430b498a174a07482738173b073807371437043 box27136_10_gram44_run0_eq (box27136_10_gram44_run32_eq)

def box27136_10_gram44 : Tree 12 := .close 36 0xba74b4a3ba53b7212180ba40b740b3a9b0a9b498b198b296b1a593849084a974a3749074b9a38473978192818271b4a02180a3408430b498a174a07482738173b073807371437043
private theorem box27136_10_gram44_checked : box27136_10_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram44_run (by decide +kernel)

private def box27136_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram43_right.bind (run row27136Orientation.signs 6 0x218084738273807371437043))).map Grid.toRows)
private def box27136_10_gram45_run0 : Option (Grid 12) := box27136_10_gram45_run0Rows.map Grid.ofRows
private theorem box27136_10_gram45_run0_eq : (box27136_10_gram43_right.bind (run row27136Orientation.signs 6 0x218084738273807371437043)) = box27136_10_gram45_run0 := by decide +kernel

private theorem box27136_10_gram45_run : box27136_10_gram43_right.bind (run row27136Orientation.signs 6 0x218084738273807371437043) = box27136_10_gram45_run0 :=
  box27136_10_gram45_run0_eq

private def box27136_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram45_run0 0 0 4 7 (-57234819466565) false).map Grid.toRows)
private def box27136_10_gram45_left : Option (Grid 12) := box27136_10_gram45_leftRows.map Grid.ofRows
private theorem box27136_10_gram45_left_eq : splitChild? row27136Orientation.signs box27136_10_gram45_run0 0 0 4 7 (-57234819466565) false = box27136_10_gram45_left := by decide +kernel

private def box27136_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram45_run0 0 0 4 7 (-57234819466565) true).map Grid.toRows)
private def box27136_10_gram45_right : Option (Grid 12) := box27136_10_gram45_rightRows.map Grid.ofRows
private theorem box27136_10_gram45_right_eq : splitChild? row27136Orientation.signs box27136_10_gram45_run0 0 0 4 7 (-57234819466565) true = box27136_10_gram45_right := by decide +kernel

private def box27136_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram45_left.bind (run row27136Orientation.signs 32 0x409690767694609464726072906270627642423176a964a960a942a7a6976497a974a6b3a2b376929781927163a0218063a960a9a697b2969276a974a6b3b9a38173ba5380437692607297819281827121803270714063a99276a974a37493749174a074907484738173807371437043769292717140))).map Grid.toRows)
private def box27136_10_gram46_run0 : Option (Grid 12) := box27136_10_gram46_run0Rows.map Grid.ofRows
private theorem box27136_10_gram46_run0_eq : (box27136_10_gram45_left.bind (run row27136Orientation.signs 32 0x409690767694609464726072906270627642423176a964a960a942a7a6976497a974a6b3a2b376929781927163a0218063a960a9a697b2969276a974a6b3b9a38173ba5380437692607297819281827121803270714063a99276a974a37493749174a074907484738173807371437043769292717140)) = box27136_10_gram46_run0 := by decide +kernel

private def box27136_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram46_run0.bind (run row27136Orientation.signs 27 0x409690767694609464726072906270627642423176a964a960a942a7a6976497a974a6b3a2b376929781927163a0218063a960a9a697))).map Grid.toRows)
private def box27136_10_gram46_run32 : Option (Grid 12) := box27136_10_gram46_run32Rows.map Grid.ofRows
private theorem box27136_10_gram46_run32_eq : (box27136_10_gram46_run0.bind (run row27136Orientation.signs 27 0x409690767694609464726072906270627642423176a964a960a942a7a6976497a974a6b3a2b376929781927163a0218063a960a9a697)) = box27136_10_gram46_run32 := by decide +kernel

private theorem box27136_10_gram46_run : box27136_10_gram45_left.bind (run row27136Orientation.signs 59 0x409690767694609464726072906270627642423176a964a960a942a7a6976497a974a6b3a2b376929781927163a0218063a960a9a697b2969276a974a6b3b9a38173ba5380437692607297819281827121803270714063a99276a974a37493749174a074907484738173807371437043769292717140) = box27136_10_gram46_run32 :=
  run_from_eq row27136Orientation.signs 32 27 0x409690767694609464726072906270627642423176a964a960a942a7a6976497a974a6b3a2b376929781927163a0218063a960a9a697b2969276a974a6b3b9a38173ba5380437692607297819281827121803270714063a99276a974a37493749174a074907484738173807371437043769292717140 box27136_10_gram46_run0_eq (box27136_10_gram46_run32_eq)

def box27136_10_gram46 : Tree 12 := .close 59 0x409690767694609464726072906270627642423176a964a960a942a7a6976497a974a6b3a2b376929781927163a0218063a960a9a697b2969276a974a6b3b9a38173ba5380437692607297819281827121803270714063a99276a974a37493749174a074907484738173807371437043769292717140
private theorem box27136_10_gram46_checked : box27136_10_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram46_run (by decide +kernel)

private def box27136_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram45_right.bind (run row27136Orientation.signs 28 0xb2a9a2b8a297b2969276a974a874b9a38473ba537692978192818471827121808270a840a340a974a37493749174a0748173807371437043))).map Grid.toRows)
private def box27136_10_gram47_run0 : Option (Grid 12) := box27136_10_gram47_run0Rows.map Grid.ofRows
private theorem box27136_10_gram47_run0_eq : (box27136_10_gram45_right.bind (run row27136Orientation.signs 28 0xb2a9a2b8a297b2969276a974a874b9a38473ba537692978192818471827121808270a840a340a974a37493749174a0748173807371437043)) = box27136_10_gram47_run0 := by decide +kernel

private theorem box27136_10_gram47_run : box27136_10_gram45_right.bind (run row27136Orientation.signs 28 0xb2a9a2b8a297b2969276a974a874b9a38473ba537692978192818471827121808270a840a340a974a37493749174a0748173807371437043) = box27136_10_gram47_run0 :=
  box27136_10_gram47_run0_eq

def box27136_10_gram47 : Tree 12 := .close 28 0xb2a9a2b8a297b2969276a974a874b9a38473ba537692978192818471827121808270a840a340a974a37493749174a0748173807371437043
private theorem box27136_10_gram47_checked : box27136_10_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram47_run (by decide +kernel)

def box27136_10_gram45 : Tree 12 := .split 6 0x218084738273807371437043 4 7 (-57234819466565) box27136_10_gram46 box27136_10_gram47
private theorem box27136_10_gram45_checked : box27136_10_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram45_run box27136_10_gram45_left_eq box27136_10_gram45_right_eq box27136_10_gram46_checked box27136_10_gram47_checked

def box27136_10_gram43 : Tree 12 := .split 2 0xa041a174 3 7 (135029944668286) box27136_10_gram44 box27136_10_gram45
private theorem box27136_10_gram43_checked : box27136_10_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram43_run box27136_10_gram43_left_eq box27136_10_gram43_right_eq box27136_10_gram44_checked box27136_10_gram45_checked

def box27136_10_gram37 : Tree 12 := .split 2 0x8273a041 4 7 (-60882497311267) box27136_10_gram38 box27136_10_gram43
private theorem box27136_10_gram37_checked : box27136_10_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram37_run box27136_10_gram37_left_eq box27136_10_gram37_right_eq box27136_10_gram38_checked box27136_10_gram43_checked

def box27136_10_gram33 : Tree 12 := .split 4 0xb9a371a4a194a974 3 7 (129428272864710) box27136_10_gram34 box27136_10_gram37
private theorem box27136_10_gram33_checked : box27136_10_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram33_run box27136_10_gram33_left_eq box27136_10_gram33_right_eq box27136_10_gram34_checked box27136_10_gram37_checked

def box27136_10_gram25 : Tree 12 := .split 2 0x80438473 4 7 (-68177853000670) box27136_10_gram26 box27136_10_gram33
private theorem box27136_10_gram25_checked : box27136_10_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram25_run box27136_10_gram25_left_eq box27136_10_gram25_right_eq box27136_10_gram26_checked box27136_10_gram33_checked

private def box27136_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram24_right.bind (run row27136Orientation.signs 8 0x90436372218032709374827380737043))).map Grid.toRows)
private def box27136_10_gram48_run0 : Option (Grid 12) := box27136_10_gram48_run0Rows.map Grid.ofRows
private theorem box27136_10_gram48_run0_eq : (box27136_10_gram24_right.bind (run row27136Orientation.signs 8 0x90436372218032709374827380737043)) = box27136_10_gram48_run0 := by decide +kernel

private theorem box27136_10_gram48_run : box27136_10_gram24_right.bind (run row27136Orientation.signs 8 0x90436372218032709374827380737043) = box27136_10_gram48_run0 :=
  box27136_10_gram48_run0_eq

private def box27136_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram48_run0 0 0 4 7 (-68177853000670) false).map Grid.toRows)
private def box27136_10_gram48_left : Option (Grid 12) := box27136_10_gram48_leftRows.map Grid.ofRows
private theorem box27136_10_gram48_left_eq : splitChild? row27136Orientation.signs box27136_10_gram48_run0 0 0 4 7 (-68177853000670) false = box27136_10_gram48_left := by decide +kernel

private def box27136_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram48_run0 0 0 4 7 (-68177853000670) true).map Grid.toRows)
private def box27136_10_gram48_right : Option (Grid 12) := box27136_10_gram48_rightRows.map Grid.ofRows
private theorem box27136_10_gram48_right_eq : splitChild? row27136Orientation.signs box27136_10_gram48_run0 0 0 4 7 (-68177853000670) true = box27136_10_gram48_right := by decide +kernel

private def box27136_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram48_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_10_gram49_run0 : Option (Grid 12) := box27136_10_gram49_run0Rows.map Grid.ofRows
private theorem box27136_10_gram49_run0_eq : (box27136_10_gram48_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_10_gram49_run0 := by decide +kernel

private theorem box27136_10_gram49_run : box27136_10_gram48_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_10_gram49_run0 :=
  box27136_10_gram49_run0_eq

def box27136_10_gram49 : Tree 12 := .close 1 0x7043
private theorem box27136_10_gram49_checked : box27136_10_gram49.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram49_run (by decide +kernel)

private def box27136_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram48_right.bind (run row27136Orientation.signs 32 0x706276a9a69760949062927164a0a69021907620a697649792766094607290627620609464a96497a690a6b3637063a9a6976394a6b360b27692607292712190b0a96497b2969276a974a074b9a37692978192712190a094a974a37491747143978192717140))).map Grid.toRows)
private def box27136_10_gram50_run0 : Option (Grid 12) := box27136_10_gram50_run0Rows.map Grid.ofRows
private theorem box27136_10_gram50_run0_eq : (box27136_10_gram48_right.bind (run row27136Orientation.signs 32 0x706276a9a69760949062927164a0a69021907620a697649792766094607290627620609464a96497a690a6b3637063a9a6976394a6b360b27692607292712190b0a96497b2969276a974a074b9a37692978192712190a094a974a37491747143978192717140)) = box27136_10_gram50_run0 := by decide +kernel

private def box27136_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram50_run0.bind (run row27136Orientation.signs 19 0x706276a9a69760949062927164a0a69021907620a697649792766094607290627620609464a9))).map Grid.toRows)
private def box27136_10_gram50_run32 : Option (Grid 12) := box27136_10_gram50_run32Rows.map Grid.ofRows
private theorem box27136_10_gram50_run32_eq : (box27136_10_gram50_run0.bind (run row27136Orientation.signs 19 0x706276a9a69760949062927164a0a69021907620a697649792766094607290627620609464a9)) = box27136_10_gram50_run32 := by decide +kernel

private theorem box27136_10_gram50_run : box27136_10_gram48_right.bind (run row27136Orientation.signs 51 0x706276a9a69760949062927164a0a69021907620a697649792766094607290627620609464a96497a690a6b3637063a9a6976394a6b360b27692607292712190b0a96497b2969276a974a074b9a37692978192712190a094a974a37491747143978192717140) = box27136_10_gram50_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0x706276a9a69760949062927164a0a69021907620a697649792766094607290627620609464a96497a690a6b3637063a9a6976394a6b360b27692607292712190b0a96497b2969276a974a074b9a37692978192712190a094a974a37491747143978192717140 box27136_10_gram50_run0_eq (box27136_10_gram50_run32_eq)

def box27136_10_gram50 : Tree 12 := .close 51 0x706276a9a69760949062927164a0a69021907620a697649792766094607290627620609464a96497a690a6b3637063a9a6976394a6b360b27692607292712190b0a96497b2969276a974a074b9a37692978192712190a094a974a37491747143978192717140
private theorem box27136_10_gram50_checked : box27136_10_gram50.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram50_run (by decide +kernel)

def box27136_10_gram48 : Tree 12 := .split 8 0x90436372218032709374827380737043 4 7 (-68177853000670) box27136_10_gram49 box27136_10_gram50
private theorem box27136_10_gram48_checked : box27136_10_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram48_run box27136_10_gram48_left_eq box27136_10_gram48_right_eq box27136_10_gram49_checked box27136_10_gram50_checked

def box27136_10_gram24 : Tree 12 := .split 8 0xb0a36394a094904364977194a9749374 3 7 (140631616471862) box27136_10_gram25 box27136_10_gram48
theorem box27136_10_gram24_checked : box27136_10_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram24_run box27136_10_gram24_left_eq box27136_10_gram24_right_eq box27136_10_gram25_checked box27136_10_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
