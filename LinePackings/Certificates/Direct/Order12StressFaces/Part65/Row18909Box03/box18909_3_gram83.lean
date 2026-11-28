module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram82_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_3_gram83_run0 : Option (Grid 12) := box18909_3_gram83_run0Rows.map Grid.ofRows
private theorem box18909_3_gram83_run0_eq : (box18909_3_gram82_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_3_gram83_run0 := by decide +kernel

private theorem box18909_3_gram83_run : box18909_3_gram82_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_3_gram83_run0 :=
  box18909_3_gram83_run0_eq

private def box18909_3_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram83_run0 0 0 5 9 (125314534027867) false).map Grid.toRows)
private def box18909_3_gram83_left : Option (Grid 12) := box18909_3_gram83_leftRows.map Grid.ofRows
private theorem box18909_3_gram83_left_eq : splitChild? row18909Orientation.signs box18909_3_gram83_run0 0 0 5 9 (125314534027867) false = box18909_3_gram83_left := by decide +kernel

private def box18909_3_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram83_run0 0 0 5 9 (125314534027867) true).map Grid.toRows)
private def box18909_3_gram83_right : Option (Grid 12) := box18909_3_gram83_rightRows.map Grid.ofRows
private theorem box18909_3_gram83_right_eq : splitChild? row18909Orientation.signs box18909_3_gram83_run0 0 0 5 9 (125314534027867) true = box18909_3_gram83_right := by decide +kernel

private theorem box18909_3_gram84_run : box18909_3_gram83_left.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram83_left :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram83_left

private def box18909_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram83_left 0 0 1 9 (78186507956168) false).map Grid.toRows)
private def box18909_3_gram84_left : Option (Grid 12) := box18909_3_gram84_leftRows.map Grid.ofRows
private theorem box18909_3_gram84_left_eq : splitChild? row18909Orientation.signs box18909_3_gram83_left 0 0 1 9 (78186507956168) false = box18909_3_gram84_left := by decide +kernel

private def box18909_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram83_left 0 0 1 9 (78186507956168) true).map Grid.toRows)
private def box18909_3_gram84_right : Option (Grid 12) := box18909_3_gram84_rightRows.map Grid.ofRows
private theorem box18909_3_gram84_right_eq : splitChild? row18909Orientation.signs box18909_3_gram83_left 0 0 1 9 (78186507956168) true = box18909_3_gram84_right := by decide +kernel

private theorem box18909_3_gram85_run : box18909_3_gram84_left.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram84_left :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram84_left

private def box18909_3_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram84_left 0 0 3 9 (-158156286363845) false).map Grid.toRows)
private def box18909_3_gram85_left : Option (Grid 12) := box18909_3_gram85_leftRows.map Grid.ofRows
private theorem box18909_3_gram85_left_eq : splitChild? row18909Orientation.signs box18909_3_gram84_left 0 0 3 9 (-158156286363845) false = box18909_3_gram85_left := by decide +kernel

private def box18909_3_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram84_left 0 0 3 9 (-158156286363845) true).map Grid.toRows)
private def box18909_3_gram85_right : Option (Grid 12) := box18909_3_gram85_rightRows.map Grid.ofRows
private theorem box18909_3_gram85_right_eq : splitChild? row18909Orientation.signs box18909_3_gram84_left 0 0 3 9 (-158156286363845) true = box18909_3_gram85_right := by decide +kernel

private def box18909_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram85_left.bind (run row18909Orientation.signs 3 0x904343818193))).map Grid.toRows)
private def box18909_3_gram86_run0 : Option (Grid 12) := box18909_3_gram86_run0Rows.map Grid.ofRows
private theorem box18909_3_gram86_run0_eq : (box18909_3_gram85_left.bind (run row18909Orientation.signs 3 0x904343818193)) = box18909_3_gram86_run0 := by decide +kernel

private theorem box18909_3_gram86_run : box18909_3_gram85_left.bind (run row18909Orientation.signs 3 0x904343818193) = box18909_3_gram86_run0 :=
  box18909_3_gram86_run0_eq

def box18909_3_gram86 : Tree 12 := .close 3 0x904343818193
private theorem box18909_3_gram86_checked : box18909_3_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram85_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram86_run (by decide +kernel)

private theorem box18909_3_gram87_run : box18909_3_gram85_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram85_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram85_right

private def box18909_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram85_right 0 0 5 9 (88638210140503) false).map Grid.toRows)
private def box18909_3_gram87_left : Option (Grid 12) := box18909_3_gram87_leftRows.map Grid.ofRows
private theorem box18909_3_gram87_left_eq : splitChild? row18909Orientation.signs box18909_3_gram85_right 0 0 5 9 (88638210140503) false = box18909_3_gram87_left := by decide +kernel

private def box18909_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram85_right 0 0 5 9 (88638210140503) true).map Grid.toRows)
private def box18909_3_gram87_right : Option (Grid 12) := box18909_3_gram87_rightRows.map Grid.ofRows
private theorem box18909_3_gram87_right_eq : splitChild? row18909Orientation.signs box18909_3_gram85_right 0 0 5 9 (88638210140503) true = box18909_3_gram87_right := by decide +kernel

private def box18909_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram87_left.bind (run row18909Orientation.signs 32 0x539772a5a19592537253215375a1a971a251213032105397a195215375a1a971a1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_3_gram88_run0 : Option (Grid 12) := box18909_3_gram88_run0Rows.map Grid.ofRows
private theorem box18909_3_gram88_run0_eq : (box18909_3_gram87_left.bind (run row18909Orientation.signs 32 0x539772a5a19592537253215375a1a971a251213032105397a195215375a1a971a1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195)) = box18909_3_gram88_run0 := by decide +kernel

private def box18909_3_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram88_run0.bind (run row18909Orientation.signs 2 0x539772a5))).map Grid.toRows)
private def box18909_3_gram88_run32 : Option (Grid 12) := box18909_3_gram88_run32Rows.map Grid.ofRows
private theorem box18909_3_gram88_run32_eq : (box18909_3_gram88_run0.bind (run row18909Orientation.signs 2 0x539772a5)) = box18909_3_gram88_run32 := by decide +kernel

private theorem box18909_3_gram88_run : box18909_3_gram87_left.bind (run row18909Orientation.signs 34 0x539772a5a19592537253215375a1a971a251213032105397a195215375a1a971a1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195) = box18909_3_gram88_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x539772a5a19592537253215375a1a971a251213032105397a195215375a1a971a1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195 box18909_3_gram88_run0_eq (box18909_3_gram88_run32_eq)

private def box18909_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram88_run32 0 0 1 9 (47507386556405) false).map Grid.toRows)
private def box18909_3_gram88_left : Option (Grid 12) := box18909_3_gram88_leftRows.map Grid.ofRows
private theorem box18909_3_gram88_left_eq : splitChild? row18909Orientation.signs box18909_3_gram88_run32 0 0 1 9 (47507386556405) false = box18909_3_gram88_left := by decide +kernel

private def box18909_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram88_run32 0 0 1 9 (47507386556405) true).map Grid.toRows)
private def box18909_3_gram88_right : Option (Grid 12) := box18909_3_gram88_rightRows.map Grid.ofRows
private theorem box18909_3_gram88_right_eq : splitChild? row18909Orientation.signs box18909_3_gram88_run32 0 0 1 9 (47507386556405) true = box18909_3_gram88_right := by decide +kernel

private def box18909_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram88_left.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a1a971a95192516390213032105397a19561942153605275a175916591549143917291a97190515031213061203210))).map Grid.toRows)
private def box18909_3_gram89_run0 : Option (Grid 12) := box18909_3_gram89_run0Rows.map Grid.ofRows
private theorem box18909_3_gram89_run0_eq : (box18909_3_gram88_left.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a1a971a95192516390213032105397a19561942153605275a175916591549143917291a97190515031213061203210)) = box18909_3_gram89_run0 := by decide +kernel

private def box18909_3_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram89_run0.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431))).map Grid.toRows)
private def box18909_3_gram89_run32 : Option (Grid 12) := box18909_3_gram89_run32Rows.map Grid.ofRows
private theorem box18909_3_gram89_run32_eq : (box18909_3_gram89_run0.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431)) = box18909_3_gram89_run32 := by decide +kernel

private def box18909_3_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram89_run32.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496))).map Grid.toRows)
private def box18909_3_gram89_run64 : Option (Grid 12) := box18909_3_gram89_run64Rows.map Grid.ofRows
private theorem box18909_3_gram89_run64_eq : (box18909_3_gram89_run32.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496)) = box18909_3_gram89_run64 := by decide +kernel

private def box18909_3_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram89_run64.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051))).map Grid.toRows)
private def box18909_3_gram89_run96 : Option (Grid 12) := box18909_3_gram89_run96Rows.map Grid.ofRows
private theorem box18909_3_gram89_run96_eq : (box18909_3_gram89_run64.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051)) = box18909_3_gram89_run96 := by decide +kernel

private def box18909_3_gram89_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram89_run96.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891))).map Grid.toRows)
private def box18909_3_gram89_run128 : Option (Grid 12) := box18909_3_gram89_run128Rows.map Grid.ofRows
private theorem box18909_3_gram89_run128_eq : (box18909_3_gram89_run96.bind (run row18909Orientation.signs 32 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891)) = box18909_3_gram89_run128 := by decide +kernel

private def box18909_3_gram89_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram89_run128.bind (run row18909Orientation.signs 13 0x80655083856363726052769185916580852086baa6b8a8b682b6))).map Grid.toRows)
private def box18909_3_gram89_run160 : Option (Grid 12) := box18909_3_gram89_run160Rows.map Grid.ofRows
private theorem box18909_3_gram89_run160_eq : (box18909_3_gram89_run128.bind (run row18909Orientation.signs 13 0x80655083856363726052769185916580852086baa6b8a8b682b6)) = box18909_3_gram89_run160 := by decide +kernel

private theorem box18909_3_gram89_run : box18909_3_gram88_left.bind (run row18909Orientation.signs 173 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a1a971a95192516390213032105397a19561942153605275a175916591549143917291a97190515031213061203210) = box18909_3_gram89_run160 :=
  run_from_eq row18909Orientation.signs 32 141 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a1a971a95192516390213032105397a19561942153605275a175916591549143917291a97190515031213061203210 box18909_3_gram89_run0_eq (run_from_eq row18909Orientation.signs 32 109 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431 box18909_3_gram89_run32_eq (run_from_eq row18909Orientation.signs 32 77 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496 box18909_3_gram89_run64_eq (run_from_eq row18909Orientation.signs 32 45 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051 box18909_3_gram89_run96_eq (run_from_eq row18909Orientation.signs 32 13 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891 box18909_3_gram89_run128_eq (box18909_3_gram89_run160_eq)))))

def box18909_3_gram89 : Tree 12 := .close 173 0x80655083856363726052769185916580852086baa6b8a8b682b672a561959865b265756386536372b562605265328132a891a69176918541321086baa6b8a8b682b6549672a56195b2657563985386532153814363726532a891a69176914351854154318231503143802130321086ba5397a8b6549672a5619575639853865364532153854381436372653275a1a891a6917691a97143514051854154314380213032105397549672a5a1956195756398536453215381436372653275a172a17691a971a271a951435140518541543143802130321053975496a195619572636453215381436372653275a172a17691a291a9719251405154314380213032105397a19521536372617275a172a17691a291a971a95140515431213032105397a195729321536152653275a1a971a95192516390213032105397a19561942153605275a175916591549143917291a97190515031213061203210
private theorem box18909_3_gram89_checked : box18909_3_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram88_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram89_run (by decide +kernel)

private def box18909_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram88_right.bind (run row18909Orientation.signs 18 0x605265916051619561946453615265326390605265329051503163903210549143919051))).map Grid.toRows)
private def box18909_3_gram90_run0 : Option (Grid 12) := box18909_3_gram90_run0Rows.map Grid.ofRows
private theorem box18909_3_gram90_run0_eq : (box18909_3_gram88_right.bind (run row18909Orientation.signs 18 0x605265916051619561946453615265326390605265329051503163903210549143919051)) = box18909_3_gram90_run0 := by decide +kernel

private theorem box18909_3_gram90_run : box18909_3_gram88_right.bind (run row18909Orientation.signs 18 0x605265916051619561946453615265326390605265329051503163903210549143919051) = box18909_3_gram90_run0 :=
  box18909_3_gram90_run0_eq

def box18909_3_gram90 : Tree 12 := .close 18 0x605265916051619561946453615265326390605265329051503163903210549143919051
private theorem box18909_3_gram90_checked : box18909_3_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram88_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram90_run (by decide +kernel)

def box18909_3_gram88 : Tree 12 := .split 34 0x539772a5a19592537253215375a1a971a251213032105397a195215375a1a971a1956052a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195 1 9 (47507386556405) box18909_3_gram89 box18909_3_gram90
private theorem box18909_3_gram88_checked : box18909_3_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram87_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram88_run box18909_3_gram88_left_eq box18909_3_gram88_right_eq box18909_3_gram89_checked box18909_3_gram90_checked

private def box18909_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram87_right.bind (run row18909Orientation.signs 23 0xa093a352a052a291a971905150319253a3975397a19575a1a971a951a195a971a951a195a971a951a1957591a951))).map Grid.toRows)
private def box18909_3_gram91_run0 : Option (Grid 12) := box18909_3_gram91_run0Rows.map Grid.ofRows
private theorem box18909_3_gram91_run0_eq : (box18909_3_gram87_right.bind (run row18909Orientation.signs 23 0xa093a352a052a291a971905150319253a3975397a19575a1a971a951a195a971a951a195a971a951a1957591a951)) = box18909_3_gram91_run0 := by decide +kernel

private theorem box18909_3_gram91_run : box18909_3_gram87_right.bind (run row18909Orientation.signs 23 0xa093a352a052a291a971905150319253a3975397a19575a1a971a951a195a971a951a195a971a951a1957591a951) = box18909_3_gram91_run0 :=
  box18909_3_gram91_run0_eq

private def box18909_3_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram91_run0 0 0 1 9 (47507386556405) false).map Grid.toRows)
private def box18909_3_gram91_left : Option (Grid 12) := box18909_3_gram91_leftRows.map Grid.ofRows
private theorem box18909_3_gram91_left_eq : splitChild? row18909Orientation.signs box18909_3_gram91_run0 0 0 1 9 (47507386556405) false = box18909_3_gram91_left := by decide +kernel

private def box18909_3_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram91_run0 0 0 1 9 (47507386556405) true).map Grid.toRows)
private def box18909_3_gram91_right : Option (Grid 12) := box18909_3_gram91_rightRows.map Grid.ofRows
private theorem box18909_3_gram91_right_eq : splitChild? row18909Orientation.signs box18909_3_gram91_run0 0 0 1 9 (47507386556405) true = box18909_3_gram91_right := by decide +kernel

private def box18909_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram91_left.bind (run row18909Orientation.signs 9 0xa310a397a195a052a291a971a9519251a031))).map Grid.toRows)
private def box18909_3_gram92_run0 : Option (Grid 12) := box18909_3_gram92_run0Rows.map Grid.ofRows
private theorem box18909_3_gram92_run0_eq : (box18909_3_gram91_left.bind (run row18909Orientation.signs 9 0xa310a397a195a052a291a971a9519251a031)) = box18909_3_gram92_run0 := by decide +kernel

private theorem box18909_3_gram92_run : box18909_3_gram91_left.bind (run row18909Orientation.signs 9 0xa310a397a195a052a291a971a9519251a031) = box18909_3_gram92_run0 :=
  box18909_3_gram92_run0_eq

def box18909_3_gram92 : Tree 12 := .close 9 0xa310a397a195a052a291a971a9519251a031
private theorem box18909_3_gram92_checked : box18909_3_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram91_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram92_run (by decide +kernel)

private def box18909_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram91_right.bind (run row18909Orientation.signs 6 0x312032a5a231a397a195a951))).map Grid.toRows)
private def box18909_3_gram93_run0 : Option (Grid 12) := box18909_3_gram93_run0Rows.map Grid.ofRows
private theorem box18909_3_gram93_run0_eq : (box18909_3_gram91_right.bind (run row18909Orientation.signs 6 0x312032a5a231a397a195a951)) = box18909_3_gram93_run0 := by decide +kernel

private theorem box18909_3_gram93_run : box18909_3_gram91_right.bind (run row18909Orientation.signs 6 0x312032a5a231a397a195a951) = box18909_3_gram93_run0 :=
  box18909_3_gram93_run0_eq

def box18909_3_gram93 : Tree 12 := .close 6 0x312032a5a231a397a195a951
private theorem box18909_3_gram93_checked : box18909_3_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram91_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram93_run (by decide +kernel)

def box18909_3_gram91 : Tree 12 := .split 23 0xa093a352a052a291a971905150319253a3975397a19575a1a971a951a195a971a951a195a971a951a1957591a951 1 9 (47507386556405) box18909_3_gram92 box18909_3_gram93
private theorem box18909_3_gram91_checked : box18909_3_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram91_run box18909_3_gram91_left_eq box18909_3_gram91_right_eq box18909_3_gram92_checked box18909_3_gram93_checked

def box18909_3_gram87 : Tree 12 := .split 0 0x0 5 9 (88638210140503) box18909_3_gram88 box18909_3_gram91
private theorem box18909_3_gram87_checked : box18909_3_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram87_run box18909_3_gram87_left_eq box18909_3_gram87_right_eq box18909_3_gram88_checked box18909_3_gram91_checked

def box18909_3_gram85 : Tree 12 := .split 0 0x0 3 9 (-158156286363845) box18909_3_gram86 box18909_3_gram87
private theorem box18909_3_gram85_checked : box18909_3_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram84_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram85_run box18909_3_gram85_left_eq box18909_3_gram85_right_eq box18909_3_gram86_checked box18909_3_gram87_checked

private def box18909_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram84_right.bind (run row18909Orientation.signs 6 0xa195a3979153a97193519531))).map Grid.toRows)
private def box18909_3_gram94_run0 : Option (Grid 12) := box18909_3_gram94_run0Rows.map Grid.ofRows
private theorem box18909_3_gram94_run0_eq : (box18909_3_gram84_right.bind (run row18909Orientation.signs 6 0xa195a3979153a97193519531)) = box18909_3_gram94_run0 := by decide +kernel

private theorem box18909_3_gram94_run : box18909_3_gram84_right.bind (run row18909Orientation.signs 6 0xa195a3979153a97193519531) = box18909_3_gram94_run0 :=
  box18909_3_gram94_run0_eq

private def box18909_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram94_run0 0 0 1 9 (103261303394207) false).map Grid.toRows)
private def box18909_3_gram94_left : Option (Grid 12) := box18909_3_gram94_leftRows.map Grid.ofRows
private theorem box18909_3_gram94_left_eq : splitChild? row18909Orientation.signs box18909_3_gram94_run0 0 0 1 9 (103261303394207) false = box18909_3_gram94_left := by decide +kernel

private def box18909_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram94_run0 0 0 1 9 (103261303394207) true).map Grid.toRows)
private def box18909_3_gram94_right : Option (Grid 12) := box18909_3_gram94_rightRows.map Grid.ofRows
private theorem box18909_3_gram94_right_eq : splitChild? row18909Orientation.signs box18909_3_gram94_run0 0 0 1 9 (103261303394207) true = box18909_3_gram94_right := by decide +kernel

private def box18909_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram94_left.bind (run row18909Orientation.signs 12 0x312032a5a293a9539253a352a9719351a231a1955391a971))).map Grid.toRows)
private def box18909_3_gram95_run0 : Option (Grid 12) := box18909_3_gram95_run0Rows.map Grid.ofRows
private theorem box18909_3_gram95_run0_eq : (box18909_3_gram94_left.bind (run row18909Orientation.signs 12 0x312032a5a293a9539253a352a9719351a231a1955391a971)) = box18909_3_gram95_run0 := by decide +kernel

private theorem box18909_3_gram95_run : box18909_3_gram94_left.bind (run row18909Orientation.signs 12 0x312032a5a293a9539253a352a9719351a231a1955391a971) = box18909_3_gram95_run0 :=
  box18909_3_gram95_run0_eq

def box18909_3_gram95 : Tree 12 := .close 12 0x312032a5a293a9539253a352a9719351a231a1955391a971
private theorem box18909_3_gram95_checked : box18909_3_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram94_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram95_run (by decide +kernel)

private def box18909_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram94_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_3_gram96_run0 : Option (Grid 12) := box18909_3_gram96_run0Rows.map Grid.ofRows
private theorem box18909_3_gram96_run0_eq : (box18909_3_gram94_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_3_gram96_run0 := by decide +kernel

private theorem box18909_3_gram96_run : box18909_3_gram94_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_3_gram96_run0 :=
  box18909_3_gram96_run0_eq

def box18909_3_gram96 : Tree 12 := .close 1 0x9031
private theorem box18909_3_gram96_checked : box18909_3_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram94_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram96_run (by decide +kernel)

def box18909_3_gram94 : Tree 12 := .split 6 0xa195a3979153a97193519531 1 9 (103261303394207) box18909_3_gram95 box18909_3_gram96
private theorem box18909_3_gram94_checked : box18909_3_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram84_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram94_run box18909_3_gram94_left_eq box18909_3_gram94_right_eq box18909_3_gram95_checked box18909_3_gram96_checked

def box18909_3_gram84 : Tree 12 := .split 0 0x0 1 9 (78186507956168) box18909_3_gram85 box18909_3_gram94
private theorem box18909_3_gram84_checked : box18909_3_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram83_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram84_run box18909_3_gram84_left_eq box18909_3_gram84_right_eq box18909_3_gram85_checked box18909_3_gram94_checked

private theorem box18909_3_gram97_run : box18909_3_gram83_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram83_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram83_right

private def box18909_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram83_right 0 0 1 9 (72427505389381) false).map Grid.toRows)
private def box18909_3_gram97_left : Option (Grid 12) := box18909_3_gram97_leftRows.map Grid.ofRows
private theorem box18909_3_gram97_left_eq : splitChild? row18909Orientation.signs box18909_3_gram83_right 0 0 1 9 (72427505389381) false = box18909_3_gram97_left := by decide +kernel

private def box18909_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram83_right 0 0 1 9 (72427505389381) true).map Grid.toRows)
private def box18909_3_gram97_right : Option (Grid 12) := box18909_3_gram97_rightRows.map Grid.ofRows
private theorem box18909_3_gram97_right_eq : splitChild? row18909Orientation.signs box18909_3_gram83_right 0 0 1 9 (72427505389381) true = box18909_3_gram97_right := by decide +kernel

private theorem box18909_3_gram98_run : box18909_3_gram97_left.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram97_left :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram97_left

private def box18909_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram97_left 0 0 3 9 (-158156286363845) false).map Grid.toRows)
private def box18909_3_gram98_left : Option (Grid 12) := box18909_3_gram98_leftRows.map Grid.ofRows
private theorem box18909_3_gram98_left_eq : splitChild? row18909Orientation.signs box18909_3_gram97_left 0 0 3 9 (-158156286363845) false = box18909_3_gram98_left := by decide +kernel

private def box18909_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram97_left 0 0 3 9 (-158156286363845) true).map Grid.toRows)
private def box18909_3_gram98_right : Option (Grid 12) := box18909_3_gram98_rightRows.map Grid.ofRows
private theorem box18909_3_gram98_right_eq : splitChild? row18909Orientation.signs box18909_3_gram97_left 0 0 3 9 (-158156286363845) true = box18909_3_gram98_right := by decide +kernel

private def box18909_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram98_left.bind (run row18909Orientation.signs 3 0x904343818193))).map Grid.toRows)
private def box18909_3_gram99_run0 : Option (Grid 12) := box18909_3_gram99_run0Rows.map Grid.ofRows
private theorem box18909_3_gram99_run0_eq : (box18909_3_gram98_left.bind (run row18909Orientation.signs 3 0x904343818193)) = box18909_3_gram99_run0 := by decide +kernel

private theorem box18909_3_gram99_run : box18909_3_gram98_left.bind (run row18909Orientation.signs 3 0x904343818193) = box18909_3_gram99_run0 :=
  box18909_3_gram99_run0_eq

def box18909_3_gram99 : Tree 12 := .close 3 0x904343818193
private theorem box18909_3_gram99_checked : box18909_3_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram98_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram99_run (by decide +kernel)

private def box18909_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram98_right.bind (run row18909Orientation.signs 2 0xa9519532))).map Grid.toRows)
private def box18909_3_gram100_run0 : Option (Grid 12) := box18909_3_gram100_run0Rows.map Grid.ofRows
private theorem box18909_3_gram100_run0_eq : (box18909_3_gram98_right.bind (run row18909Orientation.signs 2 0xa9519532)) = box18909_3_gram100_run0 := by decide +kernel

private theorem box18909_3_gram100_run : box18909_3_gram98_right.bind (run row18909Orientation.signs 2 0xa9519532) = box18909_3_gram100_run0 :=
  box18909_3_gram100_run0_eq

private def box18909_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram100_run0 0 0 5 9 (159226742360754) false).map Grid.toRows)
private def box18909_3_gram100_left : Option (Grid 12) := box18909_3_gram100_leftRows.map Grid.ofRows
private theorem box18909_3_gram100_left_eq : splitChild? row18909Orientation.signs box18909_3_gram100_run0 0 0 5 9 (159226742360754) false = box18909_3_gram100_left := by decide +kernel

private def box18909_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram100_run0 0 0 5 9 (159226742360754) true).map Grid.toRows)
private def box18909_3_gram100_right : Option (Grid 12) := box18909_3_gram100_rightRows.map Grid.ofRows
private theorem box18909_3_gram100_right_eq : splitChild? row18909Orientation.signs box18909_3_gram100_run0 0 0 5 9 (159226742360754) true = box18909_3_gram100_right := by decide +kernel

private def box18909_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram100_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195))).map Grid.toRows)
private def box18909_3_gram101_run0 : Option (Grid 12) := box18909_3_gram101_run0Rows.map Grid.ofRows
private theorem box18909_3_gram101_run0_eq : (box18909_3_gram100_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195)) = box18909_3_gram101_run0 := by decide +kernel

private theorem box18909_3_gram101_run : box18909_3_gram100_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195) = box18909_3_gram101_run0 :=
  box18909_3_gram101_run0_eq

def box18909_3_gram101 : Tree 12 := .close 7 0xa253a231a397a195a971a951a195
private theorem box18909_3_gram101_checked : box18909_3_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram101_run (by decide +kernel)

private def box18909_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram100_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_3_gram102_run0 : Option (Grid 12) := box18909_3_gram102_run0Rows.map Grid.ofRows
private theorem box18909_3_gram102_run0_eq : (box18909_3_gram100_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_3_gram102_run0 := by decide +kernel

private theorem box18909_3_gram102_run : box18909_3_gram100_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_3_gram102_run0 :=
  box18909_3_gram102_run0_eq

def box18909_3_gram102 : Tree 12 := .close 2 0x31202195
private theorem box18909_3_gram102_checked : box18909_3_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram102_run (by decide +kernel)

def box18909_3_gram100 : Tree 12 := .split 2 0xa9519532 5 9 (159226742360754) box18909_3_gram101 box18909_3_gram102
private theorem box18909_3_gram100_checked : box18909_3_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram98_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram100_run box18909_3_gram100_left_eq box18909_3_gram100_right_eq box18909_3_gram101_checked box18909_3_gram102_checked

def box18909_3_gram98 : Tree 12 := .split 0 0x0 3 9 (-158156286363845) box18909_3_gram99 box18909_3_gram100
private theorem box18909_3_gram98_checked : box18909_3_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram97_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram98_run box18909_3_gram98_left_eq box18909_3_gram98_right_eq box18909_3_gram99_checked box18909_3_gram100_checked

private def box18909_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram97_right.bind (run row18909Orientation.signs 2 0x9132a971))).map Grid.toRows)
private def box18909_3_gram103_run0 : Option (Grid 12) := box18909_3_gram103_run0Rows.map Grid.ofRows
private theorem box18909_3_gram103_run0_eq : (box18909_3_gram97_right.bind (run row18909Orientation.signs 2 0x9132a971)) = box18909_3_gram103_run0 := by decide +kernel

private theorem box18909_3_gram103_run : box18909_3_gram97_right.bind (run row18909Orientation.signs 2 0x9132a971) = box18909_3_gram103_run0 :=
  box18909_3_gram103_run0_eq

private def box18909_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram103_run0 0 0 3 9 (-149923307424311) false).map Grid.toRows)
private def box18909_3_gram103_left : Option (Grid 12) := box18909_3_gram103_leftRows.map Grid.ofRows
private theorem box18909_3_gram103_left_eq : splitChild? row18909Orientation.signs box18909_3_gram103_run0 0 0 3 9 (-149923307424311) false = box18909_3_gram103_left := by decide +kernel

private def box18909_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram103_run0 0 0 3 9 (-149923307424311) true).map Grid.toRows)
private def box18909_3_gram103_right : Option (Grid 12) := box18909_3_gram103_rightRows.map Grid.ofRows
private theorem box18909_3_gram103_right_eq : splitChild? row18909Orientation.signs box18909_3_gram103_run0 0 0 3 9 (-149923307424311) true = box18909_3_gram103_right := by decide +kernel

private def box18909_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram103_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_3_gram104_run0 : Option (Grid 12) := box18909_3_gram104_run0Rows.map Grid.ofRows
private theorem box18909_3_gram104_run0_eq : (box18909_3_gram103_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_3_gram104_run0 := by decide +kernel

private theorem box18909_3_gram104_run : box18909_3_gram103_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_3_gram104_run0 :=
  box18909_3_gram104_run0_eq

def box18909_3_gram104 : Tree 12 := .close 1 0x9031
private theorem box18909_3_gram104_checked : box18909_3_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram103_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram104_run (by decide +kernel)

private def box18909_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram103_right.bind (run row18909Orientation.signs 4 0x9132a19592539532))).map Grid.toRows)
private def box18909_3_gram105_run0 : Option (Grid 12) := box18909_3_gram105_run0Rows.map Grid.ofRows
private theorem box18909_3_gram105_run0_eq : (box18909_3_gram103_right.bind (run row18909Orientation.signs 4 0x9132a19592539532)) = box18909_3_gram105_run0 := by decide +kernel

private theorem box18909_3_gram105_run : box18909_3_gram103_right.bind (run row18909Orientation.signs 4 0x9132a19592539532) = box18909_3_gram105_run0 :=
  box18909_3_gram105_run0_eq

private def box18909_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram105_run0 0 0 5 9 (158743676689444) false).map Grid.toRows)
private def box18909_3_gram105_left : Option (Grid 12) := box18909_3_gram105_leftRows.map Grid.ofRows
private theorem box18909_3_gram105_left_eq : splitChild? row18909Orientation.signs box18909_3_gram105_run0 0 0 5 9 (158743676689444) false = box18909_3_gram105_left := by decide +kernel

private def box18909_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram105_run0 0 0 5 9 (158743676689444) true).map Grid.toRows)
private def box18909_3_gram105_right : Option (Grid 12) := box18909_3_gram105_rightRows.map Grid.ofRows
private theorem box18909_3_gram105_right_eq : splitChild? row18909Orientation.signs box18909_3_gram105_run0 0 0 5 9 (158743676689444) true = box18909_3_gram105_right := by decide +kernel

private def box18909_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram105_left.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_3_gram106_run0 : Option (Grid 12) := box18909_3_gram106_run0Rows.map Grid.ofRows
private theorem box18909_3_gram106_run0_eq : (box18909_3_gram105_left.bind (run row18909Orientation.signs 1 0xa195)) = box18909_3_gram106_run0 := by decide +kernel

private theorem box18909_3_gram106_run : box18909_3_gram105_left.bind (run row18909Orientation.signs 1 0xa195) = box18909_3_gram106_run0 :=
  box18909_3_gram106_run0_eq

private def box18909_3_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram106_run0 0 0 1 9 (99212768657006) false).map Grid.toRows)
private def box18909_3_gram106_left : Option (Grid 12) := box18909_3_gram106_leftRows.map Grid.ofRows
private theorem box18909_3_gram106_left_eq : splitChild? row18909Orientation.signs box18909_3_gram106_run0 0 0 1 9 (99212768657006) false = box18909_3_gram106_left := by decide +kernel

private def box18909_3_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram106_run0 0 0 1 9 (99212768657006) true).map Grid.toRows)
private def box18909_3_gram106_right : Option (Grid 12) := box18909_3_gram106_rightRows.map Grid.ofRows
private theorem box18909_3_gram106_right_eq : splitChild? row18909Orientation.signs box18909_3_gram106_run0 0 0 1 9 (99212768657006) true = box18909_3_gram106_right := by decide +kernel

private def box18909_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram106_left.bind (run row18909Orientation.signs 5 0xa253a352a231a397a951))).map Grid.toRows)
private def box18909_3_gram107_run0 : Option (Grid 12) := box18909_3_gram107_run0Rows.map Grid.ofRows
private theorem box18909_3_gram107_run0_eq : (box18909_3_gram106_left.bind (run row18909Orientation.signs 5 0xa253a352a231a397a951)) = box18909_3_gram107_run0 := by decide +kernel

private theorem box18909_3_gram107_run : box18909_3_gram106_left.bind (run row18909Orientation.signs 5 0xa253a352a231a397a951) = box18909_3_gram107_run0 :=
  box18909_3_gram107_run0_eq

def box18909_3_gram107 : Tree 12 := .close 5 0xa253a352a231a397a951
private theorem box18909_3_gram107_checked : box18909_3_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram106_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram107_run (by decide +kernel)

private def box18909_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram106_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_3_gram108_run0 : Option (Grid 12) := box18909_3_gram108_run0Rows.map Grid.ofRows
private theorem box18909_3_gram108_run0_eq : (box18909_3_gram106_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_3_gram108_run0 := by decide +kernel

private theorem box18909_3_gram108_run : box18909_3_gram106_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_3_gram108_run0 :=
  box18909_3_gram108_run0_eq

def box18909_3_gram108 : Tree 12 := .close 1 0x9031
private theorem box18909_3_gram108_checked : box18909_3_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram106_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram108_run (by decide +kernel)

def box18909_3_gram106 : Tree 12 := .split 1 0xa195 1 9 (99212768657006) box18909_3_gram107 box18909_3_gram108
private theorem box18909_3_gram106_checked : box18909_3_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram105_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram106_run box18909_3_gram106_left_eq box18909_3_gram106_right_eq box18909_3_gram107_checked box18909_3_gram108_checked

private def box18909_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram105_right.bind (run row18909Orientation.signs 13 0xa293a253925353623210a39763952195925365929132a9519251))).map Grid.toRows)
private def box18909_3_gram109_run0 : Option (Grid 12) := box18909_3_gram109_run0Rows.map Grid.ofRows
private theorem box18909_3_gram109_run0_eq : (box18909_3_gram105_right.bind (run row18909Orientation.signs 13 0xa293a253925353623210a39763952195925365929132a9519251)) = box18909_3_gram109_run0 := by decide +kernel

private theorem box18909_3_gram109_run : box18909_3_gram105_right.bind (run row18909Orientation.signs 13 0xa293a253925353623210a39763952195925365929132a9519251) = box18909_3_gram109_run0 :=
  box18909_3_gram109_run0_eq

def box18909_3_gram109 : Tree 12 := .close 13 0xa293a253925353623210a39763952195925365929132a9519251
private theorem box18909_3_gram109_checked : box18909_3_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram105_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram109_run (by decide +kernel)

def box18909_3_gram105 : Tree 12 := .split 4 0x9132a19592539532 5 9 (158743676689444) box18909_3_gram106 box18909_3_gram109
private theorem box18909_3_gram105_checked : box18909_3_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram105_run box18909_3_gram105_left_eq box18909_3_gram105_right_eq box18909_3_gram106_checked box18909_3_gram109_checked

def box18909_3_gram103 : Tree 12 := .split 2 0x9132a971 3 9 (-149923307424311) box18909_3_gram104 box18909_3_gram105
private theorem box18909_3_gram103_checked : box18909_3_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram97_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram103_run box18909_3_gram103_left_eq box18909_3_gram103_right_eq box18909_3_gram104_checked box18909_3_gram105_checked

def box18909_3_gram97 : Tree 12 := .split 0 0x0 1 9 (72427505389381) box18909_3_gram98 box18909_3_gram103
private theorem box18909_3_gram97_checked : box18909_3_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram83_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram97_run box18909_3_gram97_left_eq box18909_3_gram97_right_eq box18909_3_gram98_checked box18909_3_gram103_checked

def box18909_3_gram83 : Tree 12 := .split 1 0x6397 5 9 (125314534027867) box18909_3_gram84 box18909_3_gram97
theorem box18909_3_gram83_checked : box18909_3_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram82_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram83_run box18909_3_gram83_left_eq box18909_3_gram83_right_eq box18909_3_gram84_checked box18909_3_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
