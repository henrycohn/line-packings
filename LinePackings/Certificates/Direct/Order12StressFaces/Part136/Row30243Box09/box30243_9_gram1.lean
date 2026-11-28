module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box09.Bounds

/-! # Gram checks for row 30243 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_9_gram1_run : box30243_9_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_9_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_9_gram0_left

private def box30243_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram0_left 0 0 3 4 (-9157891317178) false).map Grid.toRows)
private def box30243_9_gram1_left : Option (Grid 12) := box30243_9_gram1_leftRows.map Grid.ofRows
private theorem box30243_9_gram1_left_eq : splitChild? row30243Orientation.signs box30243_9_gram0_left 0 0 3 4 (-9157891317178) false = box30243_9_gram1_left := by decide +kernel

private def box30243_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram0_left 0 0 3 4 (-9157891317178) true).map Grid.toRows)
private def box30243_9_gram1_right : Option (Grid 12) := box30243_9_gram1_rightRows.map Grid.ofRows
private theorem box30243_9_gram1_right_eq : splitChild? row30243Orientation.signs box30243_9_gram0_left 0 0 3 4 (-9157891317178) true = box30243_9_gram1_right := by decide +kernel

private def box30243_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram1_left.bind (run row30243Orientation.signs 7 0x6053504164303184548384534031))).map Grid.toRows)
private def box30243_9_gram2_run0 : Option (Grid 12) := box30243_9_gram2_run0Rows.map Grid.ofRows
private theorem box30243_9_gram2_run0_eq : (box30243_9_gram1_left.bind (run row30243Orientation.signs 7 0x6053504164303184548384534031)) = box30243_9_gram2_run0 := by decide +kernel

private theorem box30243_9_gram2_run : box30243_9_gram1_left.bind (run row30243Orientation.signs 7 0x6053504164303184548384534031) = box30243_9_gram2_run0 :=
  box30243_9_gram2_run0_eq

private def box30243_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram2_run0 0 0 1 3 (60572968403179) false).map Grid.toRows)
private def box30243_9_gram2_left : Option (Grid 12) := box30243_9_gram2_leftRows.map Grid.ofRows
private theorem box30243_9_gram2_left_eq : splitChild? row30243Orientation.signs box30243_9_gram2_run0 0 0 1 3 (60572968403179) false = box30243_9_gram2_left := by decide +kernel

private def box30243_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram2_run0 0 0 1 3 (60572968403179) true).map Grid.toRows)
private def box30243_9_gram2_right : Option (Grid 12) := box30243_9_gram2_rightRows.map Grid.ofRows
private theorem box30243_9_gram2_right_eq : splitChild? row30243Orientation.signs box30243_9_gram2_run0 0 0 1 3 (60572968403179) true = box30243_9_gram2_right := by decide +kernel

private def box30243_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram2_left.bind (run row30243Orientation.signs 32 0x60526531603150313164615265316431215064a861a8a186654350626152a68154618631653161526531612064a860844063605365436143a68186316431543164a861a8a1848453a681648143818031217064bab497a1868175a1847153a6818175a18474837183845381537153543140316130))).map Grid.toRows)
private def box30243_9_gram3_run0 : Option (Grid 12) := box30243_9_gram3_run0Rows.map Grid.ofRows
private theorem box30243_9_gram3_run0_eq : (box30243_9_gram2_left.bind (run row30243Orientation.signs 32 0x60526531603150313164615265316431215064a861a8a186654350626152a68154618631653161526531612064a860844063605365436143a68186316431543164a861a8a1848453a681648143818031217064bab497a1868175a1847153a6818175a18474837183845381537153543140316130)) = box30243_9_gram3_run0 := by decide +kernel

private def box30243_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram3_run0.bind (run row30243Orientation.signs 26 0x60526531603150313164615265316431215064a861a8a186654350626152a68154618631653161526531612064a8608440636053))).map Grid.toRows)
private def box30243_9_gram3_run32 : Option (Grid 12) := box30243_9_gram3_run32Rows.map Grid.ofRows
private theorem box30243_9_gram3_run32_eq : (box30243_9_gram3_run0.bind (run row30243Orientation.signs 26 0x60526531603150313164615265316431215064a861a8a186654350626152a68154618631653161526531612064a8608440636053)) = box30243_9_gram3_run32 := by decide +kernel

private theorem box30243_9_gram3_run : box30243_9_gram2_left.bind (run row30243Orientation.signs 58 0x60526531603150313164615265316431215064a861a8a186654350626152a68154618631653161526531612064a860844063605365436143a68186316431543164a861a8a1848453a681648143818031217064bab497a1868175a1847153a6818175a18474837183845381537153543140316130) = box30243_9_gram3_run32 :=
  run_from_eq row30243Orientation.signs 32 26 0x60526531603150313164615265316431215064a861a8a186654350626152a68154618631653161526531612064a860844063605365436143a68186316431543164a861a8a1848453a681648143818031217064bab497a1868175a1847153a6818175a18474837183845381537153543140316130 box30243_9_gram3_run0_eq (box30243_9_gram3_run32_eq)

def box30243_9_gram3 : Tree 12 := .close 58 0x60526531603150313164615265316431215064a861a8a186654350626152a68154618631653161526531612064a860844063605365436143a68186316431543164a861a8a1848453a681648143818031217064bab497a1868175a1847153a6818175a18474837183845381537153543140316130
private theorem box30243_9_gram3_checked : box30243_9_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_9_gram3_run (by decide +kernel)

private def box30243_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130))).map Grid.toRows)
private def box30243_9_gram4_run0 : Option (Grid 12) := box30243_9_gram4_run0Rows.map Grid.ofRows
private theorem box30243_9_gram4_run0_eq : (box30243_9_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130)) = box30243_9_gram4_run0 := by decide +kernel

private theorem box30243_9_gram4_run : box30243_9_gram2_right.bind (run row30243Orientation.signs 9 0x86a4a68484536453a6814381653154316130) = box30243_9_gram4_run0 :=
  box30243_9_gram4_run0_eq

def box30243_9_gram4 : Tree 12 := .close 9 0x86a4a68484536453a6814381653154316130
private theorem box30243_9_gram4_checked : box30243_9_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram4_run (by decide +kernel)

def box30243_9_gram2 : Tree 12 := .split 7 0x6053504164303184548384534031 1 3 (60572968403179) box30243_9_gram3 box30243_9_gram4
private theorem box30243_9_gram2_checked : box30243_9_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram2_run box30243_9_gram2_left_eq box30243_9_gram2_right_eq box30243_9_gram3_checked box30243_9_gram4_checked

private theorem box30243_9_gram5_run : box30243_9_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_9_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_9_gram1_right

private def box30243_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram1_right 0 0 1 3 (81926788165730) false).map Grid.toRows)
private def box30243_9_gram5_left : Option (Grid 12) := box30243_9_gram5_leftRows.map Grid.ofRows
private theorem box30243_9_gram5_left_eq : splitChild? row30243Orientation.signs box30243_9_gram1_right 0 0 1 3 (81926788165730) false = box30243_9_gram5_left := by decide +kernel

private def box30243_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram1_right 0 0 1 3 (81926788165730) true).map Grid.toRows)
private def box30243_9_gram5_right : Option (Grid 12) := box30243_9_gram5_rightRows.map Grid.ofRows
private theorem box30243_9_gram5_right_eq : splitChild? row30243Orientation.signs box30243_9_gram1_right 0 0 1 3 (81926788165730) true = box30243_9_gram5_right := by decide +kernel

private def box30243_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram5_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_9_gram6_run0 : Option (Grid 12) := box30243_9_gram6_run0Rows.map Grid.ofRows
private theorem box30243_9_gram6_run0_eq : (box30243_9_gram5_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_9_gram6_run0 := by decide +kernel

private theorem box30243_9_gram6_run : box30243_9_gram5_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_9_gram6_run0 :=
  box30243_9_gram6_run0_eq

private def box30243_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram6_run0 0 0 3 4 (26948797603658) false).map Grid.toRows)
private def box30243_9_gram6_left : Option (Grid 12) := box30243_9_gram6_leftRows.map Grid.ofRows
private theorem box30243_9_gram6_left_eq : splitChild? row30243Orientation.signs box30243_9_gram6_run0 0 0 3 4 (26948797603658) false = box30243_9_gram6_left := by decide +kernel

private def box30243_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram6_run0 0 0 3 4 (26948797603658) true).map Grid.toRows)
private def box30243_9_gram6_right : Option (Grid 12) := box30243_9_gram6_rightRows.map Grid.ofRows
private theorem box30243_9_gram6_right_eq : splitChild? row30243Orientation.signs box30243_9_gram6_run0 0 0 3 4 (26948797603658) true = box30243_9_gram6_right := by decide +kernel

private theorem box30243_9_gram7_run : box30243_9_gram6_left.bind (run row30243Orientation.signs 0 0x0) = box30243_9_gram6_left :=
  run_from_zero row30243Orientation.signs 0 box30243_9_gram6_left

private def box30243_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram6_left 0 0 1 3 (52622097513822) false).map Grid.toRows)
private def box30243_9_gram7_left : Option (Grid 12) := box30243_9_gram7_leftRows.map Grid.ofRows
private theorem box30243_9_gram7_left_eq : splitChild? row30243Orientation.signs box30243_9_gram6_left 0 0 1 3 (52622097513822) false = box30243_9_gram7_left := by decide +kernel

private def box30243_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram6_left 0 0 1 3 (52622097513822) true).map Grid.toRows)
private def box30243_9_gram7_right : Option (Grid 12) := box30243_9_gram7_rightRows.map Grid.ofRows
private theorem box30243_9_gram7_right_eq : splitChild? row30243Orientation.signs box30243_9_gram6_left 0 0 1 3 (52622097513822) true = box30243_9_gram7_right := by decide +kernel

private def box30243_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram7_left.bind (run row30243Orientation.signs 26 0x91439381914393819143938164ba9143a6819381a18491439381803121706430b49781759184a174845374537153543140316130))).map Grid.toRows)
private def box30243_9_gram8_run0 : Option (Grid 12) := box30243_9_gram8_run0Rows.map Grid.ofRows
private theorem box30243_9_gram8_run0_eq : (box30243_9_gram7_left.bind (run row30243Orientation.signs 26 0x91439381914393819143938164ba9143a6819381a18491439381803121706430b49781759184a174845374537153543140316130)) = box30243_9_gram8_run0 := by decide +kernel

private theorem box30243_9_gram8_run : box30243_9_gram7_left.bind (run row30243Orientation.signs 26 0x91439381914393819143938164ba9143a6819381a18491439381803121706430b49781759184a174845374537153543140316130) = box30243_9_gram8_run0 :=
  box30243_9_gram8_run0_eq

private def box30243_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram8_run0 0 0 3 4 (8895453143240) false).map Grid.toRows)
private def box30243_9_gram8_left : Option (Grid 12) := box30243_9_gram8_leftRows.map Grid.ofRows
private theorem box30243_9_gram8_left_eq : splitChild? row30243Orientation.signs box30243_9_gram8_run0 0 0 3 4 (8895453143240) false = box30243_9_gram8_left := by decide +kernel

private def box30243_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram8_run0 0 0 3 4 (8895453143240) true).map Grid.toRows)
private def box30243_9_gram8_right : Option (Grid 12) := box30243_9_gram8_rightRows.map Grid.ofRows
private theorem box30243_9_gram8_right_eq : splitChild? row30243Orientation.signs box30243_9_gram8_run0 0 0 3 4 (8895453143240) true = box30243_9_gram8_right := by decide +kernel

private def box30243_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram8_left.bind (run row30243Orientation.signs 23 0x6520508380536543804360435062605264a840636543604364bab497a68484537453605365435043643154314031))).map Grid.toRows)
private def box30243_9_gram9_run0 : Option (Grid 12) := box30243_9_gram9_run0Rows.map Grid.ofRows
private theorem box30243_9_gram9_run0_eq : (box30243_9_gram8_left.bind (run row30243Orientation.signs 23 0x6520508380536543804360435062605264a840636543604364bab497a68484537453605365435043643154314031)) = box30243_9_gram9_run0 := by decide +kernel

private theorem box30243_9_gram9_run : box30243_9_gram8_left.bind (run row30243Orientation.signs 23 0x6520508380536543804360435062605264a840636543604364bab497a68484537453605365435043643154314031) = box30243_9_gram9_run0 :=
  box30243_9_gram9_run0_eq

def box30243_9_gram9 : Tree 12 := .close 23 0x6520508380536543804360435062605264a840636543604364bab497a68484537453605365435043643154314031
private theorem box30243_9_gram9_checked : box30243_9_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30243_9_gram9_run (by decide +kernel)

private def box30243_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram8_right.bind (run row30243Orientation.signs 32 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a8654391436152a681938186316431612064ba605365439143a68193818631643164ba61a89143a6819381863161a8b497a174a1548453745391435043938154314031))).map Grid.toRows)
private def box30243_9_gram10_run0 : Option (Grid 12) := box30243_9_gram10_run0Rows.map Grid.ofRows
private theorem box30243_9_gram10_run0_eq : (box30243_9_gram8_right.bind (run row30243Orientation.signs 32 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a8654391436152a681938186316431612064ba605365439143a68193818631643164ba61a89143a6819381863161a8b497a174a1548453745391435043938154314031)) = box30243_9_gram10_run0 := by decide +kernel

private def box30243_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram10_run0.bind (run row30243Orientation.signs 32 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a86543))).map Grid.toRows)
private def box30243_9_gram10_run32 : Option (Grid 12) := box30243_9_gram10_run32Rows.map Grid.ofRows
private theorem box30243_9_gram10_run32_eq : (box30243_9_gram10_run0.bind (run row30243Orientation.signs 32 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a86543)) = box30243_9_gram10_run32 := by decide +kernel

private def box30243_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram10_run32.bind (run row30243Orientation.signs 25 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981))).map Grid.toRows)
private def box30243_9_gram10_run64 : Option (Grid 12) := box30243_9_gram10_run64Rows.map Grid.ofRows
private theorem box30243_9_gram10_run64_eq : (box30243_9_gram10_run32.bind (run row30243Orientation.signs 25 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981)) = box30243_9_gram10_run64 := by decide +kernel

private theorem box30243_9_gram10_run : box30243_9_gram8_right.bind (run row30243Orientation.signs 89 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a8654391436152a681938186316431612064ba605365439143a68193818631643164ba61a89143a6819381863161a8b497a174a1548453745391435043938154314031) = box30243_9_gram10_run64 :=
  run_from_eq row30243Orientation.signs 32 57 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a8654391436152a681938186316431612064ba605365439143a68193818631643164ba61a89143a6819381863161a8b497a174a1548453745391435043938154314031 box30243_9_gram10_run0_eq (run_from_eq row30243Orientation.signs 32 25 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a86543 box30243_9_gram10_run32_eq (box30243_9_gram10_run64_eq))

def box30243_9_gram10 : Tree 12 := .close 89 0x6431612064baa6b9b4a9a9b660436052a981a68196318631612096ba64baa6b9a9b6a186654391436143604361526052a981a6819381963196baa6b964a8a9b6a18660536543914361436152a981a681968193819631863164ba61a8a186654391436152a68193818631643164ba61a8654391436152a681938186316431612064ba605365439143a68193818631643164ba61a89143a6819381863161a8b497a174a1548453745391435043938154314031
private theorem box30243_9_gram10_checked : box30243_9_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram10_run (by decide +kernel)

def box30243_9_gram8 : Tree 12 := .split 26 0x91439381914393819143938164ba9143a6819381a18491439381803121706430b49781759184a174845374537153543140316130 3 4 (8895453143240) box30243_9_gram9 box30243_9_gram10
private theorem box30243_9_gram8_checked : box30243_9_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram8_run box30243_9_gram8_left_eq box30243_9_gram8_right_eq box30243_9_gram9_checked box30243_9_gram10_checked

private def box30243_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram7_right.bind (run row30243Orientation.signs 30 0x76a4a6737653745374a15461a341653164316430613064ba61a8b497a18676858175a1848653845374538153715360535043a6816531543140316130))).map Grid.toRows)
private def box30243_9_gram11_run0 : Option (Grid 12) := box30243_9_gram11_run0Rows.map Grid.ofRows
private theorem box30243_9_gram11_run0_eq : (box30243_9_gram7_right.bind (run row30243Orientation.signs 30 0x76a4a6737653745374a15461a341653164316430613064ba61a8b497a18676858175a1848653845374538153715360535043a6816531543140316130)) = box30243_9_gram11_run0 := by decide +kernel

private theorem box30243_9_gram11_run : box30243_9_gram7_right.bind (run row30243Orientation.signs 30 0x76a4a6737653745374a15461a341653164316430613064ba61a8b497a18676858175a1848653845374538153715360535043a6816531543140316130) = box30243_9_gram11_run0 :=
  box30243_9_gram11_run0_eq

def box30243_9_gram11 : Tree 12 := .close 30 0x76a4a6737653745374a15461a341653164316430613064ba61a8b497a18676858175a1848653845374538153715360535043a6816531543140316130
private theorem box30243_9_gram11_checked : box30243_9_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram11_run (by decide +kernel)

def box30243_9_gram7 : Tree 12 := .split 0 0x0 1 3 (52622097513822) box30243_9_gram8 box30243_9_gram11
private theorem box30243_9_gram7_checked : box30243_9_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram7_run box30243_9_gram7_left_eq box30243_9_gram7_right_eq box30243_9_gram8_checked box30243_9_gram11_checked

private theorem box30243_9_gram12_run : box30243_9_gram6_right.bind (run row30243Orientation.signs 0 0x0) = box30243_9_gram6_right :=
  run_from_zero row30243Orientation.signs 0 box30243_9_gram6_right

private def box30243_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram6_right 0 0 1 3 (52622097513822) false).map Grid.toRows)
private def box30243_9_gram12_left : Option (Grid 12) := box30243_9_gram12_leftRows.map Grid.ofRows
private theorem box30243_9_gram12_left_eq : splitChild? row30243Orientation.signs box30243_9_gram6_right 0 0 1 3 (52622097513822) false = box30243_9_gram12_left := by decide +kernel

private def box30243_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram6_right 0 0 1 3 (52622097513822) true).map Grid.toRows)
private def box30243_9_gram12_right : Option (Grid 12) := box30243_9_gram12_rightRows.map Grid.ofRows
private theorem box30243_9_gram12_right_eq : splitChild? row30243Orientation.signs box30243_9_gram6_right 0 0 1 3 (52622097513822) true = box30243_9_gram12_right := by decide +kernel

private def box30243_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram12_left.bind (run row30243Orientation.signs 7 0x2170643081759184715340316130))).map Grid.toRows)
private def box30243_9_gram13_run0 : Option (Grid 12) := box30243_9_gram13_run0Rows.map Grid.ofRows
private theorem box30243_9_gram13_run0_eq : (box30243_9_gram12_left.bind (run row30243Orientation.signs 7 0x2170643081759184715340316130)) = box30243_9_gram13_run0 := by decide +kernel

private theorem box30243_9_gram13_run : box30243_9_gram12_left.bind (run row30243Orientation.signs 7 0x2170643081759184715340316130) = box30243_9_gram13_run0 :=
  box30243_9_gram13_run0_eq

private def box30243_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram13_run0 0 0 3 4 (45002142064076) false).map Grid.toRows)
private def box30243_9_gram13_left : Option (Grid 12) := box30243_9_gram13_leftRows.map Grid.ofRows
private theorem box30243_9_gram13_left_eq : splitChild? row30243Orientation.signs box30243_9_gram13_run0 0 0 3 4 (45002142064076) false = box30243_9_gram13_left := by decide +kernel

private def box30243_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram13_run0 0 0 3 4 (45002142064076) true).map Grid.toRows)
private def box30243_9_gram13_right : Option (Grid 12) := box30243_9_gram13_rightRows.map Grid.ofRows
private theorem box30243_9_gram13_right_eq : splitChild? row30243Orientation.signs box30243_9_gram13_run0 0 0 3 4 (45002142064076) true = box30243_9_gram13_right := by decide +kernel

private def box30243_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram13_left.bind (run row30243Orientation.signs 32 0x64b9a354a573914393819631a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a573914393819143938161a8a3549143a6819381a341b497a574a174a15474536053504154314031))).map Grid.toRows)
private def box30243_9_gram14_run0 : Option (Grid 12) := box30243_9_gram14_run0Rows.map Grid.ofRows
private theorem box30243_9_gram14_run0_eq : (box30243_9_gram13_left.bind (run row30243Orientation.signs 32 0x64b9a354a573914393819631a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a573914393819143938161a8a3549143a6819381a341b497a574a174a15474536053504154314031)) = box30243_9_gram14_run0 := by decide +kernel

private def box30243_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram14_run0.bind (run row30243Orientation.signs 15 0x64b9a354a573914393819631a354a57391439381a354a57391439381a354))).map Grid.toRows)
private def box30243_9_gram14_run32 : Option (Grid 12) := box30243_9_gram14_run32Rows.map Grid.ofRows
private theorem box30243_9_gram14_run32_eq : (box30243_9_gram14_run0.bind (run row30243Orientation.signs 15 0x64b9a354a573914393819631a354a57391439381a354a57391439381a354)) = box30243_9_gram14_run32 := by decide +kernel

private theorem box30243_9_gram14_run : box30243_9_gram13_left.bind (run row30243Orientation.signs 47 0x64b9a354a573914393819631a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a573914393819143938161a8a3549143a6819381a341b497a574a174a15474536053504154314031) = box30243_9_gram14_run32 :=
  run_from_eq row30243Orientation.signs 32 15 0x64b9a354a573914393819631a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a573914393819143938161a8a3549143a6819381a341b497a574a174a15474536053504154314031 box30243_9_gram14_run0_eq (box30243_9_gram14_run32_eq)

private def box30243_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram14_run32 0 0 1 3 (37969752187868) false).map Grid.toRows)
private def box30243_9_gram14_left : Option (Grid 12) := box30243_9_gram14_leftRows.map Grid.ofRows
private theorem box30243_9_gram14_left_eq : splitChild? row30243Orientation.signs box30243_9_gram14_run32 0 0 1 3 (37969752187868) false = box30243_9_gram14_left := by decide +kernel

private def box30243_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram14_run32 0 0 1 3 (37969752187868) true).map Grid.toRows)
private def box30243_9_gram14_right : Option (Grid 12) := box30243_9_gram14_rightRows.map Grid.ofRows
private theorem box30243_9_gram14_right_eq : splitChild? row30243Orientation.signs box30243_9_gram14_run32 0 0 1 3 (37969752187868) true = box30243_9_gram14_right := by decide +kernel

private def box30243_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram14_left.bind (run row30243Orientation.signs 28 0xa6b9a9b6a9739781a6819381a34196318631a6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130))).map Grid.toRows)
private def box30243_9_gram15_run0 : Option (Grid 12) := box30243_9_gram15_run0Rows.map Grid.ofRows
private theorem box30243_9_gram15_run0_eq : (box30243_9_gram14_left.bind (run row30243Orientation.signs 28 0xa6b9a9b6a9739781a6819381a34196318631a6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130)) = box30243_9_gram15_run0 := by decide +kernel

private theorem box30243_9_gram15_run : box30243_9_gram14_left.bind (run row30243Orientation.signs 28 0xa6b9a9b6a9739781a6819381a34196318631a6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130) = box30243_9_gram15_run0 :=
  box30243_9_gram15_run0_eq

def box30243_9_gram15 : Tree 12 := .close 28 0xa6b9a9b6a9739781a6819381a34196318631a6b961a8a9b68175a174a354a154a973a573745371539143a6819381a3419631863154316130
private theorem box30243_9_gram15_checked : box30243_9_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30243_9_gram15_run (by decide +kernel)

private def box30243_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram14_right.bind (run row30243Orientation.signs 26 0xa097a9b6a0869785a074a054a6739673a063706376537453764395436043938190816081a3416531643154319031803140316130))).map Grid.toRows)
private def box30243_9_gram16_run0 : Option (Grid 12) := box30243_9_gram16_run0Rows.map Grid.ofRows
private theorem box30243_9_gram16_run0_eq : (box30243_9_gram14_right.bind (run row30243Orientation.signs 26 0xa097a9b6a0869785a074a054a6739673a063706376537453764395436043938190816081a3416531643154319031803140316130)) = box30243_9_gram16_run0 := by decide +kernel

private theorem box30243_9_gram16_run : box30243_9_gram14_right.bind (run row30243Orientation.signs 26 0xa097a9b6a0869785a074a054a6739673a063706376537453764395436043938190816081a3416531643154319031803140316130) = box30243_9_gram16_run0 :=
  box30243_9_gram16_run0_eq

def box30243_9_gram16 : Tree 12 := .close 26 0xa097a9b6a0869785a074a054a6739673a063706376537453764395436043938190816081a3416531643154319031803140316130
private theorem box30243_9_gram16_checked : box30243_9_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram16_run (by decide +kernel)

def box30243_9_gram14 : Tree 12 := .split 47 0x64b9a354a573914393819631a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a57391439381a354a573914393819143938161a8a3549143a6819381a341b497a574a174a15474536053504154314031 1 3 (37969752187868) box30243_9_gram15 box30243_9_gram16
private theorem box30243_9_gram14_checked : box30243_9_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram14_run box30243_9_gram14_left_eq box30243_9_gram14_right_eq box30243_9_gram15_checked box30243_9_gram16_checked

private def box30243_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram13_right.bind (run row30243Orientation.signs 18 0x9143a9819381914393819143938191439381a354a574a174745360539143504393815431))).map Grid.toRows)
private def box30243_9_gram17_run0 : Option (Grid 12) := box30243_9_gram17_run0Rows.map Grid.ofRows
private theorem box30243_9_gram17_run0_eq : (box30243_9_gram13_right.bind (run row30243Orientation.signs 18 0x9143a9819381914393819143938191439381a354a574a174745360539143504393815431)) = box30243_9_gram17_run0 := by decide +kernel

private theorem box30243_9_gram17_run : box30243_9_gram13_right.bind (run row30243Orientation.signs 18 0x9143a9819381914393819143938191439381a354a574a174745360539143504393815431) = box30243_9_gram17_run0 :=
  box30243_9_gram17_run0_eq

private def box30243_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram17_run0 0 0 1 3 (37969752187868) false).map Grid.toRows)
private def box30243_9_gram17_left : Option (Grid 12) := box30243_9_gram17_leftRows.map Grid.ofRows
private theorem box30243_9_gram17_left_eq : splitChild? row30243Orientation.signs box30243_9_gram17_run0 0 0 1 3 (37969752187868) false = box30243_9_gram17_left := by decide +kernel

private def box30243_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram17_run0 0 0 1 3 (37969752187868) true).map Grid.toRows)
private def box30243_9_gram17_right : Option (Grid 12) := box30243_9_gram17_rightRows.map Grid.ofRows
private theorem box30243_9_gram17_right_eq : splitChild? row30243Orientation.signs box30243_9_gram17_run0 0 0 1 3 (37969752187868) true = box30243_9_gram17_right := by decide +kernel

private def box30243_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram17_left.bind (run row30243Orientation.signs 32 0x956395436543654293816431427096ba64baa6b9a9b6a9747093a97391439781a6819381963186314210b4a861a88175a174845374537153654391439043a68193815431903140316130))).map Grid.toRows)
private def box30243_9_gram18_run0 : Option (Grid 12) := box30243_9_gram18_run0Rows.map Grid.ofRows
private theorem box30243_9_gram18_run0_eq : (box30243_9_gram17_left.bind (run row30243Orientation.signs 32 0x956395436543654293816431427096ba64baa6b9a9b6a9747093a97391439781a6819381963186314210b4a861a88175a174845374537153654391439043a68193815431903140316130)) = box30243_9_gram18_run0 := by decide +kernel

private def box30243_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram18_run0.bind (run row30243Orientation.signs 5 0x95639543654365429381))).map Grid.toRows)
private def box30243_9_gram18_run32 : Option (Grid 12) := box30243_9_gram18_run32Rows.map Grid.ofRows
private theorem box30243_9_gram18_run32_eq : (box30243_9_gram18_run0.bind (run row30243Orientation.signs 5 0x95639543654365429381)) = box30243_9_gram18_run32 := by decide +kernel

private theorem box30243_9_gram18_run : box30243_9_gram17_left.bind (run row30243Orientation.signs 37 0x956395436543654293816431427096ba64baa6b9a9b6a9747093a97391439781a6819381963186314210b4a861a88175a174845374537153654391439043a68193815431903140316130) = box30243_9_gram18_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x956395436543654293816431427096ba64baa6b9a9b6a9747093a97391439781a6819381963186314210b4a861a88175a174845374537153654391439043a68193815431903140316130 box30243_9_gram18_run0_eq (box30243_9_gram18_run32_eq)

def box30243_9_gram18 : Tree 12 := .close 37 0x956395436543654293816431427096ba64baa6b9a9b6a9747093a97391439781a6819381963186314210b4a861a88175a174845374537153654391439043a68193815431903140316130
private theorem box30243_9_gram18_checked : box30243_9_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box30243_9_gram18_run (by decide +kernel)

private def box30243_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram17_right.bind (run row30243Orientation.signs 12 0x64baa6b9b4a9a9b6a6739673765376819381653164316130))).map Grid.toRows)
private def box30243_9_gram19_run0 : Option (Grid 12) := box30243_9_gram19_run0Rows.map Grid.ofRows
private theorem box30243_9_gram19_run0_eq : (box30243_9_gram17_right.bind (run row30243Orientation.signs 12 0x64baa6b9b4a9a9b6a6739673765376819381653164316130)) = box30243_9_gram19_run0 := by decide +kernel

private theorem box30243_9_gram19_run : box30243_9_gram17_right.bind (run row30243Orientation.signs 12 0x64baa6b9b4a9a9b6a6739673765376819381653164316130) = box30243_9_gram19_run0 :=
  box30243_9_gram19_run0_eq

def box30243_9_gram19 : Tree 12 := .close 12 0x64baa6b9b4a9a9b6a6739673765376819381653164316130
private theorem box30243_9_gram19_checked : box30243_9_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram19_run (by decide +kernel)

def box30243_9_gram17 : Tree 12 := .split 18 0x9143a9819381914393819143938191439381a354a574a174745360539143504393815431 1 3 (37969752187868) box30243_9_gram18 box30243_9_gram19
private theorem box30243_9_gram17_checked : box30243_9_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box30243_9_gram17_run box30243_9_gram17_left_eq box30243_9_gram17_right_eq box30243_9_gram18_checked box30243_9_gram19_checked

def box30243_9_gram13 : Tree 12 := .split 7 0x2170643081759184715340316130 3 4 (45002142064076) box30243_9_gram14 box30243_9_gram17
private theorem box30243_9_gram13_checked : box30243_9_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram13_run box30243_9_gram13_left_eq box30243_9_gram13_right_eq box30243_9_gram14_checked box30243_9_gram17_checked

private def box30243_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram12_right.bind (run row30243Orientation.signs 32 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130a186a08686737063765390436052a68176819381a0819081608165318031503164306130b497a18681759184845374537153615360535043a041543140316130))).map Grid.toRows)
private def box30243_9_gram20_run0 : Option (Grid 12) := box30243_9_gram20_run0Rows.map Grid.ofRows
private theorem box30243_9_gram20_run0_eq : (box30243_9_gram12_right.bind (run row30243Orientation.signs 32 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130a186a08686737063765390436052a68176819381a0819081608165318031503164306130b497a18681759184845374537153615360535043a041543140316130)) = box30243_9_gram20_run0 := by decide +kernel

private def box30243_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram20_run0.bind (run row30243Orientation.signs 32 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130))).map Grid.toRows)
private def box30243_9_gram20_run32 : Option (Grid 12) := box30243_9_gram20_run32Rows.map Grid.ofRows
private theorem box30243_9_gram20_run32_eq : (box30243_9_gram20_run0.bind (run row30243Orientation.signs 32 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130)) = box30243_9_gram20_run32 := by decide +kernel

private def box30243_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram20_run32.bind (run row30243Orientation.signs 8 0x86b99681b861b1a491a4a17474535461))).map Grid.toRows)
private def box30243_9_gram20_run64 : Option (Grid 12) := box30243_9_gram20_run64Rows.map Grid.ofRows
private theorem box30243_9_gram20_run64_eq : (box30243_9_gram20_run32.bind (run row30243Orientation.signs 8 0x86b99681b861b1a491a4a17474535461)) = box30243_9_gram20_run64 := by decide +kernel

private theorem box30243_9_gram20_run : box30243_9_gram12_right.bind (run row30243Orientation.signs 72 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130a186a08686737063765390436052a68176819381a0819081608165318031503164306130b497a18681759184845374537153615360535043a041543140316130) = box30243_9_gram20_run64 :=
  run_from_eq row30243Orientation.signs 32 40 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130a186a08686737063765390436052a68176819381a0819081608165318031503164306130b497a18681759184845374537153615360535043a041543140316130 box30243_9_gram20_run0_eq (run_from_eq row30243Orientation.signs 32 8 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130 box30243_9_gram20_run32_eq (box30243_9_gram20_run64_eq))

def box30243_9_gram20 : Tree 12 := .close 72 0x86b99681b861b1a491a4a1747453546174a0a97064bab476a673904390729381a081a34174a0927064bab7a69286a0867285826591a4a174a67386737653a081a34165316431603174a0a97082706130a186a08686737063765390436052a68176819381a0819081608165318031503164306130b497a18681759184845374537153615360535043a041543140316130
private theorem box30243_9_gram20_checked : box30243_9_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram20_run (by decide +kernel)

def box30243_9_gram12 : Tree 12 := .split 0 0x0 1 3 (52622097513822) box30243_9_gram13 box30243_9_gram20
private theorem box30243_9_gram12_checked : box30243_9_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_9_gram12_run box30243_9_gram12_left_eq box30243_9_gram12_right_eq box30243_9_gram13_checked box30243_9_gram20_checked

def box30243_9_gram6 : Tree 12 := .split 1 0x7183 3 4 (26948797603658) box30243_9_gram7 box30243_9_gram12
private theorem box30243_9_gram6_checked : box30243_9_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram6_run box30243_9_gram6_left_eq box30243_9_gram6_right_eq box30243_9_gram7_checked box30243_9_gram12_checked

private def box30243_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram5_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_9_gram21_run0 : Option (Grid 12) := box30243_9_gram21_run0Rows.map Grid.ofRows
private theorem box30243_9_gram21_run0_eq : (box30243_9_gram5_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_9_gram21_run0 := by decide +kernel

private theorem box30243_9_gram21_run : box30243_9_gram5_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_9_gram21_run0 :=
  box30243_9_gram21_run0_eq

def box30243_9_gram21 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_9_gram21_checked : box30243_9_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram21_run (by decide +kernel)

def box30243_9_gram5 : Tree 12 := .split 0 0x0 1 3 (81926788165730) box30243_9_gram6 box30243_9_gram21
private theorem box30243_9_gram5_checked : box30243_9_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_9_gram5_run box30243_9_gram5_left_eq box30243_9_gram5_right_eq box30243_9_gram6_checked box30243_9_gram21_checked

def box30243_9_gram1 : Tree 12 := .split 0 0x0 3 4 (-9157891317178) box30243_9_gram2 box30243_9_gram5
theorem box30243_9_gram1_checked : box30243_9_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram1_run box30243_9_gram1_left_eq box30243_9_gram1_right_eq box30243_9_gram2_checked box30243_9_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
