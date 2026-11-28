module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram701_right.bind (run row36647Orientation.signs 8 0x215050419154405195415041a45140515041))).map Grid.toRows)
private def box36647_10_gram747_run0 : Option (Grid 11) := box36647_10_gram747_run0Rows.map Grid.ofRows
private theorem box36647_10_gram747_run0_eq : (box36647_10_gram701_right.bind (run row36647Orientation.signs 8 0x215050419154405195415041a45140515041)) = box36647_10_gram747_run0 := by decide +kernel

private def box36647_10_gram747_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram747_run0.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36647_10_gram747_run8 : Option (Grid 11) := box36647_10_gram747_run8Rows.map Grid.ofRows
private theorem box36647_10_gram747_run8_eq : (box36647_10_gram747_run0.bind (run row36647Orientation.signs 1 0x2150)) = box36647_10_gram747_run8 := by decide +kernel

private theorem box36647_10_gram747_run : box36647_10_gram701_right.bind (run row36647Orientation.signs 9 0x215050419154405195415041a45140515041) = box36647_10_gram747_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x215050419154405195415041a45140515041 box36647_10_gram747_run0_eq (box36647_10_gram747_run8_eq)

private def box36647_10_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram747_run8 0 0 4 6 (-148844954453674) false).map Grid.toRows)
private def box36647_10_gram747_left : Option (Grid 11) := box36647_10_gram747_leftRows.map Grid.ofRows
private theorem box36647_10_gram747_left_eq : splitChild? row36647Orientation.signs box36647_10_gram747_run8 0 0 4 6 (-148844954453674) false = box36647_10_gram747_left := by decide +kernel

private def box36647_10_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram747_run8 0 0 4 6 (-148844954453674) true).map Grid.toRows)
private def box36647_10_gram747_right : Option (Grid 11) := box36647_10_gram747_rightRows.map Grid.ofRows
private theorem box36647_10_gram747_right_eq : splitChild? row36647Orientation.signs box36647_10_gram747_run8 0 0 4 6 (-148844954453674) true = box36647_10_gram747_right := by decide +kernel

private def box36647_10_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram747_left.bind (run row36647Orientation.signs 2 0xa4968654))).map Grid.toRows)
private def box36647_10_gram748_run0 : Option (Grid 11) := box36647_10_gram748_run0Rows.map Grid.ofRows
private theorem box36647_10_gram748_run0_eq : (box36647_10_gram747_left.bind (run row36647Orientation.signs 2 0xa4968654)) = box36647_10_gram748_run0 := by decide +kernel

private theorem box36647_10_gram748_run : box36647_10_gram747_left.bind (run row36647Orientation.signs 2 0xa4968654) = box36647_10_gram748_run0 :=
  box36647_10_gram748_run0_eq

private def box36647_10_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram748_run0 0 0 5 6 (140577262553641) false).map Grid.toRows)
private def box36647_10_gram748_left : Option (Grid 11) := box36647_10_gram748_leftRows.map Grid.ofRows
private theorem box36647_10_gram748_left_eq : splitChild? row36647Orientation.signs box36647_10_gram748_run0 0 0 5 6 (140577262553641) false = box36647_10_gram748_left := by decide +kernel

private def box36647_10_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram748_run0 0 0 5 6 (140577262553641) true).map Grid.toRows)
private def box36647_10_gram748_right : Option (Grid 11) := box36647_10_gram748_rightRows.map Grid.ofRows
private theorem box36647_10_gram748_right_eq : splitChild? row36647Orientation.signs box36647_10_gram748_run0 0 0 5 6 (140577262553641) true = box36647_10_gram748_right := by decide +kernel

private def box36647_10_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram748_left.bind (run row36647Orientation.signs 3 0x82a67465a265))).map Grid.toRows)
private def box36647_10_gram749_run0 : Option (Grid 11) := box36647_10_gram749_run0Rows.map Grid.ofRows
private theorem box36647_10_gram749_run0_eq : (box36647_10_gram748_left.bind (run row36647Orientation.signs 3 0x82a67465a265)) = box36647_10_gram749_run0 := by decide +kernel

private theorem box36647_10_gram749_run : box36647_10_gram748_left.bind (run row36647Orientation.signs 3 0x82a67465a265) = box36647_10_gram749_run0 :=
  box36647_10_gram749_run0_eq

private def box36647_10_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram749_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram749_left : Option (Grid 11) := box36647_10_gram749_leftRows.map Grid.ofRows
private theorem box36647_10_gram749_left_eq : splitChild? row36647Orientation.signs box36647_10_gram749_run0 0 0 4 5 (173895602054986) false = box36647_10_gram749_left := by decide +kernel

private def box36647_10_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram749_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram749_right : Option (Grid 11) := box36647_10_gram749_rightRows.map Grid.ofRows
private theorem box36647_10_gram749_right_eq : splitChild? row36647Orientation.signs box36647_10_gram749_run0 0 0 4 5 (173895602054986) true = box36647_10_gram749_right := by decide +kernel

private theorem box36647_10_gram750_run : box36647_10_gram749_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram749_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram749_left

private def box36647_10_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram749_left 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram750_left : Option (Grid 11) := box36647_10_gram750_leftRows.map Grid.ofRows
private theorem box36647_10_gram750_left_eq : splitChild? row36647Orientation.signs box36647_10_gram749_left 0 0 4 6 (-173895602054987) false = box36647_10_gram750_left := by decide +kernel

private def box36647_10_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram749_left 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram750_right : Option (Grid 11) := box36647_10_gram750_rightRows.map Grid.ofRows
private theorem box36647_10_gram750_right_eq : splitChild? row36647Orientation.signs box36647_10_gram749_left 0 0 4 6 (-173895602054987) true = box36647_10_gram750_right := by decide +kernel

private def box36647_10_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram750_left.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_10_gram751_run0 : Option (Grid 11) := box36647_10_gram751_run0Rows.map Grid.ofRows
private theorem box36647_10_gram751_run0_eq : (box36647_10_gram750_left.bind (run row36647Orientation.signs 1 0x6054)) = box36647_10_gram751_run0 := by decide +kernel

private theorem box36647_10_gram751_run : box36647_10_gram750_left.bind (run row36647Orientation.signs 1 0x6054) = box36647_10_gram751_run0 :=
  box36647_10_gram751_run0_eq

def box36647_10_gram751 : Tree 11 := .close 1 0x6054
private theorem box36647_10_gram751_checked : box36647_10_gram751.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram750_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram751_run (by decide +kernel)

private def box36647_10_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram750_right.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154615281a921a9749691a47694a9649864))).map Grid.toRows)
private def box36647_10_gram752_run0 : Option (Grid 11) := box36647_10_gram752_run0Rows.map Grid.ofRows
private theorem box36647_10_gram752_run0_eq : (box36647_10_gram750_right.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154615281a921a9749691a47694a9649864)) = box36647_10_gram752_run0 := by decide +kernel

private def box36647_10_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run0.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154))).map Grid.toRows)
private def box36647_10_gram752_run8 : Option (Grid 11) := box36647_10_gram752_run8Rows.map Grid.ofRows
private theorem box36647_10_gram752_run8_eq : (box36647_10_gram752_run0.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154)) = box36647_10_gram752_run8 := by decide +kernel

private def box36647_10_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run8.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a4757694618491647154))).map Grid.toRows)
private def box36647_10_gram752_run16 : Option (Grid 11) := box36647_10_gram752_run16Rows.map Grid.ofRows
private theorem box36647_10_gram752_run16_eq : (box36647_10_gram752_run8.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a4757694618491647154)) = box36647_10_gram752_run16 := by decide +kernel

private def box36647_10_gram752_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run16.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9))).map Grid.toRows)
private def box36647_10_gram752_run24 : Option (Grid 11) := box36647_10_gram752_run24Rows.map Grid.ofRows
private theorem box36647_10_gram752_run24_eq : (box36647_10_gram752_run16.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9)) = box36647_10_gram752_run24 := by decide +kernel

private def box36647_10_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run24.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184))).map Grid.toRows)
private def box36647_10_gram752_run32 : Option (Grid 11) := box36647_10_gram752_run32Rows.map Grid.ofRows
private theorem box36647_10_gram752_run32_eq : (box36647_10_gram752_run24.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184)) = box36647_10_gram752_run32 := by decide +kernel

private def box36647_10_gram752_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run32.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a96142514051))).map Grid.toRows)
private def box36647_10_gram752_run40 : Option (Grid 11) := box36647_10_gram752_run40Rows.map Grid.ofRows
private theorem box36647_10_gram752_run40_eq : (box36647_10_gram752_run32.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a96142514051)) = box36647_10_gram752_run40 := by decide +kernel

private def box36647_10_gram752_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run40.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382))).map Grid.toRows)
private def box36647_10_gram752_run48 : Option (Grid 11) := box36647_10_gram752_run48Rows.map Grid.ofRows
private theorem box36647_10_gram752_run48_eq : (box36647_10_gram752_run40.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382)) = box36647_10_gram752_run48 := by decide +kernel

private def box36647_10_gram752_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run48.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a9))).map Grid.toRows)
private def box36647_10_gram752_run56 : Option (Grid 11) := box36647_10_gram752_run56Rows.map Grid.ofRows
private theorem box36647_10_gram752_run56_eq : (box36647_10_gram752_run48.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a9)) = box36647_10_gram752_run56 := by decide +kernel

private def box36647_10_gram752_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run56.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342))).map Grid.toRows)
private def box36647_10_gram752_run64 : Option (Grid 11) := box36647_10_gram752_run64Rows.map Grid.ofRows
private theorem box36647_10_gram752_run64_eq : (box36647_10_gram752_run56.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342)) = box36647_10_gram752_run64 := by decide +kernel

private def box36647_10_gram752_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run64.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a8749642969276))).map Grid.toRows)
private def box36647_10_gram752_run72 : Option (Grid 11) := box36647_10_gram752_run72Rows.map Grid.ofRows
private theorem box36647_10_gram752_run72_eq : (box36647_10_gram752_run64.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a8749642969276)) = box36647_10_gram752_run72 := by decide +kernel

private def box36647_10_gram752_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run72.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691))).map Grid.toRows)
private def box36647_10_gram752_run80 : Option (Grid 11) := box36647_10_gram752_run80Rows.map Grid.ofRows
private theorem box36647_10_gram752_run80_eq : (box36647_10_gram752_run72.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691)) = box36647_10_gram752_run80 := by decide +kernel

private def box36647_10_gram752_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run80.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a63176))).map Grid.toRows)
private def box36647_10_gram752_run88 : Option (Grid 11) := box36647_10_gram752_run88Rows.map Grid.ofRows
private theorem box36647_10_gram752_run88_eq : (box36647_10_gram752_run80.bind (run row36647Orientation.signs 8 0x74967694748287327632321021a963a882a63176)) = box36647_10_gram752_run88 := by decide +kernel

private def box36647_10_gram752_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram752_run88.bind (run row36647Orientation.signs 2 0x74967694))).map Grid.toRows)
private def box36647_10_gram752_run96 : Option (Grid 11) := box36647_10_gram752_run96Rows.map Grid.ofRows
private theorem box36647_10_gram752_run96_eq : (box36647_10_gram752_run88.bind (run row36647Orientation.signs 2 0x74967694)) = box36647_10_gram752_run96 := by decide +kernel

private theorem box36647_10_gram752_run : box36647_10_gram750_right.bind (run row36647Orientation.signs 98 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154615281a921a9749691a47694a9649864) = box36647_10_gram752_run96 :=
  run_from_eq row36647Orientation.signs 8 90 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154615281a921a9749691a47694a9649864 box36647_10_gram752_run0_eq (run_from_eq row36647Orientation.signs 8 82 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154 box36647_10_gram752_run8_eq (run_from_eq row36647Orientation.signs 8 74 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a4757694618491647154 box36647_10_gram752_run16_eq (run_from_eq row36647Orientation.signs 8 66 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9 box36647_10_gram752_run24_eq (run_from_eq row36647Orientation.signs 8 58 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184 box36647_10_gram752_run32_eq (run_from_eq row36647Orientation.signs 8 50 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a96142514051 box36647_10_gram752_run40_eq (run_from_eq row36647Orientation.signs 8 42 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382 box36647_10_gram752_run48_eq (run_from_eq row36647Orientation.signs 8 34 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a9 box36647_10_gram752_run56_eq (run_from_eq row36647Orientation.signs 8 26 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342 box36647_10_gram752_run64_eq (run_from_eq row36647Orientation.signs 8 18 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a8749642969276 box36647_10_gram752_run72_eq (run_from_eq row36647Orientation.signs 8 10 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691 box36647_10_gram752_run80_eq (run_from_eq row36647Orientation.signs 8 2 0x74967694748287327632321021a963a882a63176 box36647_10_gram752_run88_eq (box36647_10_gram752_run96_eq))))))))))))

def box36647_10_gram752 : Tree 11 := .close 98 0x74967694748287327632321021a963a882a6317672a57154a24343826372a342a7917691a9613240312021a963a874964296927672a5a47592a491a4825471544382a342a7917691a961425140515041324021a974964296a47592a491a4825471544382437261525042a7917691a9614251405121a974964296a47592a491a476946184825471545042a791a961425181a921a9749642969276a475769461849164715492a1a791a96181a67496769461847154615281a921a9749691a47694a9649864
private theorem box36647_10_gram752_checked : box36647_10_gram752.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram750_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram752_run (by decide +kernel)

def box36647_10_gram750 : Tree 11 := .split 0 0x0 4 6 (-173895602054987) box36647_10_gram751 box36647_10_gram752
private theorem box36647_10_gram750_checked : box36647_10_gram750.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram749_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram750_run box36647_10_gram750_left_eq box36647_10_gram750_right_eq box36647_10_gram751_checked box36647_10_gram752_checked

private def box36647_10_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram749_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_10_gram753_run0 : Option (Grid 11) := box36647_10_gram753_run0Rows.map Grid.ofRows
private theorem box36647_10_gram753_run0_eq : (box36647_10_gram749_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_10_gram753_run0 := by decide +kernel

private theorem box36647_10_gram753_run : box36647_10_gram749_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_10_gram753_run0 :=
  box36647_10_gram753_run0_eq

def box36647_10_gram753 : Tree 11 := .close 1 0x6054
private theorem box36647_10_gram753_checked : box36647_10_gram753.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram749_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram753_run (by decide +kernel)

def box36647_10_gram749 : Tree 11 := .split 3 0x82a67465a265 4 5 (173895602054986) box36647_10_gram750 box36647_10_gram753
private theorem box36647_10_gram749_checked : box36647_10_gram749.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram748_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram749_run box36647_10_gram749_left_eq box36647_10_gram749_right_eq box36647_10_gram750_checked box36647_10_gram753_checked

private def box36647_10_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram748_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_10_gram754_run0 : Option (Grid 11) := box36647_10_gram754_run0Rows.map Grid.ofRows
private theorem box36647_10_gram754_run0_eq : (box36647_10_gram748_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_10_gram754_run0 := by decide +kernel

private theorem box36647_10_gram754_run : box36647_10_gram748_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_10_gram754_run0 :=
  box36647_10_gram754_run0_eq

def box36647_10_gram754 : Tree 11 := .close 1 0x6054
private theorem box36647_10_gram754_checked : box36647_10_gram754.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram748_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram754_run (by decide +kernel)

def box36647_10_gram748 : Tree 11 := .split 2 0xa4968654 5 6 (140577262553641) box36647_10_gram749 box36647_10_gram754
private theorem box36647_10_gram748_checked : box36647_10_gram748.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram747_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram748_run box36647_10_gram748_left_eq box36647_10_gram748_right_eq box36647_10_gram749_checked box36647_10_gram754_checked

private def box36647_10_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram747_right.bind (run row36647Orientation.signs 2 0xa9649864))).map Grid.toRows)
private def box36647_10_gram755_run0 : Option (Grid 11) := box36647_10_gram755_run0Rows.map Grid.ofRows
private theorem box36647_10_gram755_run0_eq : (box36647_10_gram747_right.bind (run row36647Orientation.signs 2 0xa9649864)) = box36647_10_gram755_run0 := by decide +kernel

private theorem box36647_10_gram755_run : box36647_10_gram747_right.bind (run row36647Orientation.signs 2 0xa9649864) = box36647_10_gram755_run0 :=
  box36647_10_gram755_run0_eq

private def box36647_10_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram755_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
private def box36647_10_gram755_left : Option (Grid 11) := box36647_10_gram755_leftRows.map Grid.ofRows
private theorem box36647_10_gram755_left_eq : splitChild? row36647Orientation.signs box36647_10_gram755_run0 0 0 5 6 (148844954453673) false = box36647_10_gram755_left := by decide +kernel

private def box36647_10_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram755_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
private def box36647_10_gram755_right : Option (Grid 11) := box36647_10_gram755_rightRows.map Grid.ofRows
private theorem box36647_10_gram755_right_eq : splitChild? row36647Orientation.signs box36647_10_gram755_run0 0 0 5 6 (148844954453673) true = box36647_10_gram755_right := by decide +kernel

private def box36647_10_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram755_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_10_gram756_run0 : Option (Grid 11) := box36647_10_gram756_run0Rows.map Grid.ofRows
private theorem box36647_10_gram756_run0_eq : (box36647_10_gram755_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_10_gram756_run0 := by decide +kernel

private theorem box36647_10_gram756_run : box36647_10_gram755_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_10_gram756_run0 :=
  box36647_10_gram756_run0_eq

private def box36647_10_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram756_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram756_left : Option (Grid 11) := box36647_10_gram756_leftRows.map Grid.ofRows
private theorem box36647_10_gram756_left_eq : splitChild? row36647Orientation.signs box36647_10_gram756_run0 0 0 4 5 (173895602054986) false = box36647_10_gram756_left := by decide +kernel

private def box36647_10_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram756_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram756_right : Option (Grid 11) := box36647_10_gram756_rightRows.map Grid.ofRows
private theorem box36647_10_gram756_right_eq : splitChild? row36647Orientation.signs box36647_10_gram756_run0 0 0 4 5 (173895602054986) true = box36647_10_gram756_right := by decide +kernel

private def box36647_10_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram756_left.bind (run row36647Orientation.signs 8 0xa961425181a921a9429691a46194615292a1a96121a991a461946152a96121a991a46194a96191a461949154))).map Grid.toRows)
private def box36647_10_gram757_run0 : Option (Grid 11) := box36647_10_gram757_run0Rows.map Grid.ofRows
private theorem box36647_10_gram757_run0_eq : (box36647_10_gram756_left.bind (run row36647Orientation.signs 8 0xa961425181a921a9429691a46194615292a1a96121a991a461946152a96121a991a46194a96191a461949154)) = box36647_10_gram757_run0 := by decide +kernel

private def box36647_10_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram757_run0.bind (run row36647Orientation.signs 8 0xa961425181a921a9429691a46194615292a1a96121a991a461946152))).map Grid.toRows)
private def box36647_10_gram757_run8 : Option (Grid 11) := box36647_10_gram757_run8Rows.map Grid.ofRows
private theorem box36647_10_gram757_run8_eq : (box36647_10_gram757_run0.bind (run row36647Orientation.signs 8 0xa961425181a921a9429691a46194615292a1a96121a991a461946152)) = box36647_10_gram757_run8 := by decide +kernel

private def box36647_10_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram757_run8.bind (run row36647Orientation.signs 6 0xa961425181a921a9429691a4))).map Grid.toRows)
private def box36647_10_gram757_run16 : Option (Grid 11) := box36647_10_gram757_run16Rows.map Grid.ofRows
private theorem box36647_10_gram757_run16_eq : (box36647_10_gram757_run8.bind (run row36647Orientation.signs 6 0xa961425181a921a9429691a4)) = box36647_10_gram757_run16 := by decide +kernel

private theorem box36647_10_gram757_run : box36647_10_gram756_left.bind (run row36647Orientation.signs 22 0xa961425181a921a9429691a46194615292a1a96121a991a461946152a96121a991a46194a96191a461949154) = box36647_10_gram757_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0xa961425181a921a9429691a46194615292a1a96121a991a461946152a96121a991a46194a96191a461949154 box36647_10_gram757_run0_eq (run_from_eq row36647Orientation.signs 8 6 0xa961425181a921a9429691a46194615292a1a96121a991a461946152 box36647_10_gram757_run8_eq (box36647_10_gram757_run16_eq))

private def box36647_10_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram757_run16 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram757_left : Option (Grid 11) := box36647_10_gram757_leftRows.map Grid.ofRows
private theorem box36647_10_gram757_left_eq : splitChild? row36647Orientation.signs box36647_10_gram757_run16 0 0 4 6 (-123794306852361) false = box36647_10_gram757_left := by decide +kernel

private def box36647_10_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram757_run16 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram757_right : Option (Grid 11) := box36647_10_gram757_rightRows.map Grid.ofRows
private theorem box36647_10_gram757_right_eq : splitChild? row36647Orientation.signs box36647_10_gram757_run16 0 0 4 6 (-123794306852361) true = box36647_10_gram757_right := by decide +kernel

private def box36647_10_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram757_left.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1a96181a921a974656184986491648654))).map Grid.toRows)
private def box36647_10_gram758_run0 : Option (Grid 11) := box36647_10_gram758_run0Rows.map Grid.ofRows
private theorem box36647_10_gram758_run0_eq : (box36647_10_gram757_left.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1a96181a921a974656184986491648654)) = box36647_10_gram758_run0 := by decide +kernel

private def box36647_10_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram758_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1))).map Grid.toRows)
private def box36647_10_gram758_run8 : Option (Grid 11) := box36647_10_gram758_run8Rows.map Grid.ofRows
private theorem box36647_10_gram758_run8_eq : (box36647_10_gram758_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1)) = box36647_10_gram758_run8 := by decide +kernel

private def box36647_10_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram758_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a4614251))).map Grid.toRows)
private def box36647_10_gram758_run16 : Option (Grid 11) := box36647_10_gram758_run16Rows.map Grid.ofRows
private theorem box36647_10_gram758_run16_eq : (box36647_10_gram758_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a4614251)) = box36647_10_gram758_run16 := by decide +kernel

private def box36647_10_gram758_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram758_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a4))).map Grid.toRows)
private def box36647_10_gram758_run24 : Option (Grid 11) := box36647_10_gram758_run24Rows.map Grid.ofRows
private theorem box36647_10_gram758_run24_eq : (box36647_10_gram758_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a4)) = box36647_10_gram758_run24 := by decide +kernel

private def box36647_10_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram758_run24.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461))).map Grid.toRows)
private def box36647_10_gram758_run32 : Option (Grid 11) := box36647_10_gram758_run32Rows.map Grid.ofRows
private theorem box36647_10_gram758_run32_eq : (box36647_10_gram758_run24.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461)) = box36647_10_gram758_run32 := by decide +kernel

private def box36647_10_gram758_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram758_run32.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a26492648164))).map Grid.toRows)
private def box36647_10_gram758_run40 : Option (Grid 11) := box36647_10_gram758_run40Rows.map Grid.ofRows
private theorem box36647_10_gram758_run40_eq : (box36647_10_gram758_run32.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a26492648164)) = box36647_10_gram758_run40 := by decide +kernel

private def box36647_10_gram758_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram758_run40.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a6))).map Grid.toRows)
private def box36647_10_gram758_run48 : Option (Grid 11) := box36647_10_gram758_run48Rows.map Grid.ofRows
private theorem box36647_10_gram758_run48_eq : (box36647_10_gram758_run40.bind (run row36647Orientation.signs 8 0x50a660a5a0434382a04260425042a461425182414021324082a6)) = box36647_10_gram758_run48 := by decide +kernel

private def box36647_10_gram758_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram758_run48.bind (run row36647Orientation.signs 5 0x50a660a5a0434382a042))).map Grid.toRows)
private def box36647_10_gram758_run56 : Option (Grid 11) := box36647_10_gram758_run56Rows.map Grid.ofRows
private theorem box36647_10_gram758_run56_eq : (box36647_10_gram758_run48.bind (run row36647Orientation.signs 5 0x50a660a5a0434382a042)) = box36647_10_gram758_run56 := by decide +kernel

private theorem box36647_10_gram758_run : box36647_10_gram757_left.bind (run row36647Orientation.signs 61 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1a96181a921a974656184986491648654) = box36647_10_gram758_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1a96181a921a974656184986491648654 box36647_10_gram758_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1 box36647_10_gram758_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a4614251 box36647_10_gram758_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a4 box36647_10_gram758_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461 box36647_10_gram758_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a26492648164 box36647_10_gram758_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x50a660a5a0434382a04260425042a461425182414021324082a6 box36647_10_gram758_run48_eq (box36647_10_gram758_run56_eq)))))))

def box36647_10_gram758 : Tree 11 := .close 61 0x50a660a5a0434382a04260425042a461425182414021324082a642962196927691a461a4a2649264816443727462615260527691a391a291a461425140518641312021a94296927686a492a491a461a450427691a961a461425121a942966184916482547154615292a1a96181a921a974656184986491648654
private theorem box36647_10_gram758_checked : box36647_10_gram758.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram757_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram758_run (by decide +kernel)

private def box36647_10_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram757_right.bind (run row36647Orientation.signs 8 0x964264a192a142a1a961a461429692a461a46194a2649164))).map Grid.toRows)
private def box36647_10_gram759_run0 : Option (Grid 11) := box36647_10_gram759_run0Rows.map Grid.ofRows
private theorem box36647_10_gram759_run0_eq : (box36647_10_gram757_right.bind (run row36647Orientation.signs 8 0x964264a192a142a1a961a461429692a461a46194a2649164)) = box36647_10_gram759_run0 := by decide +kernel

private def box36647_10_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram759_run0.bind (run row36647Orientation.signs 4 0x964264a192a142a1))).map Grid.toRows)
private def box36647_10_gram759_run8 : Option (Grid 11) := box36647_10_gram759_run8Rows.map Grid.ofRows
private theorem box36647_10_gram759_run8_eq : (box36647_10_gram759_run0.bind (run row36647Orientation.signs 4 0x964264a192a142a1)) = box36647_10_gram759_run8 := by decide +kernel

private theorem box36647_10_gram759_run : box36647_10_gram757_right.bind (run row36647Orientation.signs 12 0x964264a192a142a1a961a461429692a461a46194a2649164) = box36647_10_gram759_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x964264a192a142a1a961a461429692a461a46194a2649164 box36647_10_gram759_run0_eq (box36647_10_gram759_run8_eq)

def box36647_10_gram759 : Tree 11 := .close 12 0x964264a192a142a1a961a461429692a461a46194a2649164
private theorem box36647_10_gram759_checked : box36647_10_gram759.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram757_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram759_run (by decide +kernel)

def box36647_10_gram757 : Tree 11 := .split 22 0xa961425181a921a9429691a46194615292a1a96121a991a461946152a96121a991a46194a96191a461949154 4 6 (-123794306852361) box36647_10_gram758 box36647_10_gram759
private theorem box36647_10_gram757_checked : box36647_10_gram757.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram756_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram757_run box36647_10_gram757_left_eq box36647_10_gram757_right_eq box36647_10_gram758_checked box36647_10_gram759_checked

private def box36647_10_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram756_right.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a476946194a964865491547154a45174519541))).map Grid.toRows)
private def box36647_10_gram760_run0 : Option (Grid 11) := box36647_10_gram760_run0Rows.map Grid.ofRows
private theorem box36647_10_gram760_run0_eq : (box36647_10_gram756_right.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a476946194a964865491547154a45174519541)) = box36647_10_gram760_run0 := by decide +kernel

private def box36647_10_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run0.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a47694))).map Grid.toRows)
private def box36647_10_gram760_run8 : Option (Grid 11) := box36647_10_gram760_run8Rows.map Grid.ofRows
private theorem box36647_10_gram760_run8_eq : (box36647_10_gram760_run0.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a47694)) = box36647_10_gram760_run8 := by decide +kernel

private def box36647_10_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run8.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4))).map Grid.toRows)
private def box36647_10_gram760_run16 : Option (Grid 11) := box36647_10_gram760_run16Rows.map Grid.ofRows
private theorem box36647_10_gram760_run16_eq : (box36647_10_gram760_run8.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4)) = box36647_10_gram760_run16 := by decide +kernel

private def box36647_10_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run16.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a961))).map Grid.toRows)
private def box36647_10_gram760_run24 : Option (Grid 11) := box36647_10_gram760_run24Rows.map Grid.ofRows
private theorem box36647_10_gram760_run24_eq : (box36647_10_gram760_run16.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a961)) = box36647_10_gram760_run24 := by decide +kernel

private def box36647_10_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run24.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541))).map Grid.toRows)
private def box36647_10_gram760_run32 : Option (Grid 11) := box36647_10_gram760_run32Rows.map Grid.ofRows
private theorem box36647_10_gram760_run32_eq : (box36647_10_gram760_run24.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541)) = box36647_10_gram760_run32 := by decide +kernel

private def box36647_10_gram760_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run32.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652))).map Grid.toRows)
private def box36647_10_gram760_run40 : Option (Grid 11) := box36647_10_gram760_run40Rows.map Grid.ofRows
private theorem box36647_10_gram760_run40_eq : (box36647_10_gram760_run32.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652)) = box36647_10_gram760_run40 := by decide +kernel

private def box36647_10_gram760_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run40.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541))).map Grid.toRows)
private def box36647_10_gram760_run48 : Option (Grid 11) := box36647_10_gram760_run48Rows.map Grid.ofRows
private theorem box36647_10_gram760_run48_eq : (box36647_10_gram760_run40.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541)) = box36647_10_gram760_run48 := by decide +kernel

private def box36647_10_gram760_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run48.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152))).map Grid.toRows)
private def box36647_10_gram760_run56 : Option (Grid 11) := box36647_10_gram760_run56Rows.map Grid.ofRows
private theorem box36647_10_gram760_run56_eq : (box36647_10_gram760_run48.bind (run row36647Orientation.signs 8 0x213021a992763276317672a57195a26591a463726152)) = box36647_10_gram760_run56 := by decide +kernel

private def box36647_10_gram760_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram760_run56.bind (run row36647Orientation.signs 3 0x213021a99276))).map Grid.toRows)
private def box36647_10_gram760_run64 : Option (Grid 11) := box36647_10_gram760_run64Rows.map Grid.ofRows
private theorem box36647_10_gram760_run64_eq : (box36647_10_gram760_run56.bind (run row36647Orientation.signs 3 0x213021a99276)) = box36647_10_gram760_run64 := by decide +kernel

private theorem box36647_10_gram760_run : box36647_10_gram756_right.bind (run row36647Orientation.signs 67 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a476946194a964865491547154a45174519541) = box36647_10_gram760_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a476946194a964865491547154a45174519541 box36647_10_gram760_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a47694 box36647_10_gram760_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4 box36647_10_gram760_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a961 box36647_10_gram760_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541 box36647_10_gram760_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652 box36647_10_gram760_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541 box36647_10_gram760_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x213021a992763276317672a57195a26591a463726152 box36647_10_gram760_run56_eq (box36647_10_gram760_run64_eq))))))))

def box36647_10_gram760 : Tree 11 := .close 67 0x213021a992763276317672a57195a26591a463726152a79176916591a291a9619561a4619541321063a831979276719591a461a48652615293a17691a391a9619561a4619541312021a991a461a4859482546152a9619561a4614251954121a9927691a461a4619461527691a96121a982a691a476946194a964865491547154a45174519541
private theorem box36647_10_gram760_checked : box36647_10_gram760.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram756_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram760_run (by decide +kernel)

def box36647_10_gram756 : Tree 11 := .split 2 0xa2656152 4 5 (173895602054986) box36647_10_gram757 box36647_10_gram760
private theorem box36647_10_gram756_checked : box36647_10_gram756.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram755_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram756_run box36647_10_gram756_left_eq box36647_10_gram756_right_eq box36647_10_gram757_checked box36647_10_gram760_checked

private def box36647_10_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram755_right.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a9927642a57465a26591a48654915495627652))).map Grid.toRows)
private def box36647_10_gram761_run0 : Option (Grid 11) := box36647_10_gram761_run0Rows.map Grid.ofRows
private theorem box36647_10_gram761_run0_eq : (box36647_10_gram755_right.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a9927642a57465a26591a48654915495627652)) = box36647_10_gram761_run0 := by decide +kernel

private def box36647_10_gram761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_run0.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a99276))).map Grid.toRows)
private def box36647_10_gram761_run8 : Option (Grid 11) := box36647_10_gram761_run8Rows.map Grid.ofRows
private theorem box36647_10_gram761_run8_eq : (box36647_10_gram761_run0.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a99276)) = box36647_10_gram761_run8 := by decide +kernel

private def box36647_10_gram761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_run8.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a461524251))).map Grid.toRows)
private def box36647_10_gram761_run16 : Option (Grid 11) := box36647_10_gram761_run16Rows.map Grid.ofRows
private theorem box36647_10_gram761_run16_eq : (box36647_10_gram761_run8.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a461524251)) = box36647_10_gram761_run16 := by decide +kernel

private def box36647_10_gram761_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_run16.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a961))).map Grid.toRows)
private def box36647_10_gram761_run24 : Option (Grid 11) := box36647_10_gram761_run24Rows.map Grid.ofRows
private theorem box36647_10_gram761_run24_eq : (box36647_10_gram761_run16.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a961)) = box36647_10_gram761_run24 := by decide +kernel

private def box36647_10_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_run24.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a4))).map Grid.toRows)
private def box36647_10_gram761_run32 : Option (Grid 11) := box36647_10_gram761_run32Rows.map Grid.ofRows
private theorem box36647_10_gram761_run32_eq : (box36647_10_gram761_run24.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a4)) = box36647_10_gram761_run32 := by decide +kernel

private def box36647_10_gram761_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_run32.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251))).map Grid.toRows)
private def box36647_10_gram761_run40 : Option (Grid 11) := box36647_10_gram761_run40Rows.map Grid.ofRows
private theorem box36647_10_gram761_run40_eq : (box36647_10_gram761_run32.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251)) = box36647_10_gram761_run40 := by decide +kernel

private def box36647_10_gram761_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_run40.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a9))).map Grid.toRows)
private def box36647_10_gram761_run48 : Option (Grid 11) := box36647_10_gram761_run48Rows.map Grid.ofRows
private theorem box36647_10_gram761_run48_eq : (box36647_10_gram761_run40.bind (run row36647Orientation.signs 8 0x21a9429692a1a96182a591a46152a96121a9)) = box36647_10_gram761_run48 := by decide +kernel

private def box36647_10_gram761_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_run48.bind (run row36647Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box36647_10_gram761_run56 : Option (Grid 11) := box36647_10_gram761_run56Rows.map Grid.ofRows
private theorem box36647_10_gram761_run56_eq : (box36647_10_gram761_run48.bind (run row36647Orientation.signs 1 0x21a9)) = box36647_10_gram761_run56 := by decide +kernel

private theorem box36647_10_gram761_run : box36647_10_gram755_right.bind (run row36647Orientation.signs 57 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a9927642a57465a26591a48654915495627652) = box36647_10_gram761_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a9927642a57465a26591a48654915495627652 box36647_10_gram761_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a99276 box36647_10_gram761_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a461524251 box36647_10_gram761_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a961 box36647_10_gram761_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a4 box36647_10_gram761_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251 box36647_10_gram761_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x21a9429692a1a96182a591a46152a96121a9 box36647_10_gram761_run48_eq (box36647_10_gram761_run56_eq)))))))

private def box36647_10_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram761_run56 0 0 4 5 (173895602054986) false).map Grid.toRows)
private def box36647_10_gram761_left : Option (Grid 11) := box36647_10_gram761_leftRows.map Grid.ofRows
private theorem box36647_10_gram761_left_eq : splitChild? row36647Orientation.signs box36647_10_gram761_run56 0 0 4 5 (173895602054986) false = box36647_10_gram761_left := by decide +kernel

private def box36647_10_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram761_run56 0 0 4 5 (173895602054986) true).map Grid.toRows)
private def box36647_10_gram761_right : Option (Grid 11) := box36647_10_gram761_rightRows.map Grid.ofRows
private theorem box36647_10_gram761_right_eq : splitChild? row36647Orientation.signs box36647_10_gram761_run56 0 0 4 5 (173895602054986) true = box36647_10_gram761_right := by decide +kernel

private def box36647_10_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_left.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4a25482544372a4528542a34242513120))).map Grid.toRows)
private def box36647_10_gram762_run0 : Option (Grid 11) := box36647_10_gram762_run0Rows.map Grid.ofRows
private theorem box36647_10_gram762_run0_eq : (box36647_10_gram761_left.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4a25482544372a4528542a34242513120)) = box36647_10_gram762_run0 := by decide +kernel

private def box36647_10_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram762_run0.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4))).map Grid.toRows)
private def box36647_10_gram762_run8 : Option (Grid 11) := box36647_10_gram762_run8Rows.map Grid.ofRows
private theorem box36647_10_gram762_run8_eq : (box36647_10_gram762_run0.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4)) = box36647_10_gram762_run8 := by decide +kernel

private def box36647_10_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram762_run8.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a961425131203210))).map Grid.toRows)
private def box36647_10_gram762_run16 : Option (Grid 11) := box36647_10_gram762_run16Rows.map Grid.ofRows
private theorem box36647_10_gram762_run16_eq : (box36647_10_gram762_run8.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a961425131203210)) = box36647_10_gram762_run16 := by decide +kernel

private def box36647_10_gram762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram762_run16.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382))).map Grid.toRows)
private def box36647_10_gram762_run24 : Option (Grid 11) := box36647_10_gram762_run24Rows.map Grid.ofRows
private theorem box36647_10_gram762_run24_eq : (box36647_10_gram762_run16.bind (run row36647Orientation.signs 8 0x321021a9927676a5a26532a491a431a44382)) = box36647_10_gram762_run24 := by decide +kernel

private def box36647_10_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram762_run24.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_10_gram762_run32 : Option (Grid 11) := box36647_10_gram762_run32Rows.map Grid.ofRows
private theorem box36647_10_gram762_run32_eq : (box36647_10_gram762_run24.bind (run row36647Orientation.signs 1 0x3210)) = box36647_10_gram762_run32 := by decide +kernel

private theorem box36647_10_gram762_run : box36647_10_gram761_left.bind (run row36647Orientation.signs 33 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4a25482544372a4528542a34242513120) = box36647_10_gram762_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4a25482544372a4528542a34242513120 box36647_10_gram762_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4 box36647_10_gram762_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a961425131203210 box36647_10_gram762_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x321021a9927676a5a26532a491a431a44382 box36647_10_gram762_run24_eq (box36647_10_gram762_run32_eq))))

def box36647_10_gram762 : Tree 11 := .close 33 0x321021a9927676a5a26532a491a431a44382a452a942a7426542a96142513120321021a982a6429686a592a432a491a431a4a25482544372a4528542a34242513120
private theorem box36647_10_gram762_checked : box36647_10_gram762.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram761_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram762_run (by decide +kernel)

private def box36647_10_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram761_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_10_gram763_run0 : Option (Grid 11) := box36647_10_gram763_run0Rows.map Grid.ofRows
private theorem box36647_10_gram763_run0_eq : (box36647_10_gram761_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_10_gram763_run0 := by decide +kernel

private theorem box36647_10_gram763_run : box36647_10_gram761_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_10_gram763_run0 :=
  box36647_10_gram763_run0_eq

def box36647_10_gram763 : Tree 11 := .close 1 0x6054
private theorem box36647_10_gram763_checked : box36647_10_gram763.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram761_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram763_run (by decide +kernel)

def box36647_10_gram761 : Tree 11 := .split 57 0x21a9429692a1a96182a591a46152a96121a991a485948254437295626152a9614251954121a991a4615292a1a96121a991a46152a96121a991a4a96191a46152a96191a421a46152a961425121a4615242519276617521a476947154425121a9927642a57465a26591a48654915495627652 4 5 (173895602054986) box36647_10_gram762 box36647_10_gram763
private theorem box36647_10_gram761_checked : box36647_10_gram761.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram755_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram761_run box36647_10_gram761_left_eq box36647_10_gram761_right_eq box36647_10_gram762_checked box36647_10_gram763_checked

def box36647_10_gram755 : Tree 11 := .split 2 0xa9649864 5 6 (148844954453673) box36647_10_gram756 box36647_10_gram761
private theorem box36647_10_gram755_checked : box36647_10_gram755.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram747_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram755_run box36647_10_gram755_left_eq box36647_10_gram755_right_eq box36647_10_gram756_checked box36647_10_gram761_checked

def box36647_10_gram747 : Tree 11 := .split 9 0x215050419154405195415041a45140515041 4 6 (-148844954453674) box36647_10_gram748 box36647_10_gram755
theorem box36647_10_gram747_checked : box36647_10_gram747.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram701_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram747_run box36647_10_gram747_left_eq box36647_10_gram747_right_eq box36647_10_gram748_checked box36647_10_gram755_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
