module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box19932_12_start : Option (Grid 12) := box19932_12_startRows.map Grid.ofRows
private theorem box19932_12_start_eq : (some (angleStart row19932Pattern row19932Cuts (208959985835573, 209329421742506))) = box19932_12_start := by decide +kernel

private def box19932_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_start.bind (run row19932Orientation.signs 15 0x21303210215321303210215365b22130321063a7a9742153325121303210))).map Grid.toRows)
private def box19932_12_gram0_run0 : Option (Grid 12) := box19932_12_gram0_run0Rows.map Grid.ofRows
private theorem box19932_12_gram0_run0_eq : (box19932_12_start.bind (run row19932Orientation.signs 15 0x21303210215321303210215365b22130321063a7a9742153325121303210)) = box19932_12_gram0_run0 := by decide +kernel

private theorem box19932_12_gram0_run : box19932_12_start.bind (run row19932Orientation.signs 15 0x21303210215321303210215365b22130321063a7a9742153325121303210) = box19932_12_gram0_run0 :=
  box19932_12_gram0_run0_eq

private def box19932_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram0_run0 0 0 3 6 (103904103528703) false).map Grid.toRows)
private def box19932_12_gram0_left : Option (Grid 12) := box19932_12_gram0_leftRows.map Grid.ofRows
private theorem box19932_12_gram0_left_eq : splitChild? row19932Orientation.signs box19932_12_gram0_run0 0 0 3 6 (103904103528703) false = box19932_12_gram0_left := by decide +kernel

private def box19932_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram0_run0 0 0 3 6 (103904103528703) true).map Grid.toRows)
private def box19932_12_gram0_right : Option (Grid 12) := box19932_12_gram0_rightRows.map Grid.ofRows
private theorem box19932_12_gram0_right_eq : splitChild? row19932Orientation.signs box19932_12_gram0_run0 0 0 3 6 (103904103528703) true = box19932_12_gram0_right := by decide +kernel

private def box19932_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram0_left.bind (run row19932Orientation.signs 13 0x6032502121303210215332102130321021532130321061532153))).map Grid.toRows)
private def box19932_12_gram1_run0 : Option (Grid 12) := box19932_12_gram1_run0Rows.map Grid.ofRows
private theorem box19932_12_gram1_run0_eq : (box19932_12_gram0_left.bind (run row19932Orientation.signs 13 0x6032502121303210215332102130321021532130321061532153)) = box19932_12_gram1_run0 := by decide +kernel

private theorem box19932_12_gram1_run : box19932_12_gram0_left.bind (run row19932Orientation.signs 13 0x6032502121303210215332102130321021532130321061532153) = box19932_12_gram1_run0 :=
  box19932_12_gram1_run0_eq

private def box19932_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram1_run0 0 0 0 6 (119198074201158) false).map Grid.toRows)
private def box19932_12_gram1_left : Option (Grid 12) := box19932_12_gram1_leftRows.map Grid.ofRows
private theorem box19932_12_gram1_left_eq : splitChild? row19932Orientation.signs box19932_12_gram1_run0 0 0 0 6 (119198074201158) false = box19932_12_gram1_left := by decide +kernel

private def box19932_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram1_run0 0 0 0 6 (119198074201158) true).map Grid.toRows)
private def box19932_12_gram1_right : Option (Grid 12) := box19932_12_gram1_rightRows.map Grid.ofRows
private theorem box19932_12_gram1_right_eq : splitChild? row19932Orientation.signs box19932_12_gram1_run0 0 0 0 6 (119198074201158) true = box19932_12_gram1_right := by decide +kernel

private def box19932_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram1_left.bind (run row19932Orientation.signs 32 0x653063106153605353626532536163515031536061303210219650636153605365329271536172616351536061302130321021965063725361536532603292715361726163517531536061302130321091747253615321536032536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130))).map Grid.toRows)
private def box19932_12_gram2_run0 : Option (Grid 12) := box19932_12_gram2_run0Rows.map Grid.ofRows
private theorem box19932_12_gram2_run0_eq : (box19932_12_gram1_left.bind (run row19932Orientation.signs 32 0x653063106153605353626532536163515031536061303210219650636153605365329271536172616351536061302130321021965063725361536532603292715361726163517531536061302130321091747253615321536032536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130)) = box19932_12_gram2_run0 := by decide +kernel

private def box19932_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram2_run0.bind (run row19932Orientation.signs 32 0x6530631061536053536265325361635150315360613032102196506361536053653292715361726163515360613021303210219650637253615365326032927153617261635175315360))).map Grid.toRows)
private def box19932_12_gram2_run32 : Option (Grid 12) := box19932_12_gram2_run32Rows.map Grid.ofRows
private theorem box19932_12_gram2_run32_eq : (box19932_12_gram2_run0.bind (run row19932Orientation.signs 32 0x6530631061536053536265325361635150315360613032102196506361536053653292715361726163515360613021303210219650637253615365326032927153617261635175315360)) = box19932_12_gram2_run32 := by decide +kernel

private def box19932_12_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram2_run32.bind (run row19932Orientation.signs 5 0x65306310615360535362))).map Grid.toRows)
private def box19932_12_gram2_run64 : Option (Grid 12) := box19932_12_gram2_run64Rows.map Grid.ofRows
private theorem box19932_12_gram2_run64_eq : (box19932_12_gram2_run32.bind (run row19932Orientation.signs 5 0x65306310615360535362)) = box19932_12_gram2_run64 := by decide +kernel

private theorem box19932_12_gram2_run : box19932_12_gram1_left.bind (run row19932Orientation.signs 69 0x653063106153605353626532536163515031536061303210219650636153605365329271536172616351536061302130321021965063725361536532603292715361726163517531536061302130321091747253615321536032536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130) = box19932_12_gram2_run64 :=
  run_from_eq row19932Orientation.signs 32 37 0x653063106153605353626532536163515031536061303210219650636153605365329271536172616351536061302130321021965063725361536532603292715361726163517531536061302130321091747253615321536032536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130 box19932_12_gram2_run0_eq (run_from_eq row19932Orientation.signs 32 5 0x6530631061536053536265325361635150315360613032102196506361536053653292715361726163515360613021303210219650637253615365326032927153617261635175315360 box19932_12_gram2_run32_eq (box19932_12_gram2_run64_eq))

def box19932_12_gram2 : Tree 12 := .close 69 0x653063106153605353626532536163515031536061303210219650636153605365329271536172616351536061302130321021965063725361536532603292715361726163517531536061302130321091747253615321536032536163517531536061302130321091a4615321536032536163515360613021303210a176615321536532536163516130
private theorem box19932_12_gram2_checked : box19932_12_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_12_gram2_run (by decide +kernel)

private theorem box19932_12_gram3_run : box19932_12_gram1_right.bind (run row19932Orientation.signs 0 0x0) = box19932_12_gram1_right :=
  run_from_zero row19932Orientation.signs 0 box19932_12_gram1_right

private def box19932_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram1_right 0 0 3 6 (66341232893706) false).map Grid.toRows)
private def box19932_12_gram3_left : Option (Grid 12) := box19932_12_gram3_leftRows.map Grid.ofRows
private theorem box19932_12_gram3_left_eq : splitChild? row19932Orientation.signs box19932_12_gram1_right 0 0 3 6 (66341232893706) false = box19932_12_gram3_left := by decide +kernel

private def box19932_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram1_right 0 0 3 6 (66341232893706) true).map Grid.toRows)
private def box19932_12_gram3_right : Option (Grid 12) := box19932_12_gram3_rightRows.map Grid.ofRows
private theorem box19932_12_gram3_right_eq : splitChild? row19932Orientation.signs box19932_12_gram1_right 0 0 3 6 (66341232893706) true = box19932_12_gram3_right := by decide +kernel

private def box19932_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram3_left.bind (run row19932Orientation.signs 1 0x6153))).map Grid.toRows)
private def box19932_12_gram4_run0 : Option (Grid 12) := box19932_12_gram4_run0Rows.map Grid.ofRows
private theorem box19932_12_gram4_run0_eq : (box19932_12_gram3_left.bind (run row19932Orientation.signs 1 0x6153)) = box19932_12_gram4_run0 := by decide +kernel

private theorem box19932_12_gram4_run : box19932_12_gram3_left.bind (run row19932Orientation.signs 1 0x6153) = box19932_12_gram4_run0 :=
  box19932_12_gram4_run0_eq

private def box19932_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram4_run0 0 0 0 6 (153718013107067) false).map Grid.toRows)
private def box19932_12_gram4_left : Option (Grid 12) := box19932_12_gram4_leftRows.map Grid.ofRows
private theorem box19932_12_gram4_left_eq : splitChild? row19932Orientation.signs box19932_12_gram4_run0 0 0 0 6 (153718013107067) false = box19932_12_gram4_left := by decide +kernel

private def box19932_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram4_run0 0 0 0 6 (153718013107067) true).map Grid.toRows)
private def box19932_12_gram4_right : Option (Grid 12) := box19932_12_gram4_rightRows.map Grid.ofRows
private theorem box19932_12_gram4_right_eq : splitChild? row19932Orientation.signs box19932_12_gram4_run0 0 0 0 6 (153718013107067) true = box19932_12_gram4_right := by decide +kernel

private def box19932_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram4_left.bind (run row19932Orientation.signs 32 0x91749074719097a6a97491747490719097a691747190a974917490747490719097a6a97491749074749097a6a94064a9a0767094906292a0a940a0767094907490629271903172607094906293719271917491a4a1766130))).map Grid.toRows)
private def box19932_12_gram5_run0 : Option (Grid 12) := box19932_12_gram5_run0Rows.map Grid.ofRows
private theorem box19932_12_gram5_run0_eq : (box19932_12_gram4_left.bind (run row19932Orientation.signs 32 0x91749074719097a6a97491747490719097a691747190a974917490747490719097a6a97491749074749097a6a94064a9a0767094906292a0a940a0767094907490629271903172607094906293719271917491a4a1766130)) = box19932_12_gram5_run0 := by decide +kernel

private def box19932_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram5_run0.bind (run row19932Orientation.signs 12 0x91749074719097a6a97491747490719097a691747190a974))).map Grid.toRows)
private def box19932_12_gram5_run32 : Option (Grid 12) := box19932_12_gram5_run32Rows.map Grid.ofRows
private theorem box19932_12_gram5_run32_eq : (box19932_12_gram5_run0.bind (run row19932Orientation.signs 12 0x91749074719097a6a97491747490719097a691747190a974)) = box19932_12_gram5_run32 := by decide +kernel

private theorem box19932_12_gram5_run : box19932_12_gram4_left.bind (run row19932Orientation.signs 44 0x91749074719097a6a97491747490719097a691747190a974917490747490719097a6a97491749074749097a6a94064a9a0767094906292a0a940a0767094907490629271903172607094906293719271917491a4a1766130) = box19932_12_gram5_run32 :=
  run_from_eq row19932Orientation.signs 32 12 0x91749074719097a6a97491747490719097a691747190a974917490747490719097a6a97491749074749097a6a94064a9a0767094906292a0a940a0767094907490629271903172607094906293719271917491a4a1766130 box19932_12_gram5_run0_eq (box19932_12_gram5_run32_eq)

private def box19932_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram5_run32 0 0 3 6 (47559797576208) false).map Grid.toRows)
private def box19932_12_gram5_left : Option (Grid 12) := box19932_12_gram5_leftRows.map Grid.ofRows
private theorem box19932_12_gram5_left_eq : splitChild? row19932Orientation.signs box19932_12_gram5_run32 0 0 3 6 (47559797576208) false = box19932_12_gram5_left := by decide +kernel

private def box19932_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_12_gram5_run32 0 0 3 6 (47559797576208) true).map Grid.toRows)
private def box19932_12_gram5_right : Option (Grid 12) := box19932_12_gram5_rightRows.map Grid.ofRows
private theorem box19932_12_gram5_right_eq : splitChild? row19932Orientation.signs box19932_12_gram5_run32 0 0 3 6 (47559797576208) true = box19932_12_gram5_right := by decide +kernel

private def box19932_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram5_left.bind (run row19932Orientation.signs 32 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a27670949174907481937263816361534391937153614031719091807260713021309310321043a62196a37691748193617387638163706361534391937153616490719061309310))).map Grid.toRows)
private def box19932_12_gram6_run0 : Option (Grid 12) := box19932_12_gram6_run0Rows.map Grid.ofRows
private theorem box19932_12_gram6_run0_eq : (box19932_12_gram5_left.bind (run row19932Orientation.signs 32 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a27670949174907481937263816361534391937153614031719091807260713021309310321043a62196a37691748193617387638163706361534391937153616490719061309310)) = box19932_12_gram6_run0 := by decide +kernel

private def box19932_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram6_run0.bind (run row19932Orientation.signs 32 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a276709491749074))).map Grid.toRows)
private def box19932_12_gram6_run32 : Option (Grid 12) := box19932_12_gram6_run32Rows.map Grid.ofRows
private theorem box19932_12_gram6_run32_eq : (box19932_12_gram6_run0.bind (run row19932Orientation.signs 32 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a276709491749074)) = box19932_12_gram6_run32 := by decide +kernel

private def box19932_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram6_run32.bind (run row19932Orientation.signs 32 0x9062605265329081608150818671873181907190918097407130321085b621966194709491749074917381736173807353626532869180914081873184907490819071907130))).map Grid.toRows)
private def box19932_12_gram6_run64 : Option (Grid 12) := box19932_12_gram6_run64Rows.map Grid.ofRows
private theorem box19932_12_gram6_run64_eq : (box19932_12_gram6_run32.bind (run row19932Orientation.signs 32 0x9062605265329081608150818671873181907190918097407130321085b621966194709491749074917381736173807353626532869180914081873184907490819071907130)) = box19932_12_gram6_run64 := by decide +kernel

private def box19932_12_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram6_run64.bind (run row19932Orientation.signs 3 0x906260526532))).map Grid.toRows)
private def box19932_12_gram6_run96 : Option (Grid 12) := box19932_12_gram6_run96Rows.map Grid.ofRows
private theorem box19932_12_gram6_run96_eq : (box19932_12_gram6_run64.bind (run row19932Orientation.signs 3 0x906260526532)) = box19932_12_gram6_run96 := by decide +kernel

private theorem box19932_12_gram6_run : box19932_12_gram5_left.bind (run row19932Orientation.signs 99 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a27670949174907481937263816361534391937153614031719091807260713021309310321043a62196a37691748193617387638163706361534391937153616490719061309310) = box19932_12_gram6_run96 :=
  run_from_eq row19932Orientation.signs 32 67 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a27670949174907481937263816361534391937153614031719091807260713021309310321043a62196a37691748193617387638163706361534391937153616490719061309310 box19932_12_gram6_run0_eq (run_from_eq row19932Orientation.signs 32 35 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a276709491749074 box19932_12_gram6_run32_eq (run_from_eq row19932Orientation.signs 32 3 0x9062605265329081608150818671873181907190918097407130321085b621966194709491749074917381736173807353626532869180914081873184907490819071907130 box19932_12_gram6_run64_eq (box19932_12_gram6_run96_eq)))

def box19932_12_gram6 : Tree 12 := .close 99 0x9062605265329081608150818671873181907190918097407130321085b62196619470949174907491738173617380735362653286918091408187318490749081907190713021309310321097a6219661a47094a97491749074917381736173a132403174906490a19071909180a9409740713021309310321040972196a27670949174907481937263816361534391937153614031719091807260713021309310321043a62196a37691748193617387638163706361534391937153616490719061309310
private theorem box19932_12_gram6_checked : box19932_12_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box19932_12_gram6_run (by decide +kernel)

private def box19932_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram5_right.bind (run row19932Orientation.signs 9 0x536265325361321021969163615361309310))).map Grid.toRows)
private def box19932_12_gram7_run0 : Option (Grid 12) := box19932_12_gram7_run0Rows.map Grid.ofRows
private theorem box19932_12_gram7_run0_eq : (box19932_12_gram5_right.bind (run row19932Orientation.signs 9 0x536265325361321021969163615361309310)) = box19932_12_gram7_run0 := by decide +kernel

private theorem box19932_12_gram7_run : box19932_12_gram5_right.bind (run row19932Orientation.signs 9 0x536265325361321021969163615361309310) = box19932_12_gram7_run0 :=
  box19932_12_gram7_run0_eq

def box19932_12_gram7 : Tree 12 := .close 9 0x536265325361321021969163615361309310
private theorem box19932_12_gram7_checked : box19932_12_gram7.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box19932_12_gram7_run (by decide +kernel)

def box19932_12_gram5 : Tree 12 := .split 44 0x91749074719097a6a97491747490719097a691747190a974917490747490719097a6a97491749074749097a6a94064a9a0767094906292a0a940a0767094907490629271903172607094906293719271917491a4a1766130 3 6 (47559797576208) box19932_12_gram6 box19932_12_gram7
private theorem box19932_12_gram5_checked : box19932_12_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box19932_12_gram5_run box19932_12_gram5_left_eq box19932_12_gram5_right_eq box19932_12_gram6_checked box19932_12_gram7_checked

private def box19932_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062))).map Grid.toRows)
private def box19932_12_gram8_run0 : Option (Grid 12) := box19932_12_gram8_run0Rows.map Grid.ofRows
private theorem box19932_12_gram8_run0_eq : (box19932_12_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062)) = box19932_12_gram8_run0 := by decide +kernel

private theorem box19932_12_gram8_run : box19932_12_gram4_right.bind (run row19932Orientation.signs 5 0x50212130321021505062) = box19932_12_gram8_run0 :=
  box19932_12_gram8_run0_eq

def box19932_12_gram8 : Tree 12 := .close 5 0x50212130321021505062
private theorem box19932_12_gram8_checked : box19932_12_gram8.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box19932_12_gram8_run (by decide +kernel)

def box19932_12_gram4 : Tree 12 := .split 1 0x6153 0 6 (153718013107067) box19932_12_gram5 box19932_12_gram8
private theorem box19932_12_gram4_checked : box19932_12_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box19932_12_gram4_run box19932_12_gram4_left_eq box19932_12_gram4_right_eq box19932_12_gram5_checked box19932_12_gram8_checked

private def box19932_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362))).map Grid.toRows)
private def box19932_12_gram9_run0 : Option (Grid 12) := box19932_12_gram9_run0Rows.map Grid.ofRows
private theorem box19932_12_gram9_run0_eq : (box19932_12_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362)) = box19932_12_gram9_run0 := by decide +kernel

private theorem box19932_12_gram9_run : box19932_12_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362) = box19932_12_gram9_run0 :=
  box19932_12_gram9_run0_eq

def box19932_12_gram9 : Tree 12 := .close 5 0x53626532321021535362
private theorem box19932_12_gram9_checked : box19932_12_gram9.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_12_gram9_run (by decide +kernel)

def box19932_12_gram3 : Tree 12 := .split 0 0x0 3 6 (66341232893706) box19932_12_gram4 box19932_12_gram9
private theorem box19932_12_gram3_checked : box19932_12_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_12_gram3_run box19932_12_gram3_left_eq box19932_12_gram3_right_eq box19932_12_gram4_checked box19932_12_gram9_checked

def box19932_12_gram1 : Tree 12 := .split 13 0x6032502121303210215332102130321021532130321061532153 0 6 (119198074201158) box19932_12_gram2 box19932_12_gram3
private theorem box19932_12_gram1_checked : box19932_12_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_12_gram1_run box19932_12_gram1_left_eq box19932_12_gram1_right_eq box19932_12_gram2_checked box19932_12_gram3_checked

private def box19932_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_12_gram0_right.bind (run row19932Orientation.signs 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210))).map Grid.toRows)
private def box19932_12_gram10_run0 : Option (Grid 12) := box19932_12_gram10_run0Rows.map Grid.ofRows
private theorem box19932_12_gram10_run0_eq : (box19932_12_gram0_right.bind (run row19932Orientation.signs 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210)) = box19932_12_gram10_run0 := by decide +kernel

private theorem box19932_12_gram10_run : box19932_12_gram0_right.bind (run row19932Orientation.signs 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210) = box19932_12_gram10_run0 :=
  box19932_12_gram10_run0_eq

def box19932_12_gram10 : Tree 12 := .close 20 0x605265325361605165315031502121306120321063a7a37661532153536260526532603250213210
private theorem box19932_12_gram10_checked : box19932_12_gram10.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_12_gram10_run (by decide +kernel)

def box19932_12_gram0 : Tree 12 := .split 15 0x21303210215321303210215365b22130321063a7a9742153325121303210 3 6 (103904103528703) box19932_12_gram1 box19932_12_gram10
private theorem box19932_12_gram0_checked : box19932_12_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_12_start = true :=
  Tree.checkToFrom_split_eq box19932_12_gram0_run box19932_12_gram0_left_eq box19932_12_gram0_right_eq box19932_12_gram1_checked box19932_12_gram10_checked

def box19932_12 : CoherenceTree 12 := .box box19932_12_gram0

theorem box19932_12_checked : box19932_12.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box19932_12_gram0)
    box19932_12_start_eq box19932_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
