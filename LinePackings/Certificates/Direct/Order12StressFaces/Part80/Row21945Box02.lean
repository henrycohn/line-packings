module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box21945_2_start : Option (Grid 12) := box21945_2_startRows.map Grid.ofRows
private theorem box21945_2_start_eq : (some (angleStart row21945Pattern row21945Cuts (206004498580110, 206743370393976))) = box21945_2_start := by decide +kernel

private def box21945_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_start.bind (run row21945Orientation.signs 5 0xa264a064706485312130))).map Grid.toRows)
private def box21945_2_gram0_run0 : Option (Grid 12) := box21945_2_gram0_run0Rows.map Grid.ofRows
private theorem box21945_2_gram0_run0_eq : (box21945_2_start.bind (run row21945Orientation.signs 5 0xa264a064706485312130)) = box21945_2_gram0_run0 := by decide +kernel

private theorem box21945_2_gram0_run : box21945_2_start.bind (run row21945Orientation.signs 5 0xa264a064706485312130) = box21945_2_gram0_run0 :=
  box21945_2_gram0_run0_eq

private def box21945_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_2_gram0_run0 0 0 1 2 (82014935621616) false).map Grid.toRows)
private def box21945_2_gram0_left : Option (Grid 12) := box21945_2_gram0_leftRows.map Grid.ofRows
private theorem box21945_2_gram0_left_eq : splitChild? row21945Orientation.signs box21945_2_gram0_run0 0 0 1 2 (82014935621616) false = box21945_2_gram0_left := by decide +kernel

private def box21945_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_2_gram0_run0 0 0 1 2 (82014935621616) true).map Grid.toRows)
private def box21945_2_gram0_right : Option (Grid 12) := box21945_2_gram0_rightRows.map Grid.ofRows
private theorem box21945_2_gram0_right_eq : splitChild? row21945Orientation.signs box21945_2_gram0_run0 0 0 1 2 (82014935621616) true = box21945_2_gram0_right := by decide +kernel

private def box21945_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram0_left.bind (run row21945Orientation.signs 32 0xa5867164904360727342614270424351405165414321946032402153904360726142704254328571435140515321432194603240215390435432435140515321432194603240215390436072704254324351405194603240543243514051532143215021321021535432532143212153617232515321))).map Grid.toRows)
private def box21945_2_gram1_run0 : Option (Grid 12) := box21945_2_gram1_run0Rows.map Grid.ofRows
private theorem box21945_2_gram1_run0_eq : (box21945_2_gram0_left.bind (run row21945Orientation.signs 32 0xa5867164904360727342614270424351405165414321946032402153904360726142704254328571435140515321432194603240215390435432435140515321432194603240215390436072704254324351405194603240543243514051532143215021321021535432532143212153617232515321)) = box21945_2_gram1_run0 := by decide +kernel

private def box21945_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram1_run0.bind (run row21945Orientation.signs 27 0xa58671649043607273426142704243514051654143219460324021539043607261427042543285714351405153214321946032402153))).map Grid.toRows)
private def box21945_2_gram1_run32 : Option (Grid 12) := box21945_2_gram1_run32Rows.map Grid.ofRows
private theorem box21945_2_gram1_run32_eq : (box21945_2_gram1_run0.bind (run row21945Orientation.signs 27 0xa58671649043607273426142704243514051654143219460324021539043607261427042543285714351405153214321946032402153)) = box21945_2_gram1_run32 := by decide +kernel

private theorem box21945_2_gram1_run : box21945_2_gram0_left.bind (run row21945Orientation.signs 59 0xa5867164904360727342614270424351405165414321946032402153904360726142704254328571435140515321432194603240215390435432435140515321432194603240215390436072704254324351405194603240543243514051532143215021321021535432532143212153617232515321) = box21945_2_gram1_run32 :=
  run_from_eq row21945Orientation.signs 32 27 0xa5867164904360727342614270424351405165414321946032402153904360726142704254328571435140515321432194603240215390435432435140515321432194603240215390436072704254324351405194603240543243514051532143215021321021535432532143212153617232515321 box21945_2_gram1_run0_eq (box21945_2_gram1_run32_eq)

private def box21945_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_2_gram1_run32 0 0 1 2 (64976602390912) false).map Grid.toRows)
private def box21945_2_gram1_left : Option (Grid 12) := box21945_2_gram1_leftRows.map Grid.ofRows
private theorem box21945_2_gram1_left_eq : splitChild? row21945Orientation.signs box21945_2_gram1_run32 0 0 1 2 (64976602390912) false = box21945_2_gram1_left := by decide +kernel

private def box21945_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_2_gram1_run32 0 0 1 2 (64976602390912) true).map Grid.toRows)
private def box21945_2_gram1_right : Option (Grid 12) := box21945_2_gram1_rightRows.map Grid.ofRows
private theorem box21945_2_gram1_right_eq : splitChild? row21945Orientation.signs box21945_2_gram1_run32 0 0 1 2 (64976602390912) true = box21945_2_gram1_right := by decide +kernel

private def box21945_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram1_left.bind (run row21945Orientation.signs 3 0x502121303251))).map Grid.toRows)
private def box21945_2_gram2_run0 : Option (Grid 12) := box21945_2_gram2_run0Rows.map Grid.ofRows
private theorem box21945_2_gram2_run0_eq : (box21945_2_gram1_left.bind (run row21945Orientation.signs 3 0x502121303251)) = box21945_2_gram2_run0 := by decide +kernel

private theorem box21945_2_gram2_run : box21945_2_gram1_left.bind (run row21945Orientation.signs 3 0x502121303251) = box21945_2_gram2_run0 :=
  box21945_2_gram2_run0_eq

def box21945_2_gram2 : Tree 12 := .close 3 0x502121303251
private theorem box21945_2_gram2_checked : box21945_2_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_2_gram2_run (by decide +kernel)

private def box21945_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram1_right.bind (run row21945Orientation.signs 32 0xa385a36585a4639453946593849354939453a3429871549094609150a24095baa5b9a586a9b595439143904385328432867185718271405165419460a9409510a586a086a06571649143a0439043607263426142704285327532543280328571827140516541542153214321502194603210))).map Grid.toRows)
private def box21945_2_gram3_run0 : Option (Grid 12) := box21945_2_gram3_run0Rows.map Grid.ofRows
private theorem box21945_2_gram3_run0_eq : (box21945_2_gram1_right.bind (run row21945Orientation.signs 32 0xa385a36585a4639453946593849354939453a3429871549094609150a24095baa5b9a586a9b595439143904385328432867185718271405165419460a9409510a586a086a06571649143a0439043607263426142704285327532543280328571827140516541542153214321502194603210)) = box21945_2_gram3_run0 := by decide +kernel

private def box21945_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram3_run0.bind (run row21945Orientation.signs 25 0xa385a36585a4639453946593849354939453a3429871549094609150a24095baa5b9a586a9b5954391439043853284328671))).map Grid.toRows)
private def box21945_2_gram3_run32 : Option (Grid 12) := box21945_2_gram3_run32Rows.map Grid.ofRows
private theorem box21945_2_gram3_run32_eq : (box21945_2_gram3_run0.bind (run row21945Orientation.signs 25 0xa385a36585a4639453946593849354939453a3429871549094609150a24095baa5b9a586a9b5954391439043853284328671)) = box21945_2_gram3_run32 := by decide +kernel

private theorem box21945_2_gram3_run : box21945_2_gram1_right.bind (run row21945Orientation.signs 57 0xa385a36585a4639453946593849354939453a3429871549094609150a24095baa5b9a586a9b595439143904385328432867185718271405165419460a9409510a586a086a06571649143a0439043607263426142704285327532543280328571827140516541542153214321502194603210) = box21945_2_gram3_run32 :=
  run_from_eq row21945Orientation.signs 32 25 0xa385a36585a4639453946593849354939453a3429871549094609150a24095baa5b9a586a9b595439143904385328432867185718271405165419460a9409510a586a086a06571649143a0439043607263426142704285327532543280328571827140516541542153214321502194603210 box21945_2_gram3_run0_eq (box21945_2_gram3_run32_eq)

def box21945_2_gram3 : Tree 12 := .close 57 0xa385a36585a4639453946593849354939453a3429871549094609150a24095baa5b9a586a9b595439143904385328432867185718271405165419460a9409510a586a086a06571649143a0439043607263426142704285327532543280328571827140516541542153214321502194603210
private theorem box21945_2_gram3_checked : box21945_2_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box21945_2_gram3_run (by decide +kernel)

def box21945_2_gram1 : Tree 12 := .split 59 0xa5867164904360727342614270424351405165414321946032402153904360726142704254328571435140515321432194603240215390435432435140515321432194603240215390436072704254324351405194603240543243514051532143215021321021535432532143212153617232515321 1 2 (64976602390912) box21945_2_gram2 box21945_2_gram3
private theorem box21945_2_gram1_checked : box21945_2_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_2_gram1_run box21945_2_gram1_left_eq box21945_2_gram1_right_eq box21945_2_gram2_checked box21945_2_gram3_checked

private def box21945_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram0_right.bind (run row21945Orientation.signs 32 0xa1868671a940813282719460a065904340519460a586a086716480726072654261427042543281328671857153718271405154214321502121303210716421303210734261425432432121303210213032106172714221303210))).map Grid.toRows)
private def box21945_2_gram4_run0 : Option (Grid 12) := box21945_2_gram4_run0Rows.map Grid.ofRows
private theorem box21945_2_gram4_run0_eq : (box21945_2_gram0_right.bind (run row21945Orientation.signs 32 0xa1868671a940813282719460a065904340519460a586a086716480726072654261427042543281328671857153718271405154214321502121303210716421303210734261425432432121303210213032106172714221303210)) = box21945_2_gram4_run0 := by decide +kernel

private def box21945_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram4_run0.bind (run row21945Orientation.signs 13 0xa1868671a940813282719460a065904340519460a586a0867164))).map Grid.toRows)
private def box21945_2_gram4_run32 : Option (Grid 12) := box21945_2_gram4_run32Rows.map Grid.ofRows
private theorem box21945_2_gram4_run32_eq : (box21945_2_gram4_run0.bind (run row21945Orientation.signs 13 0xa1868671a940813282719460a065904340519460a586a0867164)) = box21945_2_gram4_run32 := by decide +kernel

private theorem box21945_2_gram4_run : box21945_2_gram0_right.bind (run row21945Orientation.signs 45 0xa1868671a940813282719460a065904340519460a586a086716480726072654261427042543281328671857153718271405154214321502121303210716421303210734261425432432121303210213032106172714221303210) = box21945_2_gram4_run32 :=
  run_from_eq row21945Orientation.signs 32 13 0xa1868671a940813282719460a065904340519460a586a086716480726072654261427042543281328671857153718271405154214321502121303210716421303210734261425432432121303210213032106172714221303210 box21945_2_gram4_run0_eq (box21945_2_gram4_run32_eq)

private def box21945_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_2_gram4_run32 0 0 1 2 (92890618975465) false).map Grid.toRows)
private def box21945_2_gram4_left : Option (Grid 12) := box21945_2_gram4_leftRows.map Grid.ofRows
private theorem box21945_2_gram4_left_eq : splitChild? row21945Orientation.signs box21945_2_gram4_run32 0 0 1 2 (92890618975465) false = box21945_2_gram4_left := by decide +kernel

private def box21945_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_2_gram4_run32 0 0 1 2 (92890618975465) true).map Grid.toRows)
private def box21945_2_gram4_right : Option (Grid 12) := box21945_2_gram4_rightRows.map Grid.ofRows
private theorem box21945_2_gram4_right_eq : splitChild? row21945Orientation.signs box21945_2_gram4_run32 0 0 1 2 (92890618975465) true = box21945_2_gram4_right := by decide +kernel

private def box21945_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram4_left.bind (run row21945Orientation.signs 30 0xa096a9b5a05495439043a5609460a64095baa5b9a586a086a9b5a054807395439043607265427042853282714051a541542173215321432150213210))).map Grid.toRows)
private def box21945_2_gram5_run0 : Option (Grid 12) := box21945_2_gram5_run0Rows.map Grid.ofRows
private theorem box21945_2_gram5_run0_eq : (box21945_2_gram4_left.bind (run row21945Orientation.signs 30 0xa096a9b5a05495439043a5609460a64095baa5b9a586a086a9b5a054807395439043607265427042853282714051a541542173215321432150213210)) = box21945_2_gram5_run0 := by decide +kernel

private theorem box21945_2_gram5_run : box21945_2_gram4_left.bind (run row21945Orientation.signs 30 0xa096a9b5a05495439043a5609460a64095baa5b9a586a086a9b5a054807395439043607265427042853282714051a541542173215321432150213210) = box21945_2_gram5_run0 :=
  box21945_2_gram5_run0_eq

def box21945_2_gram5 : Tree 12 := .close 30 0xa096a9b5a05495439043a5609460a64095baa5b9a586a086a9b5a054807395439043607265427042853282714051a541542173215321432150213210
private theorem box21945_2_gram5_checked : box21945_2_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box21945_2_gram5_run (by decide +kernel)

private def box21945_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_2_gram4_right.bind (run row21945Orientation.signs 26 0x504240515421502154a0a56021303210a5b9a086a9b5a054957373426042753280324051a5415421732153214321502121303210))).map Grid.toRows)
private def box21945_2_gram6_run0 : Option (Grid 12) := box21945_2_gram6_run0Rows.map Grid.ofRows
private theorem box21945_2_gram6_run0_eq : (box21945_2_gram4_right.bind (run row21945Orientation.signs 26 0x504240515421502154a0a56021303210a5b9a086a9b5a054957373426042753280324051a5415421732153214321502121303210)) = box21945_2_gram6_run0 := by decide +kernel

private theorem box21945_2_gram6_run : box21945_2_gram4_right.bind (run row21945Orientation.signs 26 0x504240515421502154a0a56021303210a5b9a086a9b5a054957373426042753280324051a5415421732153214321502121303210) = box21945_2_gram6_run0 :=
  box21945_2_gram6_run0_eq

def box21945_2_gram6 : Tree 12 := .close 26 0x504240515421502154a0a56021303210a5b9a086a9b5a054957373426042753280324051a5415421732153214321502121303210
private theorem box21945_2_gram6_checked : box21945_2_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box21945_2_gram6_run (by decide +kernel)

def box21945_2_gram4 : Tree 12 := .split 45 0xa1868671a940813282719460a065904340519460a586a086716480726072654261427042543281328671857153718271405154214321502121303210716421303210734261425432432121303210213032106172714221303210 1 2 (92890618975465) box21945_2_gram5 box21945_2_gram6
private theorem box21945_2_gram4_checked : box21945_2_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_2_gram4_run box21945_2_gram4_left_eq box21945_2_gram4_right_eq box21945_2_gram5_checked box21945_2_gram6_checked

def box21945_2_gram0 : Tree 12 := .split 5 0xa264a064706485312130 1 2 (82014935621616) box21945_2_gram1 box21945_2_gram4
private theorem box21945_2_gram0_checked : box21945_2_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_2_start = true :=
  Tree.checkToFrom_split_eq box21945_2_gram0_run box21945_2_gram0_left_eq box21945_2_gram0_right_eq box21945_2_gram1_checked box21945_2_gram4_checked

def box21945_2 : CoherenceTree 12 := .box box21945_2_gram0

theorem box21945_2_checked : box21945_2.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box21945_2_gram0)
    box21945_2_start_eq box21945_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
