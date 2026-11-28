module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box21945_5_start : Option (Grid 12) := box21945_5_startRows.map Grid.ofRows
private theorem box21945_5_start_eq : (some (angleStart row21945Pattern row21945Cuts (207851678114774, 208221114021707))) = box21945_5_start := by decide +kernel

private def box21945_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_start.bind (run row21945Orientation.signs 7 0x2130321070642153438173518531))).map Grid.toRows)
private def box21945_5_gram0_run0 : Option (Grid 12) := box21945_5_gram0_run0Rows.map Grid.ofRows
private theorem box21945_5_gram0_run0_eq : (box21945_5_start.bind (run row21945Orientation.signs 7 0x2130321070642153438173518531)) = box21945_5_gram0_run0 := by decide +kernel

private theorem box21945_5_gram0_run : box21945_5_start.bind (run row21945Orientation.signs 7 0x2130321070642153438173518531) = box21945_5_gram0_run0 :=
  box21945_5_gram0_run0_eq

private def box21945_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_5_gram0_run0 0 0 1 2 (85260575249924) false).map Grid.toRows)
private def box21945_5_gram0_left : Option (Grid 12) := box21945_5_gram0_leftRows.map Grid.ofRows
private theorem box21945_5_gram0_left_eq : splitChild? row21945Orientation.signs box21945_5_gram0_run0 0 0 1 2 (85260575249924) false = box21945_5_gram0_left := by decide +kernel

private def box21945_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_5_gram0_run0 0 0 1 2 (85260575249924) true).map Grid.toRows)
private def box21945_5_gram0_right : Option (Grid 12) := box21945_5_gram0_rightRows.map Grid.ofRows
private theorem box21945_5_gram0_right_eq : splitChild? row21945Orientation.signs box21945_5_gram0_run0 0 0 1 2 (85260575249924) true = box21945_5_gram0_right := by decide +kernel

private def box21945_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram0_left.bind (run row21945Orientation.signs 32 0x904360727042857143519460a086a065716490434051654150219460a586a0868073904360727342614270428532543285715371827143514051654143219460321071642153607273426142704254325371435140513210716421537342614254325321432150212153617232515321))).map Grid.toRows)
private def box21945_5_gram1_run0 : Option (Grid 12) := box21945_5_gram1_run0Rows.map Grid.ofRows
private theorem box21945_5_gram1_run0_eq : (box21945_5_gram0_left.bind (run row21945Orientation.signs 32 0x904360727042857143519460a086a065716490434051654150219460a586a0868073904360727342614270428532543285715371827143514051654143219460321071642153607273426142704254325371435140513210716421537342614254325321432150212153617232515321)) = box21945_5_gram1_run0 := by decide +kernel

private def box21945_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram1_run0.bind (run row21945Orientation.signs 24 0x904360727042857143519460a086a065716490434051654150219460a586a08680739043607273426142704285325432))).map Grid.toRows)
private def box21945_5_gram1_run32 : Option (Grid 12) := box21945_5_gram1_run32Rows.map Grid.ofRows
private theorem box21945_5_gram1_run32_eq : (box21945_5_gram1_run0.bind (run row21945Orientation.signs 24 0x904360727042857143519460a086a065716490434051654150219460a586a08680739043607273426142704285325432)) = box21945_5_gram1_run32 := by decide +kernel

private theorem box21945_5_gram1_run : box21945_5_gram0_left.bind (run row21945Orientation.signs 56 0x904360727042857143519460a086a065716490434051654150219460a586a0868073904360727342614270428532543285715371827143514051654143219460321071642153607273426142704254325371435140513210716421537342614254325321432150212153617232515321) = box21945_5_gram1_run32 :=
  run_from_eq row21945Orientation.signs 32 24 0x904360727042857143519460a086a065716490434051654150219460a586a0868073904360727342614270428532543285715371827143514051654143219460321071642153607273426142704254325371435140513210716421537342614254325321432150212153617232515321 box21945_5_gram1_run0_eq (box21945_5_gram1_run32_eq)

private def box21945_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_5_gram1_run32 0 0 1 2 (70064985687934) false).map Grid.toRows)
private def box21945_5_gram1_left : Option (Grid 12) := box21945_5_gram1_leftRows.map Grid.ofRows
private theorem box21945_5_gram1_left_eq : splitChild? row21945Orientation.signs box21945_5_gram1_run32 0 0 1 2 (70064985687934) false = box21945_5_gram1_left := by decide +kernel

private def box21945_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_5_gram1_run32 0 0 1 2 (70064985687934) true).map Grid.toRows)
private def box21945_5_gram1_right : Option (Grid 12) := box21945_5_gram1_rightRows.map Grid.ofRows
private theorem box21945_5_gram1_right_eq : splitChild? row21945Orientation.signs box21945_5_gram1_run32 0 0 1 2 (70064985687934) true = box21945_5_gram1_right := by decide +kernel

private def box21945_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram1_left.bind (run row21945Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21945_5_gram2_run0 : Option (Grid 12) := box21945_5_gram2_run0Rows.map Grid.ofRows
private theorem box21945_5_gram2_run0_eq : (box21945_5_gram1_left.bind (run row21945Orientation.signs 2 0x31203251)) = box21945_5_gram2_run0 := by decide +kernel

private theorem box21945_5_gram2_run : box21945_5_gram1_left.bind (run row21945Orientation.signs 2 0x31203251) = box21945_5_gram2_run0 :=
  box21945_5_gram2_run0_eq

def box21945_5_gram2 : Tree 12 := .close 2 0x31203251
private theorem box21945_5_gram2_checked : box21945_5_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_5_gram2_run (by decide +kernel)

private def box21945_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram1_right.bind (run row21945Orientation.signs 32 0x6052659095baa5b9a586a9b59543904385328671857182719460a94095baa5b9a586a086a9b5a06595439043853275328132803286718571827165419460a9409510a5b9a586a086a065a9747164a7439543914390436072654273426142704285327532803282714051542153214321502197609460a9403210))).map Grid.toRows)
private def box21945_5_gram3_run0 : Option (Grid 12) := box21945_5_gram3_run0Rows.map Grid.ofRows
private theorem box21945_5_gram3_run0_eq : (box21945_5_gram1_right.bind (run row21945Orientation.signs 32 0x6052659095baa5b9a586a9b59543904385328671857182719460a94095baa5b9a586a086a9b5a06595439043853275328132803286718571827165419460a9409510a5b9a586a086a065a9747164a7439543914390436072654273426142704285327532803282714051542153214321502197609460a9403210)) = box21945_5_gram3_run0 := by decide +kernel

private def box21945_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram3_run0.bind (run row21945Orientation.signs 29 0x6052659095baa5b9a586a9b59543904385328671857182719460a94095baa5b9a586a086a9b5a065954390438532753281328032867185718271))).map Grid.toRows)
private def box21945_5_gram3_run32 : Option (Grid 12) := box21945_5_gram3_run32Rows.map Grid.ofRows
private theorem box21945_5_gram3_run32_eq : (box21945_5_gram3_run0.bind (run row21945Orientation.signs 29 0x6052659095baa5b9a586a9b59543904385328671857182719460a94095baa5b9a586a086a9b5a065954390438532753281328032867185718271)) = box21945_5_gram3_run32 := by decide +kernel

private theorem box21945_5_gram3_run : box21945_5_gram1_right.bind (run row21945Orientation.signs 61 0x6052659095baa5b9a586a9b59543904385328671857182719460a94095baa5b9a586a086a9b5a06595439043853275328132803286718571827165419460a9409510a5b9a586a086a065a9747164a7439543914390436072654273426142704285327532803282714051542153214321502197609460a9403210) = box21945_5_gram3_run32 :=
  run_from_eq row21945Orientation.signs 32 29 0x6052659095baa5b9a586a9b59543904385328671857182719460a94095baa5b9a586a086a9b5a06595439043853275328132803286718571827165419460a9409510a5b9a586a086a065a9747164a7439543914390436072654273426142704285327532803282714051542153214321502197609460a9403210 box21945_5_gram3_run0_eq (box21945_5_gram3_run32_eq)

def box21945_5_gram3 : Tree 12 := .close 61 0x6052659095baa5b9a586a9b59543904385328671857182719460a94095baa5b9a586a086a9b5a06595439043853275328132803286718571827165419460a9409510a5b9a586a086a065a9747164a7439543914390436072654273426142704285327532803282714051542153214321502197609460a9403210
private theorem box21945_5_gram3_checked : box21945_5_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box21945_5_gram3_run (by decide +kernel)

def box21945_5_gram1 : Tree 12 := .split 56 0x904360727042857143519460a086a065716490434051654150219460a586a0868073904360727342614270428532543285715371827143514051654143219460321071642153607273426142704254325371435140513210716421537342614254325321432150212153617232515321 1 2 (70064985687934) box21945_5_gram2 box21945_5_gram3
private theorem box21945_5_gram1_checked : box21945_5_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_5_gram1_run box21945_5_gram1_left_eq box21945_5_gram1_right_eq box21945_5_gram2_checked box21945_5_gram3_checked

private def box21945_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram0_right.bind (run row21945Orientation.signs 28 0x9760946091639043432194602130321063726072614270424051542173215021213032102130321021303210617271425432432121303210))).map Grid.toRows)
private def box21945_5_gram4_run0 : Option (Grid 12) := box21945_5_gram4_run0Rows.map Grid.ofRows
private theorem box21945_5_gram4_run0_eq : (box21945_5_gram0_right.bind (run row21945Orientation.signs 28 0x9760946091639043432194602130321063726072614270424051542173215021213032102130321021303210617271425432432121303210)) = box21945_5_gram4_run0 := by decide +kernel

private theorem box21945_5_gram4_run : box21945_5_gram0_right.bind (run row21945Orientation.signs 28 0x9760946091639043432194602130321063726072614270424051542173215021213032102130321021303210617271425432432121303210) = box21945_5_gram4_run0 :=
  box21945_5_gram4_run0_eq

private def box21945_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_5_gram4_run0 0 0 1 2 (95201123075214) false).map Grid.toRows)
private def box21945_5_gram4_left : Option (Grid 12) := box21945_5_gram4_leftRows.map Grid.ofRows
private theorem box21945_5_gram4_left_eq : splitChild? row21945Orientation.signs box21945_5_gram4_run0 0 0 1 2 (95201123075214) false = box21945_5_gram4_left := by decide +kernel

private def box21945_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_5_gram4_run0 0 0 1 2 (95201123075214) true).map Grid.toRows)
private def box21945_5_gram4_right : Option (Grid 12) := box21945_5_gram4_rightRows.map Grid.ofRows
private theorem box21945_5_gram4_right_eq : splitChild? row21945Orientation.signs box21945_5_gram4_run0 0 0 1 2 (95201123075214) true = box21945_5_gram4_right := by decide +kernel

private def box21945_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram4_left.bind (run row21945Orientation.signs 32 0xa5b9a586a9b5a974954386719571857165719760a5609460a640a086a784716484939173807390436072654273426142704275328432813298718671827140518231542173215321432150213210))).map Grid.toRows)
private def box21945_5_gram5_run0 : Option (Grid 12) := box21945_5_gram5_run0Rows.map Grid.ofRows
private theorem box21945_5_gram5_run0_eq : (box21945_5_gram4_left.bind (run row21945Orientation.signs 32 0xa5b9a586a9b5a974954386719571857165719760a5609460a640a086a784716484939173807390436072654273426142704275328432813298718671827140518231542173215321432150213210)) = box21945_5_gram5_run0 := by decide +kernel

private def box21945_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram5_run0.bind (run row21945Orientation.signs 7 0xa5b9a586a9b5a974954386719571))).map Grid.toRows)
private def box21945_5_gram5_run32 : Option (Grid 12) := box21945_5_gram5_run32Rows.map Grid.ofRows
private theorem box21945_5_gram5_run32_eq : (box21945_5_gram5_run0.bind (run row21945Orientation.signs 7 0xa5b9a586a9b5a974954386719571)) = box21945_5_gram5_run32 := by decide +kernel

private theorem box21945_5_gram5_run : box21945_5_gram4_left.bind (run row21945Orientation.signs 39 0xa5b9a586a9b5a974954386719571857165719760a5609460a640a086a784716484939173807390436072654273426142704275328432813298718671827140518231542173215321432150213210) = box21945_5_gram5_run32 :=
  run_from_eq row21945Orientation.signs 32 7 0xa5b9a586a9b5a974954386719571857165719760a5609460a640a086a784716484939173807390436072654273426142704275328432813298718671827140518231542173215321432150213210 box21945_5_gram5_run0_eq (box21945_5_gram5_run32_eq)

def box21945_5_gram5 : Tree 12 := .close 39 0xa5b9a586a9b5a974954386719571857165719760a5609460a640a086a784716484939173807390436072654273426142704275328432813298718671827140518231542173215321432150213210
private theorem box21945_5_gram5_checked : box21945_5_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box21945_5_gram5_run (by decide +kernel)

private def box21945_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram4_right.bind (run row21945Orientation.signs 32 0x4165659363725371732153212130321095baa5b9a586a9b58675a974a574a57395738573a74365726542a34273427142614275328531542173215321432121303210))).map Grid.toRows)
private def box21945_5_gram6_run0 : Option (Grid 12) := box21945_5_gram6_run0Rows.map Grid.ofRows
private theorem box21945_5_gram6_run0_eq : (box21945_5_gram4_right.bind (run row21945Orientation.signs 32 0x4165659363725371732153212130321095baa5b9a586a9b58675a974a574a57395738573a74365726542a34273427142614275328531542173215321432121303210)) = box21945_5_gram6_run0 := by decide +kernel

private def box21945_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_5_gram6_run0.bind (run row21945Orientation.signs 1 0x4165))).map Grid.toRows)
private def box21945_5_gram6_run32 : Option (Grid 12) := box21945_5_gram6_run32Rows.map Grid.ofRows
private theorem box21945_5_gram6_run32_eq : (box21945_5_gram6_run0.bind (run row21945Orientation.signs 1 0x4165)) = box21945_5_gram6_run32 := by decide +kernel

private theorem box21945_5_gram6_run : box21945_5_gram4_right.bind (run row21945Orientation.signs 33 0x4165659363725371732153212130321095baa5b9a586a9b58675a974a574a57395738573a74365726542a34273427142614275328531542173215321432121303210) = box21945_5_gram6_run32 :=
  run_from_eq row21945Orientation.signs 32 1 0x4165659363725371732153212130321095baa5b9a586a9b58675a974a574a57395738573a74365726542a34273427142614275328531542173215321432121303210 box21945_5_gram6_run0_eq (box21945_5_gram6_run32_eq)

def box21945_5_gram6 : Tree 12 := .close 33 0x4165659363725371732153212130321095baa5b9a586a9b58675a974a574a57395738573a74365726542a34273427142614275328531542173215321432121303210
private theorem box21945_5_gram6_checked : box21945_5_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box21945_5_gram6_run (by decide +kernel)

def box21945_5_gram4 : Tree 12 := .split 28 0x9760946091639043432194602130321063726072614270424051542173215021213032102130321021303210617271425432432121303210 1 2 (95201123075214) box21945_5_gram5 box21945_5_gram6
private theorem box21945_5_gram4_checked : box21945_5_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_5_gram4_run box21945_5_gram4_left_eq box21945_5_gram4_right_eq box21945_5_gram5_checked box21945_5_gram6_checked

def box21945_5_gram0 : Tree 12 := .split 7 0x2130321070642153438173518531 1 2 (85260575249924) box21945_5_gram1 box21945_5_gram4
private theorem box21945_5_gram0_checked : box21945_5_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_5_start = true :=
  Tree.checkToFrom_split_eq box21945_5_gram0_run box21945_5_gram0_left_eq box21945_5_gram0_right_eq box21945_5_gram1_checked box21945_5_gram4_checked

def box21945_5 : CoherenceTree 12 := .box box21945_5_gram0

theorem box21945_5_checked : box21945_5.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21945_5_gram0)
    box21945_5_start_eq box21945_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
