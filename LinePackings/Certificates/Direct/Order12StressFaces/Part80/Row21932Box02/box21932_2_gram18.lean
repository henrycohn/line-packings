module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box02.Bounds

/-! # Gram checks for row 21932 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram17_left.bind (run row21932Orientation.signs 10 0x3210215343817051842153215021215382713251))).map Grid.toRows)
private def box21932_2_gram18_run0 : Option (Grid 12) := box21932_2_gram18_run0Rows.map Grid.ofRows
private theorem box21932_2_gram18_run0_eq : (box21932_2_gram17_left.bind (run row21932Orientation.signs 10 0x3210215343817051842153215021215382713251)) = box21932_2_gram18_run0 := by decide +kernel

private theorem box21932_2_gram18_run : box21932_2_gram17_left.bind (run row21932Orientation.signs 10 0x3210215343817051842153215021215382713251) = box21932_2_gram18_run0 :=
  box21932_2_gram18_run0_eq

private def box21932_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram18_run0 0 0 2 4 (-82748522953620) false).map Grid.toRows)
private def box21932_2_gram18_left : Option (Grid 12) := box21932_2_gram18_leftRows.map Grid.ofRows
private theorem box21932_2_gram18_left_eq : splitChild? row21932Orientation.signs box21932_2_gram18_run0 0 0 2 4 (-82748522953620) false = box21932_2_gram18_left := by decide +kernel

private def box21932_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram18_run0 0 0 2 4 (-82748522953620) true).map Grid.toRows)
private def box21932_2_gram18_right : Option (Grid 12) := box21932_2_gram18_rightRows.map Grid.ofRows
private theorem box21932_2_gram18_right_eq : splitChild? row21932Orientation.signs box21932_2_gram18_run0 0 0 2 4 (-82748522953620) true = box21932_2_gram18_right := by decide +kernel

private def box21932_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram18_left.bind (run row21932Orientation.signs 9 0x946071646142617260727642704254324321))).map Grid.toRows)
private def box21932_2_gram19_run0 : Option (Grid 12) := box21932_2_gram19_run0Rows.map Grid.ofRows
private theorem box21932_2_gram19_run0_eq : (box21932_2_gram18_left.bind (run row21932Orientation.signs 9 0x946071646142617260727642704254324321)) = box21932_2_gram19_run0 := by decide +kernel

private theorem box21932_2_gram19_run : box21932_2_gram18_left.bind (run row21932Orientation.signs 9 0x946071646142617260727642704254324321) = box21932_2_gram19_run0 :=
  box21932_2_gram19_run0_eq

private def box21932_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram19_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box21932_2_gram19_left : Option (Grid 12) := box21932_2_gram19_leftRows.map Grid.ofRows
private theorem box21932_2_gram19_left_eq : splitChild? row21932Orientation.signs box21932_2_gram19_run0 0 0 1 2 (62454279551934) false = box21932_2_gram19_left := by decide +kernel

private def box21932_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram19_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box21932_2_gram19_right : Option (Grid 12) := box21932_2_gram19_rightRows.map Grid.ofRows
private theorem box21932_2_gram19_right_eq : splitChild? row21932Orientation.signs box21932_2_gram19_run0 0 0 1 2 (62454279551934) true = box21932_2_gram19_right := by decide +kernel

private def box21932_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram19_left.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a58495438532843282714351542153214321a960946021303210a586a086867471642153904361726072614285328432813280328271435132514051654154315421532143217021))).map Grid.toRows)
private def box21932_2_gram20_run0 : Option (Grid 12) := box21932_2_gram20_run0Rows.map Grid.ofRows
private theorem box21932_2_gram20_run0_eq : (box21932_2_gram19_left.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a58495438532843282714351542153214321a960946021303210a586a086867471642153904361726072614285328432813280328271435132514051654154315421532143217021)) = box21932_2_gram20_run0 := by decide +kernel

private def box21932_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram20_run0.bind (run row21932Orientation.signs 7 0x95baa5b9a9b5a584954385328432))).map Grid.toRows)
private def box21932_2_gram20_run32 : Option (Grid 12) := box21932_2_gram20_run32Rows.map Grid.ofRows
private theorem box21932_2_gram20_run32_eq : (box21932_2_gram20_run0.bind (run row21932Orientation.signs 7 0x95baa5b9a9b5a584954385328432)) = box21932_2_gram20_run32 := by decide +kernel

private theorem box21932_2_gram20_run : box21932_2_gram19_left.bind (run row21932Orientation.signs 39 0x95baa5b9a9b5a58495438532843282714351542153214321a960946021303210a586a086867471642153904361726072614285328432813280328271435132514051654154315421532143217021) = box21932_2_gram20_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0x95baa5b9a9b5a58495438532843282714351542153214321a960946021303210a586a086867471642153904361726072614285328432813280328271435132514051654154315421532143217021 box21932_2_gram20_run0_eq (box21932_2_gram20_run32_eq)

def box21932_2_gram20 : Tree 12 := .close 39 0x95baa5b9a9b5a58495438532843282714351542153214321a960946021303210a586a086867471642153904361726072614285328432813280328271435132514051654154315421532143217021
private theorem box21932_2_gram20_checked : box21932_2_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram20_run (by decide +kernel)

private def box21932_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram19_right.bind (run row21932Orientation.signs 32 0x9762813282719283813298718271976281328271928381329871827197628132827173217164928361728132987182717164617297628132827192407164914361728132827194607164924361726142405154215321432150213210))).map Grid.toRows)
private def box21932_2_gram21_run0 : Option (Grid 12) := box21932_2_gram21_run0Rows.map Grid.ofRows
private theorem box21932_2_gram21_run0_eq : (box21932_2_gram19_right.bind (run row21932Orientation.signs 32 0x9762813282719283813298718271976281328271928381329871827197628132827173217164928361728132987182717164617297628132827192407164914361728132827194607164924361726142405154215321432150213210)) = box21932_2_gram21_run0 := by decide +kernel

private def box21932_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram21_run0.bind (run row21932Orientation.signs 14 0x97628132827192838132987182719762813282719283813298718271))).map Grid.toRows)
private def box21932_2_gram21_run32 : Option (Grid 12) := box21932_2_gram21_run32Rows.map Grid.ofRows
private theorem box21932_2_gram21_run32_eq : (box21932_2_gram21_run0.bind (run row21932Orientation.signs 14 0x97628132827192838132987182719762813282719283813298718271)) = box21932_2_gram21_run32 := by decide +kernel

private theorem box21932_2_gram21_run : box21932_2_gram19_right.bind (run row21932Orientation.signs 46 0x9762813282719283813298718271976281328271928381329871827197628132827173217164928361728132987182717164617297628132827192407164914361728132827194607164924361726142405154215321432150213210) = box21932_2_gram21_run32 :=
  run_from_eq row21932Orientation.signs 32 14 0x9762813282719283813298718271976281328271928381329871827197628132827173217164928361728132987182717164617297628132827192407164914361728132827194607164924361726142405154215321432150213210 box21932_2_gram21_run0_eq (box21932_2_gram21_run32_eq)

private def box21932_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram21_run32 0 0 2 4 (-93914355125242) false).map Grid.toRows)
private def box21932_2_gram21_left : Option (Grid 12) := box21932_2_gram21_leftRows.map Grid.ofRows
private theorem box21932_2_gram21_left_eq : splitChild? row21932Orientation.signs box21932_2_gram21_run32 0 0 2 4 (-93914355125242) false = box21932_2_gram21_left := by decide +kernel

private def box21932_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram21_run32 0 0 2 4 (-93914355125242) true).map Grid.toRows)
private def box21932_2_gram21_right : Option (Grid 12) := box21932_2_gram21_rightRows.map Grid.ofRows
private theorem box21932_2_gram21_right_eq : splitChild? row21932Orientation.signs box21932_2_gram21_run32 0 0 2 4 (-93914355125242) true = box21932_2_gram21_right := by decide +kernel

private def box21932_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram21_left.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5a6748693a753a3826372853275328271a94095baa5b9a586a086a9b5a674a27486939083a743954385328132803298718671957182717321a96097609460a586a086a67471648693a743a2439043867263726172607276426542a34273426142704285325421432180214021))).map Grid.toRows)
private def box21932_2_gram22_run0 : Option (Grid 12) := box21932_2_gram22_run0Rows.map Grid.ofRows
private theorem box21932_2_gram22_run0_eq : (box21932_2_gram21_left.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5a6748693a753a3826372853275328271a94095baa5b9a586a086a9b5a674a27486939083a743954385328132803298718671957182717321a96097609460a586a086a67471648693a743a2439043867263726172607276426542a34273426142704285325421432180214021)) = box21932_2_gram22_run0 := by decide +kernel

private def box21932_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram22_run0.bind (run row21932Orientation.signs 26 0x95baa5b9a586a9b5a6748693a753a3826372853275328271a94095baa5b9a586a086a9b5a674a27486939083a743954385328132))).map Grid.toRows)
private def box21932_2_gram22_run32 : Option (Grid 12) := box21932_2_gram22_run32Rows.map Grid.ofRows
private theorem box21932_2_gram22_run32_eq : (box21932_2_gram22_run0.bind (run row21932Orientation.signs 26 0x95baa5b9a586a9b5a6748693a753a3826372853275328271a94095baa5b9a586a086a9b5a674a27486939083a743954385328132)) = box21932_2_gram22_run32 := by decide +kernel

private theorem box21932_2_gram22_run : box21932_2_gram21_left.bind (run row21932Orientation.signs 58 0x95baa5b9a586a9b5a6748693a753a3826372853275328271a94095baa5b9a586a086a9b5a674a27486939083a743954385328132803298718671957182717321a96097609460a586a086a67471648693a743a2439043867263726172607276426542a34273426142704285325421432180214021) = box21932_2_gram22_run32 :=
  run_from_eq row21932Orientation.signs 32 26 0x95baa5b9a586a9b5a6748693a753a3826372853275328271a94095baa5b9a586a086a9b5a674a27486939083a743954385328132803298718671957182717321a96097609460a586a086a67471648693a743a2439043867263726172607276426542a34273426142704285325421432180214021 box21932_2_gram22_run0_eq (box21932_2_gram22_run32_eq)

def box21932_2_gram22 : Tree 12 := .close 58 0x95baa5b9a586a9b5a6748693a753a3826372853275328271a94095baa5b9a586a086a9b5a674a27486939083a743954385328132803298718671957182717321a96097609460a586a086a67471648693a743a2439043867263726172607276426542a34273426142704285325421432180214021
private theorem box21932_2_gram22_checked : box21932_2_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram22_run (by decide +kernel)

private def box21932_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram21_right.bind (run row21932Orientation.signs 32 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a27471649543904361728532843281328032867182716541a96094609510a586a0867164869390438672637260727642654273426142704285328132987182714051542143218021))).map Grid.toRows)
private def box21932_2_gram23_run0 : Option (Grid 12) := box21932_2_gram23_run0Rows.map Grid.ofRows
private theorem box21932_2_gram23_run0_eq : (box21932_2_gram21_right.bind (run row21932Orientation.signs 32 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a27471649543904361728532843281328032867182716541a96094609510a586a0867164869390438672637260727642654273426142704285328132987182714051542143218021)) = box21932_2_gram23_run0 := by decide +kernel

private def box21932_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram23_run0.bind (run row21932Orientation.signs 32 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a274716495439043))).map Grid.toRows)
private def box21932_2_gram23_run32 : Option (Grid 12) := box21932_2_gram23_run32Rows.map Grid.ofRows
private theorem box21932_2_gram23_run32_eq : (box21932_2_gram23_run0.bind (run row21932Orientation.signs 32 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a274716495439043)) = box21932_2_gram23_run32 := by decide +kernel

private def box21932_2_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram23_run32.bind (run row21932Orientation.signs 1 0xa382))).map Grid.toRows)
private def box21932_2_gram23_run64 : Option (Grid 12) := box21932_2_gram23_run64Rows.map Grid.ofRows
private theorem box21932_2_gram23_run64_eq : (box21932_2_gram23_run32.bind (run row21932Orientation.signs 1 0xa382)) = box21932_2_gram23_run64 := by decide +kernel

private theorem box21932_2_gram23_run : box21932_2_gram21_right.bind (run row21932Orientation.signs 65 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a27471649543904361728532843281328032867182716541a96094609510a586a0867164869390438672637260727642654273426142704285328132987182714051542143218021) = box21932_2_gram23_run64 :=
  run_from_eq row21932Orientation.signs 32 33 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a27471649543904361728532843281328032867182716541a96094609510a586a0867164869390438672637260727642654273426142704285328132987182714051542143218021 box21932_2_gram23_run0_eq (run_from_eq row21932Orientation.signs 32 1 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a274716495439043 box21932_2_gram23_run32_eq (box21932_2_gram23_run64_eq))

def box21932_2_gram23 : Tree 12 := .close 65 0xa382a3528271a251a541549095baa5b9a586a186a9b5a2848674a15495436172853284328132867182719460a94095baa5b9a586a086a9b58674a27471649543904361728532843281328032867182716541a96094609510a586a0867164869390438672637260727642654273426142704285328132987182714051542143218021
private theorem box21932_2_gram23_checked : box21932_2_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram23_run (by decide +kernel)

def box21932_2_gram21 : Tree 12 := .split 46 0x9762813282719283813298718271976281328271928381329871827197628132827173217164928361728132987182717164617297628132827192407164914361728132827194607164924361726142405154215321432150213210 2 4 (-93914355125242) box21932_2_gram22 box21932_2_gram23
private theorem box21932_2_gram21_checked : box21932_2_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram21_run box21932_2_gram21_left_eq box21932_2_gram21_right_eq box21932_2_gram22_checked box21932_2_gram23_checked

def box21932_2_gram19 : Tree 12 := .split 9 0x946071646142617260727642704254324321 1 2 (62454279551934) box21932_2_gram20 box21932_2_gram21
private theorem box21932_2_gram19_checked : box21932_2_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram19_run box21932_2_gram19_left_eq box21932_2_gram19_right_eq box21932_2_gram20_checked box21932_2_gram21_checked

private def box21932_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram18_right.bind (run row21932Orientation.signs 14 0x94609043946071649043614243514051617260727642704254324321))).map Grid.toRows)
private def box21932_2_gram24_run0 : Option (Grid 12) := box21932_2_gram24_run0Rows.map Grid.ofRows
private theorem box21932_2_gram24_run0_eq : (box21932_2_gram18_right.bind (run row21932Orientation.signs 14 0x94609043946071649043614243514051617260727642704254324321)) = box21932_2_gram24_run0 := by decide +kernel

private theorem box21932_2_gram24_run : box21932_2_gram18_right.bind (run row21932Orientation.signs 14 0x94609043946071649043614243514051617260727642704254324321) = box21932_2_gram24_run0 :=
  box21932_2_gram24_run0_eq

private def box21932_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram24_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box21932_2_gram24_left : Option (Grid 12) := box21932_2_gram24_leftRows.map Grid.ofRows
private theorem box21932_2_gram24_left_eq : splitChild? row21932Orientation.signs box21932_2_gram24_run0 0 0 1 2 (62454279551934) false = box21932_2_gram24_left := by decide +kernel

private def box21932_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram24_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box21932_2_gram24_right : Option (Grid 12) := box21932_2_gram24_rightRows.map Grid.ofRows
private theorem box21932_2_gram24_right_eq : splitChild? row21932Orientation.signs box21932_2_gram24_run0 0 0 1 2 (62454279551934) true = box21932_2_gram24_right := by decide +kernel

private def box21932_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram24_left.bind (run row21932Orientation.signs 32 0xa5b9a586a9b5a58486748493985395438532843282714351654154315421532143219460a94021303210a586a08686747164215380539043614285328432813280328271435132514051654154315421532143215021))).map Grid.toRows)
private def box21932_2_gram25_run0 : Option (Grid 12) := box21932_2_gram25_run0Rows.map Grid.ofRows
private theorem box21932_2_gram25_run0_eq : (box21932_2_gram24_left.bind (run row21932Orientation.signs 32 0xa5b9a586a9b5a58486748493985395438532843282714351654154315421532143219460a94021303210a586a08686747164215380539043614285328432813280328271435132514051654154315421532143215021)) = box21932_2_gram25_run0 := by decide +kernel

private def box21932_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram25_run0.bind (run row21932Orientation.signs 11 0xa5b9a586a9b5a5848674849398539543853284328271))).map Grid.toRows)
private def box21932_2_gram25_run32 : Option (Grid 12) := box21932_2_gram25_run32Rows.map Grid.ofRows
private theorem box21932_2_gram25_run32_eq : (box21932_2_gram25_run0.bind (run row21932Orientation.signs 11 0xa5b9a586a9b5a5848674849398539543853284328271)) = box21932_2_gram25_run32 := by decide +kernel

private theorem box21932_2_gram25_run : box21932_2_gram24_left.bind (run row21932Orientation.signs 43 0xa5b9a586a9b5a58486748493985395438532843282714351654154315421532143219460a94021303210a586a08686747164215380539043614285328432813280328271435132514051654154315421532143215021) = box21932_2_gram25_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0xa5b9a586a9b5a58486748493985395438532843282714351654154315421532143219460a94021303210a586a08686747164215380539043614285328432813280328271435132514051654154315421532143215021 box21932_2_gram25_run0_eq (box21932_2_gram25_run32_eq)

def box21932_2_gram25 : Tree 12 := .close 43 0xa5b9a586a9b5a58486748493985395438532843282714351654154315421532143219460a94021303210a586a08686747164215380539043614285328432813280328271435132514051654154315421532143215021
private theorem box21932_2_gram25_checked : box21932_2_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram25_run (by decide +kernel)

private def box21932_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram24_right.bind (run row21932Orientation.signs 13 0x8032946071649043614282714051654154215321432150213210))).map Grid.toRows)
private def box21932_2_gram26_run0 : Option (Grid 12) := box21932_2_gram26_run0Rows.map Grid.ofRows
private theorem box21932_2_gram26_run0_eq : (box21932_2_gram24_right.bind (run row21932Orientation.signs 13 0x8032946071649043614282714051654154215321432150213210)) = box21932_2_gram26_run0 := by decide +kernel

private theorem box21932_2_gram26_run : box21932_2_gram24_right.bind (run row21932Orientation.signs 13 0x8032946071649043614282714051654154215321432150213210) = box21932_2_gram26_run0 :=
  box21932_2_gram26_run0_eq

private def box21932_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram26_run0 0 0 2 4 (-71582690781998) false).map Grid.toRows)
private def box21932_2_gram26_left : Option (Grid 12) := box21932_2_gram26_leftRows.map Grid.ofRows
private theorem box21932_2_gram26_left_eq : splitChild? row21932Orientation.signs box21932_2_gram26_run0 0 0 2 4 (-71582690781998) false = box21932_2_gram26_left := by decide +kernel

private def box21932_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_2_gram26_run0 0 0 2 4 (-71582690781998) true).map Grid.toRows)
private def box21932_2_gram26_right : Option (Grid 12) := box21932_2_gram26_rightRows.map Grid.ofRows
private theorem box21932_2_gram26_right_eq : splitChild? row21932Orientation.signs box21932_2_gram26_run0 0 0 2 4 (-71582690781998) true = box21932_2_gram26_right := by decide +kernel

private def box21932_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram26_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a06595baa5b9a586a9b58674954385328432827165419460a9409510a586a08686747164914390436072764261427042853284328271405154214321))).map Grid.toRows)
private def box21932_2_gram27_run0 : Option (Grid 12) := box21932_2_gram27_run0Rows.map Grid.ofRows
private theorem box21932_2_gram27_run0_eq : (box21932_2_gram26_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a06595baa5b9a586a9b58674954385328432827165419460a9409510a586a08686747164914390436072764261427042853284328271405154214321)) = box21932_2_gram27_run0 := by decide +kernel

private def box21932_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram27_run0.bind (run row21932Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box21932_2_gram27_run32 : Option (Grid 12) := box21932_2_gram27_run32Rows.map Grid.ofRows
private theorem box21932_2_gram27_run32_eq : (box21932_2_gram27_run0.bind (run row21932Orientation.signs 1 0x40a9)) = box21932_2_gram27_run32 := by decide +kernel

private theorem box21932_2_gram27_run : box21932_2_gram26_left.bind (run row21932Orientation.signs 33 0x40a9a096a9b5a06595baa5b9a586a9b58674954385328432827165419460a9409510a586a08686747164914390436072764261427042853284328271405154214321) = box21932_2_gram27_run32 :=
  run_from_eq row21932Orientation.signs 32 1 0x40a9a096a9b5a06595baa5b9a586a9b58674954385328432827165419460a9409510a586a08686747164914390436072764261427042853284328271405154214321 box21932_2_gram27_run0_eq (box21932_2_gram27_run32_eq)

def box21932_2_gram27 : Tree 12 := .close 33 0x40a9a096a9b5a06595baa5b9a586a9b58674954385328432827165419460a9409510a586a08686747164914390436072764261427042853284328271405154214321
private theorem box21932_2_gram27_checked : box21932_2_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_2_gram27_run (by decide +kernel)

private def box21932_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_2_gram26_right.bind (run row21932Orientation.signs 32 0xa9b5a94095baa5b9a586a086a9b5a0658674954385328432827165419460a9409510a586a0868674716491439043607276426142704285328432543282714321))).map Grid.toRows)
private def box21932_2_gram28_run0 : Option (Grid 12) := box21932_2_gram28_run0Rows.map Grid.ofRows
private theorem box21932_2_gram28_run0_eq : (box21932_2_gram26_right.bind (run row21932Orientation.signs 32 0xa9b5a94095baa5b9a586a086a9b5a0658674954385328432827165419460a9409510a586a0868674716491439043607276426142704285328432543282714321)) = box21932_2_gram28_run0 := by decide +kernel

private theorem box21932_2_gram28_run : box21932_2_gram26_right.bind (run row21932Orientation.signs 32 0xa9b5a94095baa5b9a586a086a9b5a0658674954385328432827165419460a9409510a586a0868674716491439043607276426142704285328432543282714321) = box21932_2_gram28_run0 :=
  box21932_2_gram28_run0_eq

def box21932_2_gram28 : Tree 12 := .close 32 0xa9b5a94095baa5b9a586a086a9b5a0658674954385328432827165419460a9409510a586a0868674716491439043607276426142704285328432543282714321
private theorem box21932_2_gram28_checked : box21932_2_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box21932_2_gram28_run (by decide +kernel)

def box21932_2_gram26 : Tree 12 := .split 13 0x8032946071649043614282714051654154215321432150213210 2 4 (-71582690781998) box21932_2_gram27 box21932_2_gram28
private theorem box21932_2_gram26_checked : box21932_2_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram26_run box21932_2_gram26_left_eq box21932_2_gram26_right_eq box21932_2_gram27_checked box21932_2_gram28_checked

def box21932_2_gram24 : Tree 12 := .split 14 0x94609043946071649043614243514051617260727642704254324321 1 2 (62454279551934) box21932_2_gram25 box21932_2_gram26
private theorem box21932_2_gram24_checked : box21932_2_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box21932_2_gram24_run box21932_2_gram24_left_eq box21932_2_gram24_right_eq box21932_2_gram25_checked box21932_2_gram26_checked

def box21932_2_gram18 : Tree 12 := .split 10 0x3210215343817051842153215021215382713251 2 4 (-82748522953620) box21932_2_gram19 box21932_2_gram24
theorem box21932_2_gram18_checked : box21932_2_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box21932_2_gram18_run box21932_2_gram18_left_eq box21932_2_gram18_right_eq box21932_2_gram19_checked box21932_2_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
