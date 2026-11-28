module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box16955_7_start : Option (Grid 12) := box16955_7_startRows.map Grid.ofRows
private theorem box16955_7_start_eq : (some (angleStart row16955Pattern row16955Cuts (206743370393976, 207112806300908))) = box16955_7_start := by decide +kernel

private def box16955_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_start.bind (run row16955Orientation.signs 4 0x40212140a8b65142))).map Grid.toRows)
private def box16955_7_gram0_run0 : Option (Grid 12) := box16955_7_gram0_run0Rows.map Grid.ofRows
private theorem box16955_7_gram0_run0_eq : (box16955_7_start.bind (run row16955Orientation.signs 4 0x40212140a8b65142)) = box16955_7_gram0_run0 := by decide +kernel

private theorem box16955_7_gram0_run : box16955_7_start.bind (run row16955Orientation.signs 4 0x40212140a8b65142) = box16955_7_gram0_run0 :=
  box16955_7_gram0_run0_eq

private def box16955_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram0_run0 0 0 0 4 (68785793450538) false).map Grid.toRows)
private def box16955_7_gram0_left : Option (Grid 12) := box16955_7_gram0_leftRows.map Grid.ofRows
private theorem box16955_7_gram0_left_eq : splitChild? row16955Orientation.signs box16955_7_gram0_run0 0 0 0 4 (68785793450538) false = box16955_7_gram0_left := by decide +kernel

private def box16955_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram0_run0 0 0 0 4 (68785793450538) true).map Grid.toRows)
private def box16955_7_gram0_right : Option (Grid 12) := box16955_7_gram0_rightRows.map Grid.ofRows
private theorem box16955_7_gram0_right_eq : splitChild? row16955Orientation.signs box16955_7_gram0_run0 0 0 0 4 (68785793450538) true = box16955_7_gram0_right := by decide +kernel

private def box16955_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram0_left.bind (run row16955Orientation.signs 4 0x60727042a1867064))).map Grid.toRows)
private def box16955_7_gram1_run0 : Option (Grid 12) := box16955_7_gram1_run0Rows.map Grid.ofRows
private theorem box16955_7_gram1_run0_eq : (box16955_7_gram0_left.bind (run row16955Orientation.signs 4 0x60727042a1867064)) = box16955_7_gram1_run0 := by decide +kernel

private theorem box16955_7_gram1_run : box16955_7_gram0_left.bind (run row16955Orientation.signs 4 0x60727042a1867064) = box16955_7_gram1_run0 :=
  box16955_7_gram1_run0_eq

private def box16955_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram1_run0 0 0 0 4 (45508413924315) false).map Grid.toRows)
private def box16955_7_gram1_left : Option (Grid 12) := box16955_7_gram1_leftRows.map Grid.ofRows
private theorem box16955_7_gram1_left_eq : splitChild? row16955Orientation.signs box16955_7_gram1_run0 0 0 0 4 (45508413924315) false = box16955_7_gram1_left := by decide +kernel

private def box16955_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram1_run0 0 0 0 4 (45508413924315) true).map Grid.toRows)
private def box16955_7_gram1_right : Option (Grid 12) := box16955_7_gram1_rightRows.map Grid.ofRows
private theorem box16955_7_gram1_right_eq : splitChild? row16955Orientation.signs box16955_7_gram1_run0 0 0 0 4 (45508413924315) true = box16955_7_gram1_right := by decide +kernel

private def box16955_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram1_left.bind (run row16955Orientation.signs 4 0xa2545497a086a041))).map Grid.toRows)
private def box16955_7_gram2_run0 : Option (Grid 12) := box16955_7_gram2_run0Rows.map Grid.ofRows
private theorem box16955_7_gram2_run0_eq : (box16955_7_gram1_left.bind (run row16955Orientation.signs 4 0xa2545497a086a041)) = box16955_7_gram2_run0 := by decide +kernel

private theorem box16955_7_gram2_run : box16955_7_gram1_left.bind (run row16955Orientation.signs 4 0xa2545497a086a041) = box16955_7_gram2_run0 :=
  box16955_7_gram2_run0_eq

private def box16955_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram2_run0 0 0 0 4 (33869724161203) false).map Grid.toRows)
private def box16955_7_gram2_left : Option (Grid 12) := box16955_7_gram2_leftRows.map Grid.ofRows
private theorem box16955_7_gram2_left_eq : splitChild? row16955Orientation.signs box16955_7_gram2_run0 0 0 0 4 (33869724161203) false = box16955_7_gram2_left := by decide +kernel

private def box16955_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram2_run0 0 0 0 4 (33869724161203) true).map Grid.toRows)
private def box16955_7_gram2_right : Option (Grid 12) := box16955_7_gram2_rightRows.map Grid.ofRows
private theorem box16955_7_gram2_right_eq : splitChild? row16955Orientation.signs box16955_7_gram2_run0 0 0 0 4 (33869724161203) true = box16955_7_gram2_right := by decide +kernel

private def box16955_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram2_left.bind (run row16955Orientation.signs 32 0xb0a4a05454a350a2a352a342a042b4909460a2405420a0b6b0a6b08650a4b083a2538072a342a042b386a2537042604254328271a341a34063403240a14021404310))).map Grid.toRows)
private def box16955_7_gram3_run0 : Option (Grid 12) := box16955_7_gram3_run0Rows.map Grid.ofRows
private theorem box16955_7_gram3_run0_eq : (box16955_7_gram2_left.bind (run row16955Orientation.signs 32 0xb0a4a05454a350a2a352a342a042b4909460a2405420a0b6b0a6b08650a4b083a2538072a342a042b386a2537042604254328271a341a34063403240a14021404310)) = box16955_7_gram3_run0 := by decide +kernel

private def box16955_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram3_run0.bind (run row16955Orientation.signs 1 0xb0a4))).map Grid.toRows)
private def box16955_7_gram3_run32 : Option (Grid 12) := box16955_7_gram3_run32Rows.map Grid.ofRows
private theorem box16955_7_gram3_run32_eq : (box16955_7_gram3_run0.bind (run row16955Orientation.signs 1 0xb0a4)) = box16955_7_gram3_run32 := by decide +kernel

private theorem box16955_7_gram3_run : box16955_7_gram2_left.bind (run row16955Orientation.signs 33 0xb0a4a05454a350a2a352a342a042b4909460a2405420a0b6b0a6b08650a4b083a2538072a342a042b386a2537042604254328271a341a34063403240a14021404310) = box16955_7_gram3_run32 :=
  run_from_eq row16955Orientation.signs 32 1 0xb0a4a05454a350a2a352a342a042b4909460a2405420a0b6b0a6b08650a4b083a2538072a342a042b386a2537042604254328271a341a34063403240a14021404310 box16955_7_gram3_run0_eq (box16955_7_gram3_run32_eq)

def box16955_7_gram3 : Tree 12 := .close 33 0xb0a4a05454a350a2a352a342a042b4909460a2405420a0b6b0a6b08650a4b083a2538072a342a042b386a2537042604254328271a341a34063403240a14021404310
private theorem box16955_7_gram3_checked : box16955_7_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_7_gram3_run (by decide +kernel)

private def box16955_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram2_right.bind (run row16955Orientation.signs 17 0xa253a243a382a342a8328271a321a340a186a254714261425432a341324021404310))).map Grid.toRows)
private def box16955_7_gram4_run0 : Option (Grid 12) := box16955_7_gram4_run0Rows.map Grid.ofRows
private theorem box16955_7_gram4_run0_eq : (box16955_7_gram2_right.bind (run row16955Orientation.signs 17 0xa253a243a382a342a8328271a321a340a186a254714261425432a341324021404310)) = box16955_7_gram4_run0 := by decide +kernel

private theorem box16955_7_gram4_run : box16955_7_gram2_right.bind (run row16955Orientation.signs 17 0xa253a243a382a342a8328271a321a340a186a254714261425432a341324021404310) = box16955_7_gram4_run0 :=
  box16955_7_gram4_run0_eq

def box16955_7_gram4 : Tree 12 := .close 17 0xa253a243a382a342a8328271a321a340a186a254714261425432a341324021404310
private theorem box16955_7_gram4_checked : box16955_7_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_7_gram4_run (by decide +kernel)

def box16955_7_gram2 : Tree 12 := .split 4 0xa2545497a086a041 0 4 (33869724161203) box16955_7_gram3 box16955_7_gram4
private theorem box16955_7_gram2_checked : box16955_7_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_7_gram2_run box16955_7_gram2_left_eq box16955_7_gram2_right_eq box16955_7_gram3_checked box16955_7_gram4_checked

private def box16955_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram1_right.bind (run row16955Orientation.signs 32 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b342813282719760946092605497b2957164b493b56392439043614285216590976094609260904350438572617260726542634270425432513282719460324021404310))).map Grid.toRows)
private def box16955_7_gram5_run0 : Option (Grid 12) := box16955_7_gram5_run0Rows.map Grid.ofRows
private theorem box16955_7_gram5_run0_eq : (box16955_7_gram1_right.bind (run row16955Orientation.signs 32 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b342813282719760946092605497b2957164b493b56392439043614285216590976094609260904350438572617260726542634270425432513282719460324021404310)) = box16955_7_gram5_run0 := by decide +kernel

private def box16955_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram5_run0.bind (run row16955Orientation.signs 32 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b3428132))).map Grid.toRows)
private def box16955_7_gram5_run32 : Option (Grid 12) := box16955_7_gram5_run32Rows.map Grid.ofRows
private theorem box16955_7_gram5_run32_eq : (box16955_7_gram5_run0.bind (run row16955Orientation.signs 32 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b3428132)) = box16955_7_gram5_run32 := by decide +kernel

private def box16955_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram5_run32.bind (run row16955Orientation.signs 17 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b563))).map Grid.toRows)
private def box16955_7_gram5_run64 : Option (Grid 12) := box16955_7_gram5_run64Rows.map Grid.ofRows
private theorem box16955_7_gram5_run64_eq : (box16955_7_gram5_run32.bind (run row16955Orientation.signs 17 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b563)) = box16955_7_gram5_run64 := by decide +kernel

private theorem box16955_7_gram5_run : box16955_7_gram1_right.bind (run row16955Orientation.signs 81 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b342813282719760946092605497b2957164b493b56392439043614285216590976094609260904350438572617260726542634270425432513282719460324021404310) = box16955_7_gram5_run64 :=
  run_from_eq row16955Orientation.signs 32 49 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b342813282719760946092605497b2957164b493b56392439043614285216590976094609260904350438572617260726542634270425432513282719460324021404310 box16955_7_gram5_run0_eq (run_from_eq row16955Orientation.signs 32 17 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b3428132 box16955_7_gram5_run32_eq (box16955_7_gram5_run64_eq))

def box16955_7_gram5 : Tree 12 := .close 81 0x82a4a25484b2b48284728432827154bab48782b6b586b795b29585a4b583b283b5638472b3428532843281328271659082b6b29585a4b493b283b56392435043b34284328132847182716590946092605497b295b493b563924390435043b342813282719760946092605497b2957164b493b56392439043614285216590976094609260904350438572617260726542634270425432513282719460324021404310
private theorem box16955_7_gram5_checked : box16955_7_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_7_gram5_run (by decide +kernel)

def box16955_7_gram1 : Tree 12 := .split 4 0x60727042a1867064 0 4 (45508413924315) box16955_7_gram2 box16955_7_gram5
private theorem box16955_7_gram1_checked : box16955_7_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_7_gram1_run box16955_7_gram1_left_eq box16955_7_gram1_right_eq box16955_7_gram2_checked box16955_7_gram5_checked

private def box16955_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram0_right.bind (run row16955Orientation.signs 18 0x71646142402197602140b397607273427042402132402140431070646172604240212140))).map Grid.toRows)
private def box16955_7_gram6_run0 : Option (Grid 12) := box16955_7_gram6_run0Rows.map Grid.ofRows
private theorem box16955_7_gram6_run0_eq : (box16955_7_gram0_right.bind (run row16955Orientation.signs 18 0x71646142402197602140b397607273427042402132402140431070646172604240212140)) = box16955_7_gram6_run0 := by decide +kernel

private theorem box16955_7_gram6_run : box16955_7_gram0_right.bind (run row16955Orientation.signs 18 0x71646142402197602140b397607273427042402132402140431070646172604240212140) = box16955_7_gram6_run0 :=
  box16955_7_gram6_run0_eq

private def box16955_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram6_run0 0 0 0 4 (86075473384303) false).map Grid.toRows)
private def box16955_7_gram6_left : Option (Grid 12) := box16955_7_gram6_leftRows.map Grid.ofRows
private theorem box16955_7_gram6_left_eq : splitChild? row16955Orientation.signs box16955_7_gram6_run0 0 0 0 4 (86075473384303) false = box16955_7_gram6_left := by decide +kernel

private def box16955_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_7_gram6_run0 0 0 0 4 (86075473384303) true).map Grid.toRows)
private def box16955_7_gram6_right : Option (Grid 12) := box16955_7_gram6_rightRows.map Grid.ofRows
private theorem box16955_7_gram6_right_eq : splitChild? row16955Orientation.signs box16955_7_gram6_run0 0 0 0 4 (86075473384303) true = box16955_7_gram6_right := by decide +kernel

private def box16955_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram6_left.bind (run row16955Orientation.signs 18 0x32b8b397b386b795b295b283b56392436542734263425432827194606340324021404310))).map Grid.toRows)
private def box16955_7_gram7_run0 : Option (Grid 12) := box16955_7_gram7_run0Rows.map Grid.ofRows
private theorem box16955_7_gram7_run0_eq : (box16955_7_gram6_left.bind (run row16955Orientation.signs 18 0x32b8b397b386b795b295b283b56392436542734263425432827194606340324021404310)) = box16955_7_gram7_run0 := by decide +kernel

private theorem box16955_7_gram7_run : box16955_7_gram6_left.bind (run row16955Orientation.signs 18 0x32b8b397b386b795b295b283b56392436542734263425432827194606340324021404310) = box16955_7_gram7_run0 :=
  box16955_7_gram7_run0_eq

def box16955_7_gram7 : Tree 12 := .close 18 0x32b8b397b386b795b295b283b56392436542734263425432827194606340324021404310
private theorem box16955_7_gram7_checked : box16955_7_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box16955_7_gram7_run (by decide +kernel)

private def box16955_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_7_gram6_right.bind (run row16955Orientation.signs 14 0x32b8b396b386b2959254b283b5639243827194606340324021404310))).map Grid.toRows)
private def box16955_7_gram8_run0 : Option (Grid 12) := box16955_7_gram8_run0Rows.map Grid.ofRows
private theorem box16955_7_gram8_run0_eq : (box16955_7_gram6_right.bind (run row16955Orientation.signs 14 0x32b8b396b386b2959254b283b5639243827194606340324021404310)) = box16955_7_gram8_run0 := by decide +kernel

private theorem box16955_7_gram8_run : box16955_7_gram6_right.bind (run row16955Orientation.signs 14 0x32b8b396b386b2959254b283b5639243827194606340324021404310) = box16955_7_gram8_run0 :=
  box16955_7_gram8_run0_eq

def box16955_7_gram8 : Tree 12 := .close 14 0x32b8b396b386b2959254b283b5639243827194606340324021404310
private theorem box16955_7_gram8_checked : box16955_7_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box16955_7_gram8_run (by decide +kernel)

def box16955_7_gram6 : Tree 12 := .split 18 0x71646142402197602140b397607273427042402132402140431070646172604240212140 0 4 (86075473384303) box16955_7_gram7 box16955_7_gram8
private theorem box16955_7_gram6_checked : box16955_7_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_7_gram6_run box16955_7_gram6_left_eq box16955_7_gram6_right_eq box16955_7_gram7_checked box16955_7_gram8_checked

def box16955_7_gram0 : Tree 12 := .split 4 0x40212140a8b65142 0 4 (68785793450538) box16955_7_gram1 box16955_7_gram6
private theorem box16955_7_gram0_checked : box16955_7_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_7_start = true :=
  Tree.checkToFrom_split_eq box16955_7_gram0_run box16955_7_gram0_left_eq box16955_7_gram0_right_eq box16955_7_gram1_checked box16955_7_gram6_checked

def box16955_7 : CoherenceTree 12 := .box box16955_7_gram0

theorem box16955_7_checked : box16955_7.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box16955_7_gram0)
    box16955_7_start_eq box16955_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
