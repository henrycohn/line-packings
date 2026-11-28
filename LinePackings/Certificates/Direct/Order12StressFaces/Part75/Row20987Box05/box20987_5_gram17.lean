module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.Bounds

/-! # Gram checks for row 20987 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_5_gram17_run : box20987_5_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_5_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_5_gram16_left

private def box20987_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram16_left 0 0 0 7 (81113173487890) false).map Grid.toRows)
private def box20987_5_gram17_left : Option (Grid 12) := box20987_5_gram17_leftRows.map Grid.ofRows
private theorem box20987_5_gram17_left_eq : splitChild? row20987Orientation.signs box20987_5_gram16_left 0 0 0 7 (81113173487890) false = box20987_5_gram17_left := by decide +kernel

private def box20987_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram16_left 0 0 0 7 (81113173487890) true).map Grid.toRows)
private def box20987_5_gram17_right : Option (Grid 12) := box20987_5_gram17_rightRows.map Grid.ofRows
private theorem box20987_5_gram17_right_eq : splitChild? row20987Orientation.signs box20987_5_gram16_left 0 0 0 7 (81113173487890) true = box20987_5_gram17_right := by decide +kernel

private def box20987_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram17_left.bind (run row20987Orientation.signs 3 0x754171407130))).map Grid.toRows)
private def box20987_5_gram18_run0 : Option (Grid 12) := box20987_5_gram18_run0Rows.map Grid.ofRows
private theorem box20987_5_gram18_run0_eq : (box20987_5_gram17_left.bind (run row20987Orientation.signs 3 0x754171407130)) = box20987_5_gram18_run0 := by decide +kernel

private theorem box20987_5_gram18_run : box20987_5_gram17_left.bind (run row20987Orientation.signs 3 0x754171407130) = box20987_5_gram18_run0 :=
  box20987_5_gram18_run0_eq

def box20987_5_gram18 : Tree 12 := .close 3 0x754171407130
private theorem box20987_5_gram18_checked : box20987_5_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram18_run (by decide +kernel)

private theorem box20987_5_gram19_run : box20987_5_gram17_right.bind (run row20987Orientation.signs 0 0x0) = box20987_5_gram17_right :=
  run_from_zero row20987Orientation.signs 0 box20987_5_gram17_right

private def box20987_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram17_right 0 0 0 11 (97173113807715) false).map Grid.toRows)
private def box20987_5_gram19_left : Option (Grid 12) := box20987_5_gram19_leftRows.map Grid.ofRows
private theorem box20987_5_gram19_left_eq : splitChild? row20987Orientation.signs box20987_5_gram17_right 0 0 0 11 (97173113807715) false = box20987_5_gram19_left := by decide +kernel

private def box20987_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram17_right 0 0 0 11 (97173113807715) true).map Grid.toRows)
private def box20987_5_gram19_right : Option (Grid 12) := box20987_5_gram19_rightRows.map Grid.ofRows
private theorem box20987_5_gram19_right_eq : splitChild? row20987Orientation.signs box20987_5_gram17_right 0 0 0 11 (97173113807715) true = box20987_5_gram19_right := by decide +kernel

private def box20987_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram19_left.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_5_gram20_run0 : Option (Grid 12) := box20987_5_gram20_run0Rows.map Grid.ofRows
private theorem box20987_5_gram20_run0_eq : (box20987_5_gram19_left.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_5_gram20_run0 := by decide +kernel

private theorem box20987_5_gram20_run : box20987_5_gram19_left.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_5_gram20_run0 :=
  box20987_5_gram20_run0_eq

private def box20987_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram20_run0 0 0 0 7 (106823034835555) false).map Grid.toRows)
private def box20987_5_gram20_left : Option (Grid 12) := box20987_5_gram20_leftRows.map Grid.ofRows
private theorem box20987_5_gram20_left_eq : splitChild? row20987Orientation.signs box20987_5_gram20_run0 0 0 0 7 (106823034835555) false = box20987_5_gram20_left := by decide +kernel

private def box20987_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram20_run0 0 0 0 7 (106823034835555) true).map Grid.toRows)
private def box20987_5_gram20_right : Option (Grid 12) := box20987_5_gram20_rightRows.map Grid.ofRows
private theorem box20987_5_gram20_right_eq : splitChild? row20987Orientation.signs box20987_5_gram20_run0 0 0 0 7 (106823034835555) true = box20987_5_gram20_right := by decide +kernel

private def box20987_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram20_left.bind (run row20987Orientation.signs 32 0x98a6987596756574987386738573864398719671937187b07640634085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140657450747354715470545041b470547076407540b4305471537150717541b370734071407130))).map Grid.toRows)
private def box20987_5_gram21_run0 : Option (Grid 12) := box20987_5_gram21_run0Rows.map Grid.ofRows
private theorem box20987_5_gram21_run0_eq : (box20987_5_gram20_left.bind (run row20987Orientation.signs 32 0x98a6987596756574987386738573864398719671937187b07640634085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140657450747354715470545041b470547076407540b4305471537150717541b370734071407130)) = box20987_5_gram21_run0 := by decide +kernel

private def box20987_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram21_run0.bind (run row20987Orientation.signs 20 0x98a6987596756574987386738573864398719671937187b07640634085b993b893b797b591b59175))).map Grid.toRows)
private def box20987_5_gram21_run32 : Option (Grid 12) := box20987_5_gram21_run32Rows.map Grid.ofRows
private theorem box20987_5_gram21_run32_eq : (box20987_5_gram21_run0.bind (run row20987Orientation.signs 20 0x98a6987596756574987386738573864398719671937187b07640634085b993b893b797b591b59175)) = box20987_5_gram21_run32 := by decide +kernel

private theorem box20987_5_gram21_run : box20987_5_gram20_left.bind (run row20987Orientation.signs 52 0x98a6987596756574987386738573864398719671937187b07640634085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140657450747354715470545041b470547076407540b4305471537150717541b370734071407130) = box20987_5_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 20 0x98a6987596756574987386738573864398719671937187b07640634085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140657450747354715470545041b470547076407540b4305471537150717541b370734071407130 box20987_5_gram21_run0_eq (box20987_5_gram21_run32_eq)

def box20987_5_gram21 : Tree 12 := .close 52 0x98a6987596756574987386738573864398719671937187b07640634085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140657450747354715470545041b470547076407540b4305471537150717541b370734071407130
private theorem box20987_5_gram21_checked : box20987_5_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram21_run (by decide +kernel)

private def box20987_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram20_right.bind (run row20987Orientation.signs 6 0x703232707364607276406340))).map Grid.toRows)
private def box20987_5_gram22_run0 : Option (Grid 12) := box20987_5_gram22_run0Rows.map Grid.ofRows
private theorem box20987_5_gram22_run0_eq : (box20987_5_gram20_right.bind (run row20987Orientation.signs 6 0x703232707364607276406340)) = box20987_5_gram22_run0 := by decide +kernel

private theorem box20987_5_gram22_run : box20987_5_gram20_right.bind (run row20987Orientation.signs 6 0x703232707364607276406340) = box20987_5_gram22_run0 :=
  box20987_5_gram22_run0_eq

private def box20987_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram22_run0 0 0 0 11 (79034549678982) false).map Grid.toRows)
private def box20987_5_gram22_left : Option (Grid 12) := box20987_5_gram22_leftRows.map Grid.ofRows
private theorem box20987_5_gram22_left_eq : splitChild? row20987Orientation.signs box20987_5_gram22_run0 0 0 0 11 (79034549678982) false = box20987_5_gram22_left := by decide +kernel

private def box20987_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram22_run0 0 0 0 11 (79034549678982) true).map Grid.toRows)
private def box20987_5_gram22_right : Option (Grid 12) := box20987_5_gram22_rightRows.map Grid.ofRows
private theorem box20987_5_gram22_right_eq : splitChild? row20987Orientation.signs box20987_5_gram22_run0 0 0 0 11 (79034549678982) true = box20987_5_gram22_right := by decide +kernel

private def box20987_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram22_left.bind (run row20987Orientation.signs 32 0x97b1905191b5b13087b3b573b532b340947591757364b2737532502132b0b470b370b2707640b340714073646072703232b0b470b370b2707640634060727132703232b0b370b270764021306072703232b0b370b2707640b430))).map Grid.toRows)
private def box20987_5_gram23_run0 : Option (Grid 12) := box20987_5_gram23_run0Rows.map Grid.ofRows
private theorem box20987_5_gram23_run0_eq : (box20987_5_gram22_left.bind (run row20987Orientation.signs 32 0x97b1905191b5b13087b3b573b532b340947591757364b2737532502132b0b470b370b2707640b340714073646072703232b0b470b370b2707640634060727132703232b0b370b270764021306072703232b0b370b2707640b430)) = box20987_5_gram23_run0 := by decide +kernel

private def box20987_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram23_run0.bind (run row20987Orientation.signs 13 0x97b1905191b5b13087b3b573b532b340947591757364b2737532))).map Grid.toRows)
private def box20987_5_gram23_run32 : Option (Grid 12) := box20987_5_gram23_run32Rows.map Grid.ofRows
private theorem box20987_5_gram23_run32_eq : (box20987_5_gram23_run0.bind (run row20987Orientation.signs 13 0x97b1905191b5b13087b3b573b532b340947591757364b2737532)) = box20987_5_gram23_run32 := by decide +kernel

private theorem box20987_5_gram23_run : box20987_5_gram22_left.bind (run row20987Orientation.signs 45 0x97b1905191b5b13087b3b573b532b340947591757364b2737532502132b0b470b370b2707640b340714073646072703232b0b470b370b2707640634060727132703232b0b370b270764021306072703232b0b370b2707640b430) = box20987_5_gram23_run32 :=
  run_from_eq row20987Orientation.signs 32 13 0x97b1905191b5b13087b3b573b532b340947591757364b2737532502132b0b470b370b2707640b340714073646072703232b0b470b370b2707640634060727132703232b0b370b270764021306072703232b0b370b2707640b430 box20987_5_gram23_run0_eq (box20987_5_gram23_run32_eq)

private def box20987_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram23_run32 0 0 0 7 (118497004075971) false).map Grid.toRows)
private def box20987_5_gram23_left : Option (Grid 12) := box20987_5_gram23_leftRows.map Grid.ofRows
private theorem box20987_5_gram23_left_eq : splitChild? row20987Orientation.signs box20987_5_gram23_run32 0 0 0 7 (118497004075971) false = box20987_5_gram23_left := by decide +kernel

private def box20987_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram23_run32 0 0 0 7 (118497004075971) true).map Grid.toRows)
private def box20987_5_gram23_right : Option (Grid 12) := box20987_5_gram23_rightRows.map Grid.ofRows
private theorem box20987_5_gram23_right_eq : splitChild? row20987Orientation.signs box20987_5_gram23_run32 0 0 0 7 (118497004075971) true = box20987_5_gram23_right := by decide +kernel

private def box20987_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram23_left.bind (run row20987Orientation.signs 31 0x8795987597b39873857393719341982187b094b082b093b890b797b591b59275905480b3b5732173b532753294b1547153715071b470b370b27073407140))).map Grid.toRows)
private def box20987_5_gram24_run0 : Option (Grid 12) := box20987_5_gram24_run0Rows.map Grid.ofRows
private theorem box20987_5_gram24_run0_eq : (box20987_5_gram23_left.bind (run row20987Orientation.signs 31 0x8795987597b39873857393719341982187b094b082b093b890b797b591b59275905480b3b5732173b532753294b1547153715071b470b370b27073407140)) = box20987_5_gram24_run0 := by decide +kernel

private theorem box20987_5_gram24_run : box20987_5_gram23_left.bind (run row20987Orientation.signs 31 0x8795987597b39873857393719341982187b094b082b093b890b797b591b59275905480b3b5732173b532753294b1547153715071b470b370b27073407140) = box20987_5_gram24_run0 :=
  box20987_5_gram24_run0_eq

def box20987_5_gram24 : Tree 12 := .close 31 0x8795987597b39873857393719341982187b094b082b093b890b797b591b59275905480b3b5732173b532753294b1547153715071b470b370b27073407140
private theorem box20987_5_gram24_checked : box20987_5_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram24_run (by decide +kernel)

private def box20987_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram23_right.bind (run row20987Orientation.signs 32 0xb39793a6b395a375937593b4a7647364a4639753b532753297b196b194b15371934132b0b670b370b270b160b6407640b340634071406140b130a5b993b891b59175b5736072b532753270329871537132b0b470b370b270764071407320))).map Grid.toRows)
private def box20987_5_gram25_run0 : Option (Grid 12) := box20987_5_gram25_run0Rows.map Grid.ofRows
private theorem box20987_5_gram25_run0_eq : (box20987_5_gram23_right.bind (run row20987Orientation.signs 32 0xb39793a6b395a375937593b4a7647364a4639753b532753297b196b194b15371934132b0b670b370b270b160b6407640b340634071406140b130a5b993b891b59175b5736072b532753270329871537132b0b470b370b270764071407320)) = box20987_5_gram25_run0 := by decide +kernel

private def box20987_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram25_run0.bind (run row20987Orientation.signs 15 0xb39793a6b395a375937593b4a7647364a4639753b532753297b196b194b1))).map Grid.toRows)
private def box20987_5_gram25_run32 : Option (Grid 12) := box20987_5_gram25_run32Rows.map Grid.ofRows
private theorem box20987_5_gram25_run32_eq : (box20987_5_gram25_run0.bind (run row20987Orientation.signs 15 0xb39793a6b395a375937593b4a7647364a4639753b532753297b196b194b1)) = box20987_5_gram25_run32 := by decide +kernel

private theorem box20987_5_gram25_run : box20987_5_gram23_right.bind (run row20987Orientation.signs 47 0xb39793a6b395a375937593b4a7647364a4639753b532753297b196b194b15371934132b0b670b370b270b160b6407640b340634071406140b130a5b993b891b59175b5736072b532753270329871537132b0b470b370b270764071407320) = box20987_5_gram25_run32 :=
  run_from_eq row20987Orientation.signs 32 15 0xb39793a6b395a375937593b4a7647364a4639753b532753297b196b194b15371934132b0b670b370b270b160b6407640b340634071406140b130a5b993b891b59175b5736072b532753270329871537132b0b470b370b270764071407320 box20987_5_gram25_run0_eq (box20987_5_gram25_run32_eq)

def box20987_5_gram25 : Tree 12 := .close 47 0xb39793a6b395a375937593b4a7647364a4639753b532753297b196b194b15371934132b0b670b370b270b160b6407640b340634071406140b130a5b993b891b59175b5736072b532753270329871537132b0b470b370b270764071407320
private theorem box20987_5_gram25_checked : box20987_5_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box20987_5_gram25_run (by decide +kernel)

def box20987_5_gram23 : Tree 12 := .split 45 0x97b1905191b5b13087b3b573b532b340947591757364b2737532502132b0b470b370b2707640b340714073646072703232b0b470b370b2707640634060727132703232b0b370b270764021306072703232b0b370b2707640b430 0 7 (118497004075971) box20987_5_gram24 box20987_5_gram25
private theorem box20987_5_gram23_checked : box20987_5_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box20987_5_gram23_run box20987_5_gram23_left_eq box20987_5_gram23_right_eq box20987_5_gram24_checked box20987_5_gram25_checked

private def box20987_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram22_right.bind (run row20987Orientation.signs 19 0xb340b470703232b0b273b370b270b46073646072b670764063406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_5_gram26_run0 : Option (Grid 12) := box20987_5_gram26_run0Rows.map Grid.ofRows
private theorem box20987_5_gram26_run0_eq : (box20987_5_gram22_right.bind (run row20987Orientation.signs 19 0xb340b470703232b0b273b370b270b46073646072b670764063406072703232b0b370b2707640)) = box20987_5_gram26_run0 := by decide +kernel

private theorem box20987_5_gram26_run : box20987_5_gram22_right.bind (run row20987Orientation.signs 19 0xb340b470703232b0b273b370b270b46073646072b670764063406072703232b0b370b2707640) = box20987_5_gram26_run0 :=
  box20987_5_gram26_run0_eq

private def box20987_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram26_run0 0 0 0 7 (118605980571767) false).map Grid.toRows)
private def box20987_5_gram26_left : Option (Grid 12) := box20987_5_gram26_leftRows.map Grid.ofRows
private theorem box20987_5_gram26_left_eq : splitChild? row20987Orientation.signs box20987_5_gram26_run0 0 0 0 7 (118605980571767) false = box20987_5_gram26_left := by decide +kernel

private def box20987_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram26_run0 0 0 0 7 (118605980571767) true).map Grid.toRows)
private def box20987_5_gram26_right : Option (Grid 12) := box20987_5_gram26_rightRows.map Grid.ofRows
private theorem box20987_5_gram26_right_eq : splitChild? row20987Orientation.signs box20987_5_gram26_run0 0 0 0 7 (118605980571767) true = box20987_5_gram26_right := by decide +kernel

private def box20987_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram26_left.bind (run row20987Orientation.signs 26 0x8795987597b385739871937187b093b893b797b591b5917580b3b573b532753253718061b370b2703270734071406140b1307130))).map Grid.toRows)
private def box20987_5_gram27_run0 : Option (Grid 12) := box20987_5_gram27_run0Rows.map Grid.ofRows
private theorem box20987_5_gram27_run0_eq : (box20987_5_gram26_left.bind (run row20987Orientation.signs 26 0x8795987597b385739871937187b093b893b797b591b5917580b3b573b532753253718061b370b2703270734071406140b1307130)) = box20987_5_gram27_run0 := by decide +kernel

private theorem box20987_5_gram27_run : box20987_5_gram26_left.bind (run row20987Orientation.signs 26 0x8795987597b385739871937187b093b893b797b591b5917580b3b573b532753253718061b370b2703270734071406140b1307130) = box20987_5_gram27_run0 :=
  box20987_5_gram27_run0_eq

def box20987_5_gram27 : Tree 12 := .close 26 0x8795987597b385739871937187b093b893b797b591b5917580b3b573b532753253718061b370b2703270734071406140b1307130
private theorem box20987_5_gram27_checked : box20987_5_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram27_run (by decide +kernel)

private def box20987_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram26_right.bind (run row20987Orientation.signs 32 0x938798a693a69875937593b487b38573753297b196b194b198718571537187b086b032b0b370b160b640b340634071406140b13097b591b5917580b3b573b27380736072b53275327032537132b0b470b370b27076407140b13071307320))).map Grid.toRows)
private def box20987_5_gram28_run0 : Option (Grid 12) := box20987_5_gram28_run0Rows.map Grid.ofRows
private theorem box20987_5_gram28_run0_eq : (box20987_5_gram26_right.bind (run row20987Orientation.signs 32 0x938798a693a69875937593b487b38573753297b196b194b198718571537187b086b032b0b370b160b640b340634071406140b13097b591b5917580b3b573b27380736072b53275327032537132b0b470b370b27076407140b13071307320)) = box20987_5_gram28_run0 := by decide +kernel

private def box20987_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram28_run0.bind (run row20987Orientation.signs 15 0x938798a693a69875937593b487b38573753297b196b194b1987185715371))).map Grid.toRows)
private def box20987_5_gram28_run32 : Option (Grid 12) := box20987_5_gram28_run32Rows.map Grid.ofRows
private theorem box20987_5_gram28_run32_eq : (box20987_5_gram28_run0.bind (run row20987Orientation.signs 15 0x938798a693a69875937593b487b38573753297b196b194b1987185715371)) = box20987_5_gram28_run32 := by decide +kernel

private theorem box20987_5_gram28_run : box20987_5_gram26_right.bind (run row20987Orientation.signs 47 0x938798a693a69875937593b487b38573753297b196b194b198718571537187b086b032b0b370b160b640b340634071406140b13097b591b5917580b3b573b27380736072b53275327032537132b0b470b370b27076407140b13071307320) = box20987_5_gram28_run32 :=
  run_from_eq row20987Orientation.signs 32 15 0x938798a693a69875937593b487b38573753297b196b194b198718571537187b086b032b0b370b160b640b340634071406140b13097b591b5917580b3b573b27380736072b53275327032537132b0b470b370b27076407140b13071307320 box20987_5_gram28_run0_eq (box20987_5_gram28_run32_eq)

def box20987_5_gram28 : Tree 12 := .close 47 0x938798a693a69875937593b487b38573753297b196b194b198718571537187b086b032b0b370b160b640b340634071406140b13097b591b5917580b3b573b27380736072b53275327032537132b0b470b370b27076407140b13071307320
private theorem box20987_5_gram28_checked : box20987_5_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_5_gram28_run (by decide +kernel)

def box20987_5_gram26 : Tree 12 := .split 19 0xb340b470703232b0b273b370b270b46073646072b670764063406072703232b0b370b2707640 0 7 (118605980571767) box20987_5_gram27 box20987_5_gram28
private theorem box20987_5_gram26_checked : box20987_5_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram26_run box20987_5_gram26_left_eq box20987_5_gram26_right_eq box20987_5_gram27_checked box20987_5_gram28_checked

def box20987_5_gram22 : Tree 12 := .split 6 0x703232707364607276406340 0 11 (79034549678982) box20987_5_gram23 box20987_5_gram26
private theorem box20987_5_gram22_checked : box20987_5_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram22_run box20987_5_gram22_left_eq box20987_5_gram22_right_eq box20987_5_gram23_checked box20987_5_gram26_checked

def box20987_5_gram20 : Tree 12 := .split 2 0xb672b270 0 7 (106823034835555) box20987_5_gram21 box20987_5_gram22
private theorem box20987_5_gram20_checked : box20987_5_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_5_gram20_run box20987_5_gram20_left_eq box20987_5_gram20_right_eq box20987_5_gram21_checked box20987_5_gram22_checked

private def box20987_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram19_right.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_5_gram29_run0 : Option (Grid 12) := box20987_5_gram29_run0Rows.map Grid.ofRows
private theorem box20987_5_gram29_run0_eq : (box20987_5_gram19_right.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_5_gram29_run0 := by decide +kernel

private theorem box20987_5_gram29_run : box20987_5_gram19_right.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_5_gram29_run0 :=
  box20987_5_gram29_run0_eq

private def box20987_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram29_run0 0 0 0 7 (106823034835555) false).map Grid.toRows)
private def box20987_5_gram29_left : Option (Grid 12) := box20987_5_gram29_leftRows.map Grid.ofRows
private theorem box20987_5_gram29_left_eq : splitChild? row20987Orientation.signs box20987_5_gram29_run0 0 0 0 7 (106823034835555) false = box20987_5_gram29_left := by decide +kernel

private def box20987_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram29_run0 0 0 0 7 (106823034835555) true).map Grid.toRows)
private def box20987_5_gram29_right : Option (Grid 12) := box20987_5_gram29_rightRows.map Grid.ofRows
private theorem box20987_5_gram29_right_eq : splitChild? row20987Orientation.signs box20987_5_gram29_run0 0 0 0 7 (106823034835555) true = box20987_5_gram29_right := by decide +kernel

private def box20987_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram29_left.bind (run row20987Orientation.signs 32 0xb385b37585b4b58484538543537184b0b470b540714085a66574735471547054867380736543637287b18671537187b0b470547076406340b14071405074735471547054605253416570b47054707540b430b13054106574507454717541b3707640734071407130))).map Grid.toRows)
private def box20987_5_gram30_run0 : Option (Grid 12) := box20987_5_gram30_run0Rows.map Grid.ofRows
private theorem box20987_5_gram30_run0_eq : (box20987_5_gram29_left.bind (run row20987Orientation.signs 32 0xb385b37585b4b58484538543537184b0b470b540714085a66574735471547054867380736543637287b18671537187b0b470547076406340b14071405074735471547054605253416570b47054707540b430b13054106574507454717541b3707640734071407130)) = box20987_5_gram30_run0 := by decide +kernel

private def box20987_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram30_run0.bind (run row20987Orientation.signs 20 0xb385b37585b4b58484538543537184b0b470b540714085a665747354715470548673807365436372))).map Grid.toRows)
private def box20987_5_gram30_run32 : Option (Grid 12) := box20987_5_gram30_run32Rows.map Grid.ofRows
private theorem box20987_5_gram30_run32_eq : (box20987_5_gram30_run0.bind (run row20987Orientation.signs 20 0xb385b37585b4b58484538543537184b0b470b540714085a665747354715470548673807365436372)) = box20987_5_gram30_run32 := by decide +kernel

private theorem box20987_5_gram30_run : box20987_5_gram29_left.bind (run row20987Orientation.signs 52 0xb385b37585b4b58484538543537184b0b470b540714085a66574735471547054867380736543637287b18671537187b0b470547076406340b14071405074735471547054605253416570b47054707540b430b13054106574507454717541b3707640734071407130) = box20987_5_gram30_run32 :=
  run_from_eq row20987Orientation.signs 32 20 0xb385b37585b4b58484538543537184b0b470b540714085a66574735471547054867380736543637287b18671537187b0b470547076406340b14071405074735471547054605253416570b47054707540b430b13054106574507454717541b3707640734071407130 box20987_5_gram30_run0_eq (box20987_5_gram30_run32_eq)

def box20987_5_gram30 : Tree 12 := .close 52 0xb385b37585b4b58484538543537184b0b470b540714085a66574735471547054867380736543637287b18671537187b0b470547076406340b14071405074735471547054605253416570b47054707540b430b13054106574507454717541b3707640734071407130
private theorem box20987_5_gram30_checked : box20987_5_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram30_run (by decide +kernel)

private def box20987_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram29_right.bind (run row20987Orientation.signs 3 0xb27070323270))).map Grid.toRows)
private def box20987_5_gram31_run0 : Option (Grid 12) := box20987_5_gram31_run0Rows.map Grid.ofRows
private theorem box20987_5_gram31_run0_eq : (box20987_5_gram29_right.bind (run row20987Orientation.signs 3 0xb27070323270)) = box20987_5_gram31_run0 := by decide +kernel

private theorem box20987_5_gram31_run : box20987_5_gram29_right.bind (run row20987Orientation.signs 3 0xb27070323270) = box20987_5_gram31_run0 :=
  box20987_5_gram31_run0_eq

private def box20987_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram31_run0 0 0 0 11 (115311677936447) false).map Grid.toRows)
private def box20987_5_gram31_left : Option (Grid 12) := box20987_5_gram31_leftRows.map Grid.ofRows
private theorem box20987_5_gram31_left_eq : splitChild? row20987Orientation.signs box20987_5_gram31_run0 0 0 0 11 (115311677936447) false = box20987_5_gram31_left := by decide +kernel

private def box20987_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram31_run0 0 0 0 11 (115311677936447) true).map Grid.toRows)
private def box20987_5_gram31_right : Option (Grid 12) := box20987_5_gram31_rightRows.map Grid.ofRows
private theorem box20987_5_gram31_right_eq : splitChild? row20987Orientation.signs box20987_5_gram31_run0 0 0 0 11 (115311677936447) true = box20987_5_gram31_right := by decide +kernel

private def box20987_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram31_left.bind (run row20987Orientation.signs 32 0x80736072703287b132b0b670b370b2707640b1307364b273703232b0b370b2707640634073646072703232b0b370b270764073646072703232b0b370b27076406340714087b080736072703232b07640b340))).map Grid.toRows)
private def box20987_5_gram32_run0 : Option (Grid 12) := box20987_5_gram32_run0Rows.map Grid.ofRows
private theorem box20987_5_gram32_run0_eq : (box20987_5_gram31_left.bind (run row20987Orientation.signs 32 0x80736072703287b132b0b670b370b2707640b1307364b273703232b0b370b2707640634073646072703232b0b370b270764073646072703232b0b370b27076406340714087b080736072703232b07640b340)) = box20987_5_gram32_run0 := by decide +kernel

private def box20987_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram32_run0.bind (run row20987Orientation.signs 9 0x80736072703287b132b0b670b370b2707640))).map Grid.toRows)
private def box20987_5_gram32_run32 : Option (Grid 12) := box20987_5_gram32_run32Rows.map Grid.ofRows
private theorem box20987_5_gram32_run32_eq : (box20987_5_gram32_run0.bind (run row20987Orientation.signs 9 0x80736072703287b132b0b670b370b2707640)) = box20987_5_gram32_run32 := by decide +kernel

private theorem box20987_5_gram32_run : box20987_5_gram31_left.bind (run row20987Orientation.signs 41 0x80736072703287b132b0b670b370b2707640b1307364b273703232b0b370b2707640634073646072703232b0b370b270764073646072703232b0b370b27076406340714087b080736072703232b07640b340) = box20987_5_gram32_run32 :=
  run_from_eq row20987Orientation.signs 32 9 0x80736072703287b132b0b670b370b2707640b1307364b273703232b0b370b2707640634073646072703232b0b370b270764073646072703232b0b370b27076406340714087b080736072703232b07640b340 box20987_5_gram32_run0_eq (box20987_5_gram32_run32_eq)

private def box20987_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram32_run32 0 0 0 7 (118818958328685) false).map Grid.toRows)
private def box20987_5_gram32_left : Option (Grid 12) := box20987_5_gram32_leftRows.map Grid.ofRows
private theorem box20987_5_gram32_left_eq : splitChild? row20987Orientation.signs box20987_5_gram32_run32 0 0 0 7 (118818958328685) false = box20987_5_gram32_left := by decide +kernel

private def box20987_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram32_run32 0 0 0 7 (118818958328685) true).map Grid.toRows)
private def box20987_5_gram32_right : Option (Grid 12) := box20987_5_gram32_rightRows.map Grid.ofRows
private theorem box20987_5_gram32_right_eq : splitChild? row20987Orientation.signs box20987_5_gram32_run32 0 0 0 7 (118818958328685) true = box20987_5_gram32_right := by decide +kernel

private def box20987_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram32_left.bind (run row20987Orientation.signs 32 0x65a885a6a586a5846574a5738573a763846386436372547187b084b07640634085b9a486a386a764736486b380b3b6838673b5738463864363726072753287b1537184b0b670b470b3703270b4607640734063407140b1307130))).map Grid.toRows)
private def box20987_5_gram33_run0 : Option (Grid 12) := box20987_5_gram33_run0Rows.map Grid.ofRows
private theorem box20987_5_gram33_run0_eq : (box20987_5_gram32_left.bind (run row20987Orientation.signs 32 0x65a885a6a586a5846574a5738573a763846386436372547187b084b07640634085b9a486a386a764736486b380b3b6838673b5738463864363726072753287b1537184b0b670b470b3703270b4607640734063407140b1307130)) = box20987_5_gram33_run0 := by decide +kernel

private def box20987_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram33_run0.bind (run row20987Orientation.signs 13 0x65a885a6a586a5846574a5738573a763846386436372547187b0))).map Grid.toRows)
private def box20987_5_gram33_run32 : Option (Grid 12) := box20987_5_gram33_run32Rows.map Grid.ofRows
private theorem box20987_5_gram33_run32_eq : (box20987_5_gram33_run0.bind (run row20987Orientation.signs 13 0x65a885a6a586a5846574a5738573a763846386436372547187b0)) = box20987_5_gram33_run32 := by decide +kernel

private theorem box20987_5_gram33_run : box20987_5_gram32_left.bind (run row20987Orientation.signs 45 0x65a885a6a586a5846574a5738573a763846386436372547187b084b07640634085b9a486a386a764736486b380b3b6838673b5738463864363726072753287b1537184b0b670b470b3703270b4607640734063407140b1307130) = box20987_5_gram33_run32 :=
  run_from_eq row20987Orientation.signs 32 13 0x65a885a6a586a5846574a5738573a763846386436372547187b084b07640634085b9a486a386a764736486b380b3b6838673b5738463864363726072753287b1537184b0b670b470b3703270b4607640734063407140b1307130 box20987_5_gram33_run0_eq (box20987_5_gram33_run32_eq)

def box20987_5_gram33 : Tree 12 := .close 45 0x65a885a6a586a5846574a5738573a763846386436372547187b084b07640634085b9a486a386a764736486b380b3b6838673b5738463864363726072753287b1537184b0b670b470b3703270b4607640734063407140b1307130
private theorem box20987_5_gram33_checked : box20987_5_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram33_run (by decide +kernel)

private def box20987_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram32_right.bind (run row20987Orientation.signs 32 0x93b898a6937593b47364753297b196b194b19871537186b0b670b4707640b340634071406140b130b320321097b591b5917580b3b57321736072b53275327032537132b0b470b370b270b46076407140b130713021307320))).map Grid.toRows)
private def box20987_5_gram34_run0 : Option (Grid 12) := box20987_5_gram34_run0Rows.map Grid.ofRows
private theorem box20987_5_gram34_run0_eq : (box20987_5_gram32_right.bind (run row20987Orientation.signs 32 0x93b898a6937593b47364753297b196b194b19871537186b0b670b4707640b340634071406140b130b320321097b591b5917580b3b57321736072b53275327032537132b0b470b370b270b46076407140b130713021307320)) = box20987_5_gram34_run0 := by decide +kernel

private def box20987_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram34_run0.bind (run row20987Orientation.signs 12 0x93b898a6937593b47364753297b196b194b19871537186b0))).map Grid.toRows)
private def box20987_5_gram34_run32 : Option (Grid 12) := box20987_5_gram34_run32Rows.map Grid.ofRows
private theorem box20987_5_gram34_run32_eq : (box20987_5_gram34_run0.bind (run row20987Orientation.signs 12 0x93b898a6937593b47364753297b196b194b19871537186b0)) = box20987_5_gram34_run32 := by decide +kernel

private theorem box20987_5_gram34_run : box20987_5_gram32_right.bind (run row20987Orientation.signs 44 0x93b898a6937593b47364753297b196b194b19871537186b0b670b4707640b340634071406140b130b320321097b591b5917580b3b57321736072b53275327032537132b0b470b370b270b46076407140b130713021307320) = box20987_5_gram34_run32 :=
  run_from_eq row20987Orientation.signs 32 12 0x93b898a6937593b47364753297b196b194b19871537186b0b670b4707640b340634071406140b130b320321097b591b5917580b3b57321736072b53275327032537132b0b470b370b270b46076407140b130713021307320 box20987_5_gram34_run0_eq (box20987_5_gram34_run32_eq)

def box20987_5_gram34 : Tree 12 := .close 44 0x93b898a6937593b47364753297b196b194b19871537186b0b670b4707640b340634071406140b130b320321097b591b5917580b3b57321736072b53275327032537132b0b470b370b270b46076407140b130713021307320
private theorem box20987_5_gram34_checked : box20987_5_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box20987_5_gram34_run (by decide +kernel)

def box20987_5_gram32 : Tree 12 := .split 41 0x80736072703287b132b0b670b370b2707640b1307364b273703232b0b370b2707640634073646072703232b0b370b270764073646072703232b0b370b27076406340714087b080736072703232b07640b340 0 7 (118818958328685) box20987_5_gram33 box20987_5_gram34
private theorem box20987_5_gram32_checked : box20987_5_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box20987_5_gram32_run box20987_5_gram32_left_eq box20987_5_gram32_right_eq box20987_5_gram33_checked box20987_5_gram34_checked

private def box20987_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram31_right.bind (run row20987Orientation.signs 32 0x80736072703287b132b0b370b270764063407140b13021307364703232b0b370b270764073646072764063406072703232b0b370b2707640b4306072703287b032b0b370b2707640b320))).map Grid.toRows)
private def box20987_5_gram35_run0 : Option (Grid 12) := box20987_5_gram35_run0Rows.map Grid.ofRows
private theorem box20987_5_gram35_run0_eq : (box20987_5_gram31_right.bind (run row20987Orientation.signs 32 0x80736072703287b132b0b370b270764063407140b13021307364703232b0b370b270764073646072764063406072703232b0b370b2707640b4306072703287b032b0b370b2707640b320)) = box20987_5_gram35_run0 := by decide +kernel

private def box20987_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram35_run0.bind (run row20987Orientation.signs 5 0x80736072703287b132b0))).map Grid.toRows)
private def box20987_5_gram35_run32 : Option (Grid 12) := box20987_5_gram35_run32Rows.map Grid.ofRows
private theorem box20987_5_gram35_run32_eq : (box20987_5_gram35_run0.bind (run row20987Orientation.signs 5 0x80736072703287b132b0)) = box20987_5_gram35_run32 := by decide +kernel

private theorem box20987_5_gram35_run : box20987_5_gram31_right.bind (run row20987Orientation.signs 37 0x80736072703287b132b0b370b270764063407140b13021307364703232b0b370b270764073646072764063406072703232b0b370b2707640b4306072703287b032b0b370b2707640b320) = box20987_5_gram35_run32 :=
  run_from_eq row20987Orientation.signs 32 5 0x80736072703287b132b0b370b270764063407140b13021307364703232b0b370b270764073646072764063406072703232b0b370b2707640b4306072703287b032b0b370b2707640b320 box20987_5_gram35_run0_eq (box20987_5_gram35_run32_eq)

private def box20987_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram35_run32 0 0 0 7 (119048483600713) false).map Grid.toRows)
private def box20987_5_gram35_left : Option (Grid 12) := box20987_5_gram35_leftRows.map Grid.ofRows
private theorem box20987_5_gram35_left_eq : splitChild? row20987Orientation.signs box20987_5_gram35_run32 0 0 0 7 (119048483600713) false = box20987_5_gram35_left := by decide +kernel

private def box20987_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram35_run32 0 0 0 7 (119048483600713) true).map Grid.toRows)
private def box20987_5_gram35_right : Option (Grid 12) := box20987_5_gram35_rightRows.map Grid.ofRows
private theorem box20987_5_gram35_right_eq : splitChild? row20987Orientation.signs box20987_5_gram35_run32 0 0 0 7 (119048483600713) true = box20987_5_gram35_right := by decide +kernel

private def box20987_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram35_left.bind (run row20987Orientation.signs 32 0x65a885a6a586a5846574a57385736573a76384638643637275325471537187b084b07640634085b9a486a38684638643804363726072a7627532b57184b0b47032707640734071407130))).map Grid.toRows)
private def box20987_5_gram36_run0 : Option (Grid 12) := box20987_5_gram36_run0Rows.map Grid.ofRows
private theorem box20987_5_gram36_run0_eq : (box20987_5_gram35_left.bind (run row20987Orientation.signs 32 0x65a885a6a586a5846574a57385736573a76384638643637275325471537187b084b07640634085b9a486a38684638643804363726072a7627532b57184b0b47032707640734071407130)) = box20987_5_gram36_run0 := by decide +kernel

private def box20987_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram36_run0.bind (run row20987Orientation.signs 5 0x65a885a6a586a5846574))).map Grid.toRows)
private def box20987_5_gram36_run32 : Option (Grid 12) := box20987_5_gram36_run32Rows.map Grid.ofRows
private theorem box20987_5_gram36_run32_eq : (box20987_5_gram36_run0.bind (run row20987Orientation.signs 5 0x65a885a6a586a5846574)) = box20987_5_gram36_run32 := by decide +kernel

private theorem box20987_5_gram36_run : box20987_5_gram35_left.bind (run row20987Orientation.signs 37 0x65a885a6a586a5846574a57385736573a76384638643637275325471537187b084b07640634085b9a486a38684638643804363726072a7627532b57184b0b47032707640734071407130) = box20987_5_gram36_run32 :=
  run_from_eq row20987Orientation.signs 32 5 0x65a885a6a586a5846574a57385736573a76384638643637275325471537187b084b07640634085b9a486a38684638643804363726072a7627532b57184b0b47032707640734071407130 box20987_5_gram36_run0_eq (box20987_5_gram36_run32_eq)

def box20987_5_gram36 : Tree 12 := .close 37 0x65a885a6a586a5846574a57385736573a76384638643637275325471537187b084b07640634085b9a486a38684638643804363726072a7627532b57184b0b47032707640734071407130
private theorem box20987_5_gram36_checked : box20987_5_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram36_run (by decide +kernel)

private def box20987_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram35_right.bind (run row20987Orientation.signs 32 0xb283b2738253b382538282b15371825182b0b370b270b160714061402130321085b973648573817321736072b5327532703287b19871b571537187b0b670b370b270764063407140b1302130b320321097b591b5917580b3b5738173217380736072b5327532703287b15371b370b27032707640714071307320))).map Grid.toRows)
private def box20987_5_gram37_run0 : Option (Grid 12) := box20987_5_gram37_run0Rows.map Grid.ofRows
private theorem box20987_5_gram37_run0_eq : (box20987_5_gram35_right.bind (run row20987Orientation.signs 32 0xb283b2738253b382538282b15371825182b0b370b270b160714061402130321085b973648573817321736072b5327532703287b19871b571537187b0b670b370b270764063407140b1302130b320321097b591b5917580b3b5738173217380736072b5327532703287b15371b370b27032707640714071307320)) = box20987_5_gram37_run0 := by decide +kernel

private def box20987_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram37_run0.bind (run row20987Orientation.signs 29 0xb283b2738253b382538282b15371825182b0b370b270b160714061402130321085b973648573817321736072b5327532703287b19871b5715371))).map Grid.toRows)
private def box20987_5_gram37_run32 : Option (Grid 12) := box20987_5_gram37_run32Rows.map Grid.ofRows
private theorem box20987_5_gram37_run32_eq : (box20987_5_gram37_run0.bind (run row20987Orientation.signs 29 0xb283b2738253b382538282b15371825182b0b370b270b160714061402130321085b973648573817321736072b5327532703287b19871b5715371)) = box20987_5_gram37_run32 := by decide +kernel

private theorem box20987_5_gram37_run : box20987_5_gram35_right.bind (run row20987Orientation.signs 61 0xb283b2738253b382538282b15371825182b0b370b270b160714061402130321085b973648573817321736072b5327532703287b19871b571537187b0b670b370b270764063407140b1302130b320321097b591b5917580b3b5738173217380736072b5327532703287b15371b370b27032707640714071307320) = box20987_5_gram37_run32 :=
  run_from_eq row20987Orientation.signs 32 29 0xb283b2738253b382538282b15371825182b0b370b270b160714061402130321085b973648573817321736072b5327532703287b19871b571537187b0b670b370b270764063407140b1302130b320321097b591b5917580b3b5738173217380736072b5327532703287b15371b370b27032707640714071307320 box20987_5_gram37_run0_eq (box20987_5_gram37_run32_eq)

def box20987_5_gram37 : Tree 12 := .close 61 0xb283b2738253b382538282b15371825182b0b370b270b160714061402130321085b973648573817321736072b5327532703287b19871b571537187b0b670b370b270764063407140b1302130b320321097b591b5917580b3b5738173217380736072b5327532703287b15371b370b27032707640714071307320
private theorem box20987_5_gram37_checked : box20987_5_gram37.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box20987_5_gram37_run (by decide +kernel)

def box20987_5_gram35 : Tree 12 := .split 37 0x80736072703287b132b0b370b270764063407140b13021307364703232b0b370b270764073646072764063406072703232b0b370b2707640b4306072703287b032b0b370b2707640b320 0 7 (119048483600713) box20987_5_gram36 box20987_5_gram37
private theorem box20987_5_gram35_checked : box20987_5_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram35_run box20987_5_gram35_left_eq box20987_5_gram35_right_eq box20987_5_gram36_checked box20987_5_gram37_checked

def box20987_5_gram31 : Tree 12 := .split 3 0xb27070323270 0 11 (115311677936447) box20987_5_gram32 box20987_5_gram35
private theorem box20987_5_gram31_checked : box20987_5_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram31_run box20987_5_gram31_left_eq box20987_5_gram31_right_eq box20987_5_gram32_checked box20987_5_gram35_checked

def box20987_5_gram29 : Tree 12 := .split 2 0xb672b270 0 7 (106823034835555) box20987_5_gram30 box20987_5_gram31
private theorem box20987_5_gram29_checked : box20987_5_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram29_run box20987_5_gram29_left_eq box20987_5_gram29_right_eq box20987_5_gram30_checked box20987_5_gram31_checked

def box20987_5_gram19 : Tree 12 := .split 0 0x0 0 11 (97173113807715) box20987_5_gram20 box20987_5_gram29
private theorem box20987_5_gram19_checked : box20987_5_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram19_run box20987_5_gram19_left_eq box20987_5_gram19_right_eq box20987_5_gram20_checked box20987_5_gram29_checked

def box20987_5_gram17 : Tree 12 := .split 0 0x0 0 7 (81113173487890) box20987_5_gram18 box20987_5_gram19
theorem box20987_5_gram17_checked : box20987_5_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_5_gram17_run box20987_5_gram17_left_eq box20987_5_gram17_right_eq box20987_5_gram18_checked box20987_5_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
