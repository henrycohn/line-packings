module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27784_9_start : Option (Grid 12) := box27784_9_startRows.map Grid.ofRows
private theorem box27784_9_start_eq : (some (angleStart row27784Pattern row27784Cuts (207112806300908, 207482242207841))) = box27784_9_start := by decide +kernel

private def box27784_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_start.bind (run row27784Orientation.signs 8 0x76b254a15471827171a4a184a187b276))).map Grid.toRows)
private def box27784_9_gram0_run0 : Option (Grid 12) := box27784_9_gram0_run0Rows.map Grid.ofRows
private theorem box27784_9_gram0_run0_eq : (box27784_9_start.bind (run row27784Orientation.signs 8 0x76b254a15471827171a4a184a187b276)) = box27784_9_gram0_run0 := by decide +kernel

private theorem box27784_9_gram0_run : box27784_9_start.bind (run row27784Orientation.signs 8 0x76b254a15471827171a4a184a187b276) = box27784_9_gram0_run0 :=
  box27784_9_gram0_run0_eq

private def box27784_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram0_run0 0 0 3 4 (109881138602581) false).map Grid.toRows)
private def box27784_9_gram0_left : Option (Grid 12) := box27784_9_gram0_leftRows.map Grid.ofRows
private theorem box27784_9_gram0_left_eq : splitChild? row27784Orientation.signs box27784_9_gram0_run0 0 0 3 4 (109881138602581) false = box27784_9_gram0_left := by decide +kernel

private def box27784_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram0_run0 0 0 3 4 (109881138602581) true).map Grid.toRows)
private def box27784_9_gram0_right : Option (Grid 12) := box27784_9_gram0_rightRows.map Grid.ofRows
private theorem box27784_9_gram0_right_eq : splitChild? row27784Orientation.signs box27784_9_gram0_run0 0 0 3 4 (109881138602581) true = box27784_9_gram0_right := by decide +kernel

private def box27784_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043))).map Grid.toRows)
private def box27784_9_gram1_run0 : Option (Grid 12) := box27784_9_gram1_run0Rows.map Grid.ofRows
private theorem box27784_9_gram1_run0_eq : (box27784_9_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043)) = box27784_9_gram1_run0 := by decide +kernel

private theorem box27784_9_gram1_run : box27784_9_gram0_left.bind (run row27784Orientation.signs 2 0xa0515043) = box27784_9_gram1_run0 :=
  box27784_9_gram1_run0_eq

private def box27784_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram1_run0 0 0 3 4 (78860456105034) false).map Grid.toRows)
private def box27784_9_gram1_left : Option (Grid 12) := box27784_9_gram1_leftRows.map Grid.ofRows
private theorem box27784_9_gram1_left_eq : splitChild? row27784Orientation.signs box27784_9_gram1_run0 0 0 3 4 (78860456105034) false = box27784_9_gram1_left := by decide +kernel

private def box27784_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram1_run0 0 0 3 4 (78860456105034) true).map Grid.toRows)
private def box27784_9_gram1_right : Option (Grid 12) := box27784_9_gram1_rightRows.map Grid.ofRows
private theorem box27784_9_gram1_right_eq : splitChild? row27784Orientation.signs box27784_9_gram1_run0 0 0 3 4 (78860456105034) true = box27784_9_gram1_right := by decide +kernel

private def box27784_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram1_left.bind (run row27784Orientation.signs 12 0x108585a480a450a4a08454a3809340939843904380435431))).map Grid.toRows)
private def box27784_9_gram2_run0 : Option (Grid 12) := box27784_9_gram2_run0Rows.map Grid.ofRows
private theorem box27784_9_gram2_run0_eq : (box27784_9_gram1_left.bind (run row27784Orientation.signs 12 0x108585a480a450a4a08454a3809340939843904380435431)) = box27784_9_gram2_run0 := by decide +kernel

private theorem box27784_9_gram2_run : box27784_9_gram1_left.bind (run row27784Orientation.signs 12 0x108585a480a450a4a08454a3809340939843904380435431) = box27784_9_gram2_run0 :=
  box27784_9_gram2_run0_eq

def box27784_9_gram2 : Tree 12 := .close 12 0x108585a480a450a4a08454a3809340939843904380435431
private theorem box27784_9_gram2_checked : box27784_9_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_9_gram2_run (by decide +kernel)

private def box27784_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram1_right.bind (run row27784Orientation.signs 32 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a471a480a497847384a18495a354a390a3b1938193984354718271a0519541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031))).map Grid.toRows)
private def box27784_9_gram3_run0 : Option (Grid 12) := box27784_9_gram3_run0Rows.map Grid.ofRows
private theorem box27784_9_gram3_run0_eq : (box27784_9_gram1_right.bind (run row27784Orientation.signs 32 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a471a480a497847384a18495a354a390a3b1938193984354718271a0519541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031)) = box27784_9_gram3_run0 := by decide +kernel

private def box27784_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram3_run0.bind (run row27784Orientation.signs 32 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a4))).map Grid.toRows)
private def box27784_9_gram3_run32 : Option (Grid 12) := box27784_9_gram3_run32Rows.map Grid.ofRows
private theorem box27784_9_gram3_run32_eq : (box27784_9_gram3_run0.bind (run row27784Orientation.signs 32 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a4)) = box27784_9_gram3_run32 := by decide +kernel

private def box27784_9_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram3_run32.bind (run row27784Orientation.signs 6 0x865386b186718571762185b9))).map Grid.toRows)
private def box27784_9_gram3_run64 : Option (Grid 12) := box27784_9_gram3_run64Rows.map Grid.ofRows
private theorem box27784_9_gram3_run64_eq : (box27784_9_gram3_run32.bind (run row27784Orientation.signs 6 0x865386b186718571762185b9)) = box27784_9_gram3_run64 := by decide +kernel

private theorem box27784_9_gram3_run : box27784_9_gram1_right.bind (run row27784Orientation.signs 70 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a471a480a497847384a18495a354a390a3b1938193984354718271a0519541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031) = box27784_9_gram3_run64 :=
  run_from_eq row27784Orientation.signs 32 38 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a471a480a497847384a18495a354a390a3b1938193984354718271a0519541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031 box27784_9_gram3_run0_eq (run_from_eq row27784Orientation.signs 32 6 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a4 box27784_9_gram3_run32_eq (box27784_9_gram3_run64_eq))

def box27784_9_gram3 : Tree 12 := .close 70 0x865386b186718571762185b963b996b895b7b576b176967563756175978495a3b59386b1b781867176212180a9409840b176617585a475a480a49571547182716351a05176212180617575a471a480a497847384a18495a354a390a3b1938193984354718271a0519541762121808270a940984061a571a480a470a4b384a384a184a0849143814380434031
private theorem box27784_9_gram3_checked : box27784_9_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27784_9_gram3_run (by decide +kernel)

def box27784_9_gram1 : Tree 12 := .split 2 0xa0515043 3 4 (78860456105034) box27784_9_gram2 box27784_9_gram3
private theorem box27784_9_gram1_checked : box27784_9_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_9_gram1_run box27784_9_gram1_left_eq box27784_9_gram1_right_eq box27784_9_gram2_checked box27784_9_gram3_checked

private def box27784_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram0_right.bind (run row27784Orientation.signs 5 0xb493b083804343b9b384))).map Grid.toRows)
private def box27784_9_gram4_run0 : Option (Grid 12) := box27784_9_gram4_run0Rows.map Grid.ofRows
private theorem box27784_9_gram4_run0_eq : (box27784_9_gram0_right.bind (run row27784Orientation.signs 5 0xb493b083804343b9b384)) = box27784_9_gram4_run0 := by decide +kernel

private theorem box27784_9_gram4_run : box27784_9_gram0_right.bind (run row27784Orientation.signs 5 0xb493b083804343b9b384) = box27784_9_gram4_run0 :=
  box27784_9_gram4_run0_eq

private def box27784_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram4_run0 0 0 3 4 (137802093695852) false).map Grid.toRows)
private def box27784_9_gram4_left : Option (Grid 12) := box27784_9_gram4_leftRows.map Grid.ofRows
private theorem box27784_9_gram4_left_eq : splitChild? row27784Orientation.signs box27784_9_gram4_run0 0 0 3 4 (137802093695852) false = box27784_9_gram4_left := by decide +kernel

private def box27784_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram4_run0 0 0 3 4 (137802093695852) true).map Grid.toRows)
private def box27784_9_gram4_right : Option (Grid 12) := box27784_9_gram4_rightRows.map Grid.ofRows
private theorem box27784_9_gram4_right_eq : splitChild? row27784Orientation.signs box27784_9_gram4_run0 0 0 3 4 (137802093695852) true = box27784_9_gram4_right := by decide +kernel

private def box27784_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram4_left.bind (run row27784Orientation.signs 13 0xa3b8b7a8ba84ba73b4907384b083b04390438043a05150414031))).map Grid.toRows)
private def box27784_9_gram5_run0 : Option (Grid 12) := box27784_9_gram5_run0Rows.map Grid.ofRows
private theorem box27784_9_gram5_run0_eq : (box27784_9_gram4_left.bind (run row27784Orientation.signs 13 0xa3b8b7a8ba84ba73b4907384b083b04390438043a05150414031)) = box27784_9_gram5_run0 := by decide +kernel

private theorem box27784_9_gram5_run : box27784_9_gram4_left.bind (run row27784Orientation.signs 13 0xa3b8b7a8ba84ba73b4907384b083b04390438043a05150414031) = box27784_9_gram5_run0 :=
  box27784_9_gram5_run0_eq

private def box27784_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram5_run0 0 0 3 4 (123841616149216) false).map Grid.toRows)
private def box27784_9_gram5_left : Option (Grid 12) := box27784_9_gram5_leftRows.map Grid.ofRows
private theorem box27784_9_gram5_left_eq : splitChild? row27784Orientation.signs box27784_9_gram5_run0 0 0 3 4 (123841616149216) false = box27784_9_gram5_left := by decide +kernel

private def box27784_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_9_gram5_run0 0 0 3 4 (123841616149216) true).map Grid.toRows)
private def box27784_9_gram5_right : Option (Grid 12) := box27784_9_gram5_rightRows.map Grid.ofRows
private theorem box27784_9_gram5_right_eq : splitChild? row27784Orientation.signs box27784_9_gram5_run0 0 0 3 4 (123841616149216) true = box27784_9_gram5_right := by decide +kernel

private def box27784_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram5_left.bind (run row27784Orientation.signs 24 0xa152214052b6a184b27452a38193a273b57142a032a0b490984073a4a384b084a084b193b0839143a043904380434031))).map Grid.toRows)
private def box27784_9_gram6_run0 : Option (Grid 12) := box27784_9_gram6_run0Rows.map Grid.ofRows
private theorem box27784_9_gram6_run0_eq : (box27784_9_gram5_left.bind (run row27784Orientation.signs 24 0xa152214052b6a184b27452a38193a273b57142a032a0b490984073a4a384b084a084b193b0839143a043904380434031)) = box27784_9_gram6_run0 := by decide +kernel

private theorem box27784_9_gram6_run : box27784_9_gram5_left.bind (run row27784Orientation.signs 24 0xa152214052b6a184b27452a38193a273b57142a032a0b490984073a4a384b084a084b193b0839143a043904380434031) = box27784_9_gram6_run0 :=
  box27784_9_gram6_run0_eq

def box27784_9_gram6 : Tree 12 := .close 24 0xa152214052b6a184b27452a38193a273b57142a032a0b490984073a4a384b084a084b193b0839143a043904380434031
private theorem box27784_9_gram6_checked : box27784_9_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27784_9_gram6_run (by decide +kernel)

private def box27784_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram5_right.bind (run row27784Orientation.signs 30 0x215353a232a0a3b852b6b394ba8452a3b273a2732173b571537132a0b49071a4b3847384b184b084a08475a3b193a1939143b0439043804353414031))).map Grid.toRows)
private def box27784_9_gram7_run0 : Option (Grid 12) := box27784_9_gram7_run0Rows.map Grid.ofRows
private theorem box27784_9_gram7_run0_eq : (box27784_9_gram5_right.bind (run row27784Orientation.signs 30 0x215353a232a0a3b852b6b394ba8452a3b273a2732173b571537132a0b49071a4b3847384b184b084a08475a3b193a1939143b0439043804353414031)) = box27784_9_gram7_run0 := by decide +kernel

private theorem box27784_9_gram7_run : box27784_9_gram5_right.bind (run row27784Orientation.signs 30 0x215353a232a0a3b852b6b394ba8452a3b273a2732173b571537132a0b49071a4b3847384b184b084a08475a3b193a1939143b0439043804353414031) = box27784_9_gram7_run0 :=
  box27784_9_gram7_run0_eq

def box27784_9_gram7 : Tree 12 := .close 30 0x215353a232a0a3b852b6b394ba8452a3b273a2732173b571537132a0b49071a4b3847384b184b084a08475a3b193a1939143b0439043804353414031
private theorem box27784_9_gram7_checked : box27784_9_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27784_9_gram7_run (by decide +kernel)

def box27784_9_gram5 : Tree 12 := .split 13 0xa3b8b7a8ba84ba73b4907384b083b04390438043a05150414031 3 4 (123841616149216) box27784_9_gram6 box27784_9_gram7
private theorem box27784_9_gram5_checked : box27784_9_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27784_9_gram5_run box27784_9_gram5_left_eq box27784_9_gram5_right_eq box27784_9_gram6_checked box27784_9_gram7_checked

private def box27784_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_9_gram4_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_9_gram8_run0 : Option (Grid 12) := box27784_9_gram8_run0Rows.map Grid.ofRows
private theorem box27784_9_gram8_run0_eq : (box27784_9_gram4_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_9_gram8_run0 := by decide +kernel

private theorem box27784_9_gram8_run : box27784_9_gram4_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_9_gram8_run0 :=
  box27784_9_gram8_run0_eq

def box27784_9_gram8 : Tree 12 := .close 1 0x8043
private theorem box27784_9_gram8_checked : box27784_9_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27784_9_gram8_run (by decide +kernel)

def box27784_9_gram4 : Tree 12 := .split 5 0xb493b083804343b9b384 3 4 (137802093695852) box27784_9_gram5 box27784_9_gram8
private theorem box27784_9_gram4_checked : box27784_9_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_9_gram4_run box27784_9_gram4_left_eq box27784_9_gram4_right_eq box27784_9_gram5_checked box27784_9_gram8_checked

def box27784_9_gram0 : Tree 12 := .split 8 0x76b254a15471827171a4a184a187b276 3 4 (109881138602581) box27784_9_gram1 box27784_9_gram4
private theorem box27784_9_gram0_checked : box27784_9_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_9_start = true :=
  Tree.checkToFrom_split_eq box27784_9_gram0_run box27784_9_gram0_left_eq box27784_9_gram0_right_eq box27784_9_gram1_checked box27784_9_gram4_checked

def box27784_9 : CoherenceTree 12 := .box box27784_9_gram0

theorem box27784_9_checked : box27784_9.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27784_9_gram0)
    box27784_9_start_eq box27784_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
