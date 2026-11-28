module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box16955_6_start : Option (Grid 12) := box16955_6_startRows.map Grid.ofRows
private theorem box16955_6_start_eq : (some (angleStart row16955Pattern row16955Cuts (206373934487043, 206743370393976))) = box16955_6_start := by decide +kernel

private def box16955_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_start.bind (run row16955Orientation.signs 3 0x40212140a8b6))).map Grid.toRows)
private def box16955_6_gram0_run0 : Option (Grid 12) := box16955_6_gram0_run0Rows.map Grid.ofRows
private theorem box16955_6_gram0_run0_eq : (box16955_6_start.bind (run row16955Orientation.signs 3 0x40212140a8b6)) = box16955_6_gram0_run0 := by decide +kernel

private theorem box16955_6_gram0_run : box16955_6_start.bind (run row16955Orientation.signs 3 0x40212140a8b6) = box16955_6_gram0_run0 :=
  box16955_6_gram0_run0_eq

private def box16955_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram0_run0 0 0 0 4 (68456058562649) false).map Grid.toRows)
private def box16955_6_gram0_left : Option (Grid 12) := box16955_6_gram0_leftRows.map Grid.ofRows
private theorem box16955_6_gram0_left_eq : splitChild? row16955Orientation.signs box16955_6_gram0_run0 0 0 0 4 (68456058562649) false = box16955_6_gram0_left := by decide +kernel

private def box16955_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram0_run0 0 0 0 4 (68456058562649) true).map Grid.toRows)
private def box16955_6_gram0_right : Option (Grid 12) := box16955_6_gram0_rightRows.map Grid.ofRows
private theorem box16955_6_gram0_right_eq : splitChild? row16955Orientation.signs box16955_6_gram0_run0 0 0 0 4 (68456058562649) true = box16955_6_gram0_right := by decide +kernel

private def box16955_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064))).map Grid.toRows)
private def box16955_6_gram1_run0 : Option (Grid 12) := box16955_6_gram1_run0Rows.map Grid.ofRows
private theorem box16955_6_gram1_run0_eq : (box16955_6_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064)) = box16955_6_gram1_run0 := by decide +kernel

private theorem box16955_6_gram1_run : box16955_6_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064) = box16955_6_gram1_run0 :=
  box16955_6_gram1_run0_eq

private def box16955_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram1_run0 0 0 0 4 (44801330017714) false).map Grid.toRows)
private def box16955_6_gram1_left : Option (Grid 12) := box16955_6_gram1_leftRows.map Grid.ofRows
private theorem box16955_6_gram1_left_eq : splitChild? row16955Orientation.signs box16955_6_gram1_run0 0 0 0 4 (44801330017714) false = box16955_6_gram1_left := by decide +kernel

private def box16955_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram1_run0 0 0 0 4 (44801330017714) true).map Grid.toRows)
private def box16955_6_gram1_right : Option (Grid 12) := box16955_6_gram1_rightRows.map Grid.ofRows
private theorem box16955_6_gram1_right_eq : splitChild? row16955Orientation.signs box16955_6_gram1_run0 0 0 0 4 (44801330017714) true = box16955_6_gram1_right := by decide +kernel

private def box16955_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram1_left.bind (run row16955Orientation.signs 5 0xa2545497a0866042a041))).map Grid.toRows)
private def box16955_6_gram2_run0 : Option (Grid 12) := box16955_6_gram2_run0Rows.map Grid.ofRows
private theorem box16955_6_gram2_run0_eq : (box16955_6_gram1_left.bind (run row16955Orientation.signs 5 0xa2545497a0866042a041)) = box16955_6_gram2_run0 := by decide +kernel

private theorem box16955_6_gram2_run : box16955_6_gram1_left.bind (run row16955Orientation.signs 5 0xa2545497a0866042a041) = box16955_6_gram2_run0 :=
  box16955_6_gram2_run0_eq

private def box16955_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram2_run0 0 0 0 4 (32973965745247) false).map Grid.toRows)
private def box16955_6_gram2_left : Option (Grid 12) := box16955_6_gram2_leftRows.map Grid.ofRows
private theorem box16955_6_gram2_left_eq : splitChild? row16955Orientation.signs box16955_6_gram2_run0 0 0 0 4 (32973965745247) false = box16955_6_gram2_left := by decide +kernel

private def box16955_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram2_run0 0 0 0 4 (32973965745247) true).map Grid.toRows)
private def box16955_6_gram2_right : Option (Grid 12) := box16955_6_gram2_rightRows.map Grid.ofRows
private theorem box16955_6_gram2_right_eq : splitChild? row16955Orientation.signs box16955_6_gram2_run0 0 0 0 4 (32973965745247) true = box16955_6_gram2_right := by decide +kernel

private def box16955_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram2_left.bind (run row16955Orientation.signs 32 0xa54254a0a2405420a0b6b0a65096b08650a4b083a25380726542a342a0425420b38650a48274a2536072704254328271a341a0418460a34063403240a140214084304310))).map Grid.toRows)
private def box16955_6_gram3_run0 : Option (Grid 12) := box16955_6_gram3_run0Rows.map Grid.ofRows
private theorem box16955_6_gram3_run0_eq : (box16955_6_gram2_left.bind (run row16955Orientation.signs 32 0xa54254a0a2405420a0b6b0a65096b08650a4b083a25380726542a342a0425420b38650a48274a2536072704254328271a341a0418460a34063403240a140214084304310)) = box16955_6_gram3_run0 := by decide +kernel

private def box16955_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram3_run0.bind (run row16955Orientation.signs 2 0xa54254a0))).map Grid.toRows)
private def box16955_6_gram3_run32 : Option (Grid 12) := box16955_6_gram3_run32Rows.map Grid.ofRows
private theorem box16955_6_gram3_run32_eq : (box16955_6_gram3_run0.bind (run row16955Orientation.signs 2 0xa54254a0)) = box16955_6_gram3_run32 := by decide +kernel

private theorem box16955_6_gram3_run : box16955_6_gram2_left.bind (run row16955Orientation.signs 34 0xa54254a0a2405420a0b6b0a65096b08650a4b083a25380726542a342a0425420b38650a48274a2536072704254328271a341a0418460a34063403240a140214084304310) = box16955_6_gram3_run32 :=
  run_from_eq row16955Orientation.signs 32 2 0xa54254a0a2405420a0b6b0a65096b08650a4b083a25380726542a342a0425420b38650a48274a2536072704254328271a341a0418460a34063403240a140214084304310 box16955_6_gram3_run0_eq (box16955_6_gram3_run32_eq)

def box16955_6_gram3 : Tree 12 := .close 34 0xa54254a0a2405420a0b6b0a65096b08650a4b083a25380726542a342a0425420b38650a48274a2536072704254328271a341a0418460a34063403240a140214084304310
private theorem box16955_6_gram3_checked : box16955_6_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_6_gram3_run (by decide +kernel)

private def box16955_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram2_right.bind (run row16955Orientation.signs 13 0xa253a243a382a3428271a25471425432a341a340324021404310))).map Grid.toRows)
private def box16955_6_gram4_run0 : Option (Grid 12) := box16955_6_gram4_run0Rows.map Grid.ofRows
private theorem box16955_6_gram4_run0_eq : (box16955_6_gram2_right.bind (run row16955Orientation.signs 13 0xa253a243a382a3428271a25471425432a341a340324021404310)) = box16955_6_gram4_run0 := by decide +kernel

private theorem box16955_6_gram4_run : box16955_6_gram2_right.bind (run row16955Orientation.signs 13 0xa253a243a382a3428271a25471425432a341a340324021404310) = box16955_6_gram4_run0 :=
  box16955_6_gram4_run0_eq

def box16955_6_gram4 : Tree 12 := .close 13 0xa253a243a382a3428271a25471425432a341a340324021404310
private theorem box16955_6_gram4_checked : box16955_6_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_6_gram4_run (by decide +kernel)

def box16955_6_gram2 : Tree 12 := .split 5 0xa2545497a0866042a041 0 4 (32973965745247) box16955_6_gram3 box16955_6_gram4
private theorem box16955_6_gram2_checked : box16955_6_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_6_gram2_run box16955_6_gram2_left_eq box16955_6_gram2_right_eq box16955_6_gram3_checked box16955_6_gram4_checked

private def box16955_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram1_right.bind (run row16955Orientation.signs 10 0x42a5a28682717164614261725432324021404310))).map Grid.toRows)
private def box16955_6_gram5_run0 : Option (Grid 12) := box16955_6_gram5_run0Rows.map Grid.ofRows
private theorem box16955_6_gram5_run0_eq : (box16955_6_gram1_right.bind (run row16955Orientation.signs 10 0x42a5a28682717164614261725432324021404310)) = box16955_6_gram5_run0 := by decide +kernel

private theorem box16955_6_gram5_run : box16955_6_gram1_right.bind (run row16955Orientation.signs 10 0x42a5a28682717164614261725432324021404310) = box16955_6_gram5_run0 :=
  box16955_6_gram5_run0_eq

def box16955_6_gram5 : Tree 12 := .close 10 0x42a5a28682717164614261725432324021404310
private theorem box16955_6_gram5_checked : box16955_6_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_6_gram5_run (by decide +kernel)

def box16955_6_gram1 : Tree 12 := .split 2 0xa1867064 0 4 (44801330017714) box16955_6_gram2 box16955_6_gram5
private theorem box16955_6_gram1_checked : box16955_6_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_6_gram1_run box16955_6_gram1_left_eq box16955_6_gram1_right_eq box16955_6_gram2_checked box16955_6_gram5_checked

private def box16955_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram0_right.bind (run row16955Orientation.signs 21 0xb39771648072607261428271402121407310716461427042402165902140706461726042504240212140))).map Grid.toRows)
private def box16955_6_gram6_run0 : Option (Grid 12) := box16955_6_gram6_run0Rows.map Grid.ofRows
private theorem box16955_6_gram6_run0_eq : (box16955_6_gram0_right.bind (run row16955Orientation.signs 21 0xb39771648072607261428271402121407310716461427042402165902140706461726042504240212140)) = box16955_6_gram6_run0 := by decide +kernel

private theorem box16955_6_gram6_run : box16955_6_gram0_right.bind (run row16955Orientation.signs 21 0xb39771648072607261428271402121407310716461427042402165902140706461726042504240212140) = box16955_6_gram6_run0 :=
  box16955_6_gram6_run0_eq

private def box16955_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram6_run0 0 0 0 4 (86197672158970) false).map Grid.toRows)
private def box16955_6_gram6_left : Option (Grid 12) := box16955_6_gram6_leftRows.map Grid.ofRows
private theorem box16955_6_gram6_left_eq : splitChild? row16955Orientation.signs box16955_6_gram6_run0 0 0 0 4 (86197672158970) false = box16955_6_gram6_left := by decide +kernel

private def box16955_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_6_gram6_run0 0 0 0 4 (86197672158970) true).map Grid.toRows)
private def box16955_6_gram6_right : Option (Grid 12) := box16955_6_gram6_rightRows.map Grid.ofRows
private theorem box16955_6_gram6_right_eq : splitChild? row16955Orientation.signs box16955_6_gram6_run0 0 0 0 4 (86197672158970) true = box16955_6_gram6_right := by decide +kernel

private def box16955_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram6_left.bind (run row16955Orientation.signs 17 0x32b8b397b386b795b295b283b5639243654273426342543282719460324021404310))).map Grid.toRows)
private def box16955_6_gram7_run0 : Option (Grid 12) := box16955_6_gram7_run0Rows.map Grid.ofRows
private theorem box16955_6_gram7_run0_eq : (box16955_6_gram6_left.bind (run row16955Orientation.signs 17 0x32b8b397b386b795b295b283b5639243654273426342543282719460324021404310)) = box16955_6_gram7_run0 := by decide +kernel

private theorem box16955_6_gram7_run : box16955_6_gram6_left.bind (run row16955Orientation.signs 17 0x32b8b397b386b795b295b283b5639243654273426342543282719460324021404310) = box16955_6_gram7_run0 :=
  box16955_6_gram7_run0_eq

def box16955_6_gram7 : Tree 12 := .close 17 0x32b8b397b386b795b295b283b5639243654273426342543282719460324021404310
private theorem box16955_6_gram7_checked : box16955_6_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box16955_6_gram7_run (by decide +kernel)

private def box16955_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_6_gram6_right.bind (run row16955Orientation.signs 15 0x32b8b396b386b295b2839283b56363429271827198606340324021404310))).map Grid.toRows)
private def box16955_6_gram8_run0 : Option (Grid 12) := box16955_6_gram8_run0Rows.map Grid.ofRows
private theorem box16955_6_gram8_run0_eq : (box16955_6_gram6_right.bind (run row16955Orientation.signs 15 0x32b8b396b386b295b2839283b56363429271827198606340324021404310)) = box16955_6_gram8_run0 := by decide +kernel

private theorem box16955_6_gram8_run : box16955_6_gram6_right.bind (run row16955Orientation.signs 15 0x32b8b396b386b295b2839283b56363429271827198606340324021404310) = box16955_6_gram8_run0 :=
  box16955_6_gram8_run0_eq

def box16955_6_gram8 : Tree 12 := .close 15 0x32b8b396b386b295b2839283b56363429271827198606340324021404310
private theorem box16955_6_gram8_checked : box16955_6_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box16955_6_gram8_run (by decide +kernel)

def box16955_6_gram6 : Tree 12 := .split 21 0xb39771648072607261428271402121407310716461427042402165902140706461726042504240212140 0 4 (86197672158970) box16955_6_gram7 box16955_6_gram8
private theorem box16955_6_gram6_checked : box16955_6_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_6_gram6_run box16955_6_gram6_left_eq box16955_6_gram6_right_eq box16955_6_gram7_checked box16955_6_gram8_checked

def box16955_6_gram0 : Tree 12 := .split 3 0x40212140a8b6 0 4 (68456058562649) box16955_6_gram1 box16955_6_gram6
private theorem box16955_6_gram0_checked : box16955_6_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_6_start = true :=
  Tree.checkToFrom_split_eq box16955_6_gram0_run box16955_6_gram0_left_eq box16955_6_gram0_right_eq box16955_6_gram1_checked box16955_6_gram6_checked

def box16955_6 : CoherenceTree 12 := .box box16955_6_gram0

theorem box16955_6_checked : box16955_6.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box16955_6_gram0)
    box16955_6_start_eq box16955_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
