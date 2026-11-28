module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22007_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box22007_0_start : Option (Grid 12) := box22007_0_startRows.map Grid.ofRows
private theorem box22007_0_start_eq : (some (angleStart row22007Pattern row22007Cuts (203787883138514, 204157319045446))) = box22007_0_start := by decide +kernel

private def box22007_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_start.bind (run row22007Orientation.signs 9 0x213032107064215385317490946021303210))).map Grid.toRows)
private def box22007_0_gram0_run0 : Option (Grid 12) := box22007_0_gram0_run0Rows.map Grid.ofRows
private theorem box22007_0_gram0_run0_eq : (box22007_0_start.bind (run row22007Orientation.signs 9 0x213032107064215385317490946021303210)) = box22007_0_gram0_run0 := by decide +kernel

private theorem box22007_0_gram0_run : box22007_0_start.bind (run row22007Orientation.signs 9 0x213032107064215385317490946021303210) = box22007_0_gram0_run0 :=
  box22007_0_gram0_run0_eq

private def box22007_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram0_run0 0 0 0 7 (154907598505909) false).map Grid.toRows)
private def box22007_0_gram0_left : Option (Grid 12) := box22007_0_gram0_leftRows.map Grid.ofRows
private theorem box22007_0_gram0_left_eq : splitChild? row22007Orientation.signs box22007_0_gram0_run0 0 0 0 7 (154907598505909) false = box22007_0_gram0_left := by decide +kernel

private def box22007_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram0_run0 0 0 0 7 (154907598505909) true).map Grid.toRows)
private def box22007_0_gram0_right : Option (Grid 12) := box22007_0_gram0_rightRows.map Grid.ofRows
private theorem box22007_0_gram0_right_eq : splitChild? row22007Orientation.signs box22007_0_gram0_run0 0 0 0 7 (154907598505909) true = box22007_0_gram0_right := by decide +kernel

private def box22007_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram0_left.bind (run row22007Orientation.signs 31 0x5042541042764062405154315421432150217460214021303210427621536072406274602130321070642153607240622130321070642153607221303210))).map Grid.toRows)
private def box22007_0_gram1_run0 : Option (Grid 12) := box22007_0_gram1_run0Rows.map Grid.ofRows
private theorem box22007_0_gram1_run0_eq : (box22007_0_gram0_left.bind (run row22007Orientation.signs 31 0x5042541042764062405154315421432150217460214021303210427621536072406274602130321070642153607240622130321070642153607221303210)) = box22007_0_gram1_run0 := by decide +kernel

private theorem box22007_0_gram1_run : box22007_0_gram0_left.bind (run row22007Orientation.signs 31 0x5042541042764062405154315421432150217460214021303210427621536072406274602130321070642153607240622130321070642153607221303210) = box22007_0_gram1_run0 :=
  box22007_0_gram1_run0_eq

def box22007_0_gram1 : Tree 12 := .close 31 0x5042541042764062405154315421432150217460214021303210427621536072406274602130321070642153607240622130321070642153607221303210
private theorem box22007_0_gram1_checked : box22007_0_gram1.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box22007_0_gram1_run (by decide +kernel)

private theorem box22007_0_gram2_run : box22007_0_gram0_right.bind (run row22007Orientation.signs 0 0x0) = box22007_0_gram0_right :=
  run_from_zero row22007Orientation.signs 0 box22007_0_gram0_right

private def box22007_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram0_right 0 0 1 2 (76634095005883) false).map Grid.toRows)
private def box22007_0_gram2_left : Option (Grid 12) := box22007_0_gram2_leftRows.map Grid.ofRows
private theorem box22007_0_gram2_left_eq : splitChild? row22007Orientation.signs box22007_0_gram0_right 0 0 1 2 (76634095005883) false = box22007_0_gram2_left := by decide +kernel

private def box22007_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram0_right 0 0 1 2 (76634095005883) true).map Grid.toRows)
private def box22007_0_gram2_right : Option (Grid 12) := box22007_0_gram2_rightRows.map Grid.ofRows
private theorem box22007_0_gram2_right_eq : splitChild? row22007Orientation.signs box22007_0_gram0_right 0 0 1 2 (76634095005883) true = box22007_0_gram2_right := by decide +kernel

private def box22007_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram2_left.bind (run row22007Orientation.signs 10 0x2153532150213210215365425432532143213210))).map Grid.toRows)
private def box22007_0_gram3_run0 : Option (Grid 12) := box22007_0_gram3_run0Rows.map Grid.ofRows
private theorem box22007_0_gram3_run0_eq : (box22007_0_gram2_left.bind (run row22007Orientation.signs 10 0x2153532150213210215365425432532143213210)) = box22007_0_gram3_run0 := by decide +kernel

private theorem box22007_0_gram3_run : box22007_0_gram2_left.bind (run row22007Orientation.signs 10 0x2153532150213210215365425432532143213210) = box22007_0_gram3_run0 :=
  box22007_0_gram3_run0_eq

private def box22007_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram3_run0 0 0 0 7 (179532458775677) false).map Grid.toRows)
private def box22007_0_gram3_left : Option (Grid 12) := box22007_0_gram3_leftRows.map Grid.ofRows
private theorem box22007_0_gram3_left_eq : splitChild? row22007Orientation.signs box22007_0_gram3_run0 0 0 0 7 (179532458775677) false = box22007_0_gram3_left := by decide +kernel

private def box22007_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram3_run0 0 0 0 7 (179532458775677) true).map Grid.toRows)
private def box22007_0_gram3_right : Option (Grid 12) := box22007_0_gram3_rightRows.map Grid.ofRows
private theorem box22007_0_gram3_right_eq : splitChild? row22007Orientation.signs box22007_0_gram3_run0 0 0 0 7 (179532458775677) true = box22007_0_gram3_right := by decide +kernel

private def box22007_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram3_left.bind (run row22007Orientation.signs 14 0x90434276946074608653405154324276746063406520617260727120))).map Grid.toRows)
private def box22007_0_gram4_run0 : Option (Grid 12) := box22007_0_gram4_run0Rows.map Grid.ofRows
private theorem box22007_0_gram4_run0_eq : (box22007_0_gram3_left.bind (run row22007Orientation.signs 14 0x90434276946074608653405154324276746063406520617260727120)) = box22007_0_gram4_run0 := by decide +kernel

private theorem box22007_0_gram4_run : box22007_0_gram3_left.bind (run row22007Orientation.signs 14 0x90434276946074608653405154324276746063406520617260727120) = box22007_0_gram4_run0 :=
  box22007_0_gram4_run0_eq

private def box22007_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram4_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box22007_0_gram4_left : Option (Grid 12) := box22007_0_gram4_leftRows.map Grid.ofRows
private theorem box22007_0_gram4_left_eq : splitChild? row22007Orientation.signs box22007_0_gram4_run0 0 0 1 2 (60820908172956) false = box22007_0_gram4_left := by decide +kernel

private def box22007_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram4_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box22007_0_gram4_right : Option (Grid 12) := box22007_0_gram4_rightRows.map Grid.ofRows
private theorem box22007_0_gram4_right_eq : splitChild? row22007Orientation.signs box22007_0_gram4_run0 0 0 1 2 (60820908172956) true = box22007_0_gram4_right := by decide +kernel

private def box22007_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram4_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460b4a8a0868675b865b065a684a0838053904385327532843280328271405165415421532143215021732071206120b6958675a354215395436572853275325432813282713251732153214321956094607120))).map Grid.toRows)
private def box22007_0_gram5_run0 : Option (Grid 12) := box22007_0_gram5_run0Rows.map Grid.ofRows
private theorem box22007_0_gram5_run0_eq : (box22007_0_gram4_left.bind (run row22007Orientation.signs 32 0xb4a0b4909460b4a8a0868675b865b065a684a0838053904385327532843280328271405165415421532143215021732071206120b6958675a354215395436572853275325432813282713251732153214321956094607120)) = box22007_0_gram5_run0 := by decide +kernel

private def box22007_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram5_run0.bind (run row22007Orientation.signs 12 0xb4a0b4909460b4a8a0868675b865b065a684a08380539043))).map Grid.toRows)
private def box22007_0_gram5_run32 : Option (Grid 12) := box22007_0_gram5_run32Rows.map Grid.ofRows
private theorem box22007_0_gram5_run32_eq : (box22007_0_gram5_run0.bind (run row22007Orientation.signs 12 0xb4a0b4909460b4a8a0868675b865b065a684a08380539043)) = box22007_0_gram5_run32 := by decide +kernel

private theorem box22007_0_gram5_run : box22007_0_gram4_left.bind (run row22007Orientation.signs 44 0xb4a0b4909460b4a8a0868675b865b065a684a0838053904385327532843280328271405165415421532143215021732071206120b6958675a354215395436572853275325432813282713251732153214321956094607120) = box22007_0_gram5_run32 :=
  run_from_eq row22007Orientation.signs 32 12 0xb4a0b4909460b4a8a0868675b865b065a684a0838053904385327532843280328271405165415421532143215021732071206120b6958675a354215395436572853275325432813282713251732153214321956094607120 box22007_0_gram5_run0_eq (box22007_0_gram5_run32_eq)

def box22007_0_gram5 : Tree 12 := .close 44 0xb4a0b4909460b4a8a0868675b865b065a684a0838053904385327532843280328271405165415421532143215021732071206120b6958675a354215395436572853275325432813282713251732153214321956094607120
private theorem box22007_0_gram5_checked : box22007_0_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box22007_0_gram5_run (by decide +kernel)

private def box22007_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram4_right.bind (run row22007Orientation.signs 32 0x86b5b685b865b8a4849385328432b690b4909460b065b0526541b695b26561725432987186718271405165419560951086757164914390436172654154214321946042767164904361724051946074607164904361725432405185215421532143215021712061203210))).map Grid.toRows)
private def box22007_0_gram6_run0 : Option (Grid 12) := box22007_0_gram6_run0Rows.map Grid.ofRows
private theorem box22007_0_gram6_run0_eq : (box22007_0_gram4_right.bind (run row22007Orientation.signs 32 0x86b5b685b865b8a4849385328432b690b4909460b065b0526541b695b26561725432987186718271405165419560951086757164914390436172654154214321946042767164904361724051946074607164904361725432405185215421532143215021712061203210)) = box22007_0_gram6_run0 := by decide +kernel

private def box22007_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram6_run0.bind (run row22007Orientation.signs 21 0x86b5b685b865b8a4849385328432b690b4909460b065b0526541b695b265617254329871867182714051))).map Grid.toRows)
private def box22007_0_gram6_run32 : Option (Grid 12) := box22007_0_gram6_run32Rows.map Grid.ofRows
private theorem box22007_0_gram6_run32_eq : (box22007_0_gram6_run0.bind (run row22007Orientation.signs 21 0x86b5b685b865b8a4849385328432b690b4909460b065b0526541b695b265617254329871867182714051)) = box22007_0_gram6_run32 := by decide +kernel

private theorem box22007_0_gram6_run : box22007_0_gram4_right.bind (run row22007Orientation.signs 53 0x86b5b685b865b8a4849385328432b690b4909460b065b0526541b695b26561725432987186718271405165419560951086757164914390436172654154214321946042767164904361724051946074607164904361725432405185215421532143215021712061203210) = box22007_0_gram6_run32 :=
  run_from_eq row22007Orientation.signs 32 21 0x86b5b685b865b8a4849385328432b690b4909460b065b0526541b695b26561725432987186718271405165419560951086757164914390436172654154214321946042767164904361724051946074607164904361725432405185215421532143215021712061203210 box22007_0_gram6_run0_eq (box22007_0_gram6_run32_eq)

def box22007_0_gram6 : Tree 12 := .close 53 0x86b5b685b865b8a4849385328432b690b4909460b065b0526541b695b26561725432987186718271405165419560951086757164914390436172654154214321946042767164904361724051946074607164904361725432405185215421532143215021712061203210
private theorem box22007_0_gram6_checked : box22007_0_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box22007_0_gram6_run (by decide +kernel)

def box22007_0_gram4 : Tree 12 := .split 14 0x90434276946074608653405154324276746063406520617260727120 1 2 (60820908172956) box22007_0_gram5 box22007_0_gram6
private theorem box22007_0_gram4_checked : box22007_0_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box22007_0_gram4_run box22007_0_gram4_left_eq box22007_0_gram4_right_eq box22007_0_gram5_checked box22007_0_gram6_checked

private def box22007_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram3_right.bind (run row22007Orientation.signs 9 0x813282718132827186726072813282717120))).map Grid.toRows)
private def box22007_0_gram7_run0 : Option (Grid 12) := box22007_0_gram7_run0Rows.map Grid.ofRows
private theorem box22007_0_gram7_run0_eq : (box22007_0_gram3_right.bind (run row22007Orientation.signs 9 0x813282718132827186726072813282717120)) = box22007_0_gram7_run0 := by decide +kernel

private theorem box22007_0_gram7_run : box22007_0_gram3_right.bind (run row22007Orientation.signs 9 0x813282718132827186726072813282717120) = box22007_0_gram7_run0 :=
  box22007_0_gram7_run0_eq

private def box22007_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram7_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box22007_0_gram7_left : Option (Grid 12) := box22007_0_gram7_leftRows.map Grid.ofRows
private theorem box22007_0_gram7_left_eq : splitChild? row22007Orientation.signs box22007_0_gram7_run0 0 0 1 2 (60820908172956) false = box22007_0_gram7_left := by decide +kernel

private def box22007_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram7_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box22007_0_gram7_right : Option (Grid 12) := box22007_0_gram7_rightRows.map Grid.ofRows
private theorem box22007_0_gram7_right_eq : splitChild? row22007Orientation.signs box22007_0_gram7_run0 0 0 1 2 (60820908172956) true = box22007_0_gram7_right := by decide +kernel

private def box22007_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram7_left.bind (run row22007Orientation.signs 32 0x54a884a6a5865476a6858675a68485327532843282717451542173215321432121506520712032108675215365727152853275328132827132517321532150217120))).map Grid.toRows)
private def box22007_0_gram8_run0 : Option (Grid 12) := box22007_0_gram8_run0Rows.map Grid.ofRows
private theorem box22007_0_gram8_run0_eq : (box22007_0_gram7_left.bind (run row22007Orientation.signs 32 0x54a884a6a5865476a6858675a68485327532843282717451542173215321432121506520712032108675215365727152853275328132827132517321532150217120)) = box22007_0_gram8_run0 := by decide +kernel

private def box22007_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram8_run0.bind (run row22007Orientation.signs 1 0x54a8))).map Grid.toRows)
private def box22007_0_gram8_run32 : Option (Grid 12) := box22007_0_gram8_run32Rows.map Grid.ofRows
private theorem box22007_0_gram8_run32_eq : (box22007_0_gram8_run0.bind (run row22007Orientation.signs 1 0x54a8)) = box22007_0_gram8_run32 := by decide +kernel

private theorem box22007_0_gram8_run : box22007_0_gram7_left.bind (run row22007Orientation.signs 33 0x54a884a6a5865476a6858675a68485327532843282717451542173215321432121506520712032108675215365727152853275328132827132517321532150217120) = box22007_0_gram8_run32 :=
  run_from_eq row22007Orientation.signs 32 1 0x54a884a6a5865476a6858675a68485327532843282717451542173215321432121506520712032108675215365727152853275328132827132517321532150217120 box22007_0_gram8_run0_eq (box22007_0_gram8_run32_eq)

def box22007_0_gram8 : Tree 12 := .close 33 0x54a884a6a5865476a6858675a68485327532843282717451542173215321432121506520712032108675215365727152853275328132827132517321532150217120
private theorem box22007_0_gram8_checked : box22007_0_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box22007_0_gram8_run (by decide +kernel)

private def box22007_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram7_right.bind (run row22007Orientation.signs 19 0x8675904385328132827143218132827194606520904381328271405154215321502171203210))).map Grid.toRows)
private def box22007_0_gram9_run0 : Option (Grid 12) := box22007_0_gram9_run0Rows.map Grid.ofRows
private theorem box22007_0_gram9_run0_eq : (box22007_0_gram7_right.bind (run row22007Orientation.signs 19 0x8675904385328132827143218132827194606520904381328271405154215321502171203210)) = box22007_0_gram9_run0 := by decide +kernel

private theorem box22007_0_gram9_run : box22007_0_gram7_right.bind (run row22007Orientation.signs 19 0x8675904385328132827143218132827194606520904381328271405154215321502171203210) = box22007_0_gram9_run0 :=
  box22007_0_gram9_run0_eq

private def box22007_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram9_run0 0 0 0 7 (191844888910561) false).map Grid.toRows)
private def box22007_0_gram9_left : Option (Grid 12) := box22007_0_gram9_leftRows.map Grid.ofRows
private theorem box22007_0_gram9_left_eq : splitChild? row22007Orientation.signs box22007_0_gram9_run0 0 0 0 7 (191844888910561) false = box22007_0_gram9_left := by decide +kernel

private def box22007_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram9_run0 0 0 0 7 (191844888910561) true).map Grid.toRows)
private def box22007_0_gram9_right : Option (Grid 12) := box22007_0_gram9_rightRows.map Grid.ofRows
private theorem box22007_0_gram9_right_eq : splitChild? row22007Orientation.signs box22007_0_gram9_run0 0 0 0 7 (191844888910561) true = box22007_0_gram9_right := by decide +kernel

private def box22007_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram9_left.bind (run row22007Orientation.signs 32 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276b265b065a684a1549043618285328432543281328032867182714051542143219460746065206120a5864276a684904361826072843281328271946074607120))).map Grid.toRows)
private def box22007_0_gram10_run0 : Option (Grid 12) := box22007_0_gram10_run0Rows.map Grid.ofRows
private theorem box22007_0_gram10_run0_eq : (box22007_0_gram9_left.bind (run row22007Orientation.signs 32 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276b265b065a684a1549043618285328432543281328032867182714051542143219460746065206120a5864276a684904361826072843281328271946074607120)) = box22007_0_gram10_run0 := by decide +kernel

private def box22007_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram10_run0.bind (run row22007Orientation.signs 32 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276))).map Grid.toRows)
private def box22007_0_gram10_run32 : Option (Grid 12) := box22007_0_gram10_run32Rows.map Grid.ofRows
private theorem box22007_0_gram10_run32_eq : (box22007_0_gram10_run0.bind (run row22007Orientation.signs 32 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276)) = box22007_0_gram10_run32 := by decide +kernel

private def box22007_0_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram10_run32.bind (run row22007Orientation.signs 2 0xba90a960))).map Grid.toRows)
private def box22007_0_gram10_run64 : Option (Grid 12) := box22007_0_gram10_run64Rows.map Grid.ofRows
private theorem box22007_0_gram10_run64_eq : (box22007_0_gram10_run32.bind (run row22007Orientation.signs 2 0xba90a960)) = box22007_0_gram10_run64 := by decide +kernel

private theorem box22007_0_gram10_run : box22007_0_gram9_left.bind (run row22007Orientation.signs 66 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276b265b065a684a1549043618285328432543281328032867182714051542143219460746065206120a5864276a684904361826072843281328271946074607120) = box22007_0_gram10_run64 :=
  run_from_eq row22007Orientation.signs 32 34 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276b265b065a684a1549043618285328432543281328032867182714051542143219460746065206120a5864276a684904361826072843281328271946074607120 box22007_0_gram10_run0_eq (run_from_eq row22007Orientation.signs 32 2 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276 box22007_0_gram10_run32_eq (box22007_0_gram10_run64_eq))

def box22007_0_gram10 : Tree 12 := .close 66 0xba90a960a640a0b9a086a9b5b065a0659043803286718271b69095609460a940a640a586a086b695a6849043b0528432a051405154214321802195609460a586a1864276b265b065a684a1549043618285328432543281328032867182714051542143219460746065206120a5864276a684904361826072843281328271946074607120
private theorem box22007_0_gram10_checked : box22007_0_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box22007_0_gram10_run (by decide +kernel)

private def box22007_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram9_right.bind (run row22007Orientation.signs 32 0x60424051542154a842a885a6867582a442a3a253a643a543a382853284328271432154764276a2b5b265a28354328132a381827174606520a586a1868675a6846182637260728532753284328132827173217120))).map Grid.toRows)
private def box22007_0_gram11_run0 : Option (Grid 12) := box22007_0_gram11_run0Rows.map Grid.ofRows
private theorem box22007_0_gram11_run0_eq : (box22007_0_gram9_right.bind (run row22007Orientation.signs 32 0x60424051542154a842a885a6867582a442a3a253a643a543a382853284328271432154764276a2b5b265a28354328132a381827174606520a586a1868675a6846182637260728532753284328132827173217120)) = box22007_0_gram11_run0 := by decide +kernel

private def box22007_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram11_run0.bind (run row22007Orientation.signs 10 0x60424051542154a842a885a6867582a442a3a253))).map Grid.toRows)
private def box22007_0_gram11_run32 : Option (Grid 12) := box22007_0_gram11_run32Rows.map Grid.ofRows
private theorem box22007_0_gram11_run32_eq : (box22007_0_gram11_run0.bind (run row22007Orientation.signs 10 0x60424051542154a842a885a6867582a442a3a253)) = box22007_0_gram11_run32 := by decide +kernel

private theorem box22007_0_gram11_run : box22007_0_gram9_right.bind (run row22007Orientation.signs 42 0x60424051542154a842a885a6867582a442a3a253a643a543a382853284328271432154764276a2b5b265a28354328132a381827174606520a586a1868675a6846182637260728532753284328132827173217120) = box22007_0_gram11_run32 :=
  run_from_eq row22007Orientation.signs 32 10 0x60424051542154a842a885a6867582a442a3a253a643a543a382853284328271432154764276a2b5b265a28354328132a381827174606520a586a1868675a6846182637260728532753284328132827173217120 box22007_0_gram11_run0_eq (box22007_0_gram11_run32_eq)

def box22007_0_gram11 : Tree 12 := .close 42 0x60424051542154a842a885a6867582a442a3a253a643a543a382853284328271432154764276a2b5b265a28354328132a381827174606520a586a1868675a6846182637260728532753284328132827173217120
private theorem box22007_0_gram11_checked : box22007_0_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box22007_0_gram11_run (by decide +kernel)

def box22007_0_gram9 : Tree 12 := .split 19 0x8675904385328132827143218132827194606520904381328271405154215321502171203210 0 7 (191844888910561) box22007_0_gram10 box22007_0_gram11
private theorem box22007_0_gram9_checked : box22007_0_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box22007_0_gram9_run box22007_0_gram9_left_eq box22007_0_gram9_right_eq box22007_0_gram10_checked box22007_0_gram11_checked

def box22007_0_gram7 : Tree 12 := .split 9 0x813282718132827186726072813282717120 1 2 (60820908172956) box22007_0_gram8 box22007_0_gram9
private theorem box22007_0_gram7_checked : box22007_0_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box22007_0_gram7_run box22007_0_gram7_left_eq box22007_0_gram7_right_eq box22007_0_gram8_checked box22007_0_gram9_checked

def box22007_0_gram3 : Tree 12 := .split 10 0x2153532150213210215365425432532143213210 0 7 (179532458775677) box22007_0_gram4 box22007_0_gram7
private theorem box22007_0_gram3_checked : box22007_0_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_0_gram3_run box22007_0_gram3_left_eq box22007_0_gram3_right_eq box22007_0_gram4_checked box22007_0_gram7_checked

private def box22007_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram2_right.bind (run row22007Orientation.signs 12 0x502121303210213032102130632032106542543221303210))).map Grid.toRows)
private def box22007_0_gram12_run0 : Option (Grid 12) := box22007_0_gram12_run0Rows.map Grid.ofRows
private theorem box22007_0_gram12_run0_eq : (box22007_0_gram2_right.bind (run row22007Orientation.signs 12 0x502121303210213032102130632032106542543221303210)) = box22007_0_gram12_run0 := by decide +kernel

private theorem box22007_0_gram12_run : box22007_0_gram2_right.bind (run row22007Orientation.signs 12 0x502121303210213032102130632032106542543221303210) = box22007_0_gram12_run0 :=
  box22007_0_gram12_run0_eq

private def box22007_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram12_run0 0 0 0 7 (179532458775677) false).map Grid.toRows)
private def box22007_0_gram12_left : Option (Grid 12) := box22007_0_gram12_leftRows.map Grid.ofRows
private theorem box22007_0_gram12_left_eq : splitChild? row22007Orientation.signs box22007_0_gram12_run0 0 0 0 7 (179532458775677) false = box22007_0_gram12_left := by decide +kernel

private def box22007_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram12_run0 0 0 0 7 (179532458775677) true).map Grid.toRows)
private def box22007_0_gram12_right : Option (Grid 12) := box22007_0_gram12_rightRows.map Grid.ofRows
private theorem box22007_0_gram12_right_eq : splitChild? row22007Orientation.signs box22007_0_gram12_run0 0 0 0 7 (179532458775677) true = box22007_0_gram12_right := by decide +kernel

private def box22007_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram12_left.bind (run row22007Orientation.signs 12 0x405154214276746040515421426054328672607282717120))).map Grid.toRows)
private def box22007_0_gram13_run0 : Option (Grid 12) := box22007_0_gram13_run0Rows.map Grid.ofRows
private theorem box22007_0_gram13_run0_eq : (box22007_0_gram12_left.bind (run row22007Orientation.signs 12 0x405154214276746040515421426054328672607282717120)) = box22007_0_gram13_run0 := by decide +kernel

private theorem box22007_0_gram13_run : box22007_0_gram12_left.bind (run row22007Orientation.signs 12 0x405154214276746040515421426054328672607282717120) = box22007_0_gram13_run0 :=
  box22007_0_gram13_run0_eq

private def box22007_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram13_run0 0 0 0 7 (167220028640793) false).map Grid.toRows)
private def box22007_0_gram13_left : Option (Grid 12) := box22007_0_gram13_leftRows.map Grid.ofRows
private theorem box22007_0_gram13_left_eq : splitChild? row22007Orientation.signs box22007_0_gram13_run0 0 0 0 7 (167220028640793) false = box22007_0_gram13_left := by decide +kernel

private def box22007_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram13_run0 0 0 0 7 (167220028640793) true).map Grid.toRows)
private def box22007_0_gram13_right : Option (Grid 12) := box22007_0_gram13_rightRows.map Grid.ofRows
private theorem box22007_0_gram13_right_eq : splitChild? row22007Orientation.signs box22007_0_gram13_run0 0 0 0 7 (167220028640793) true = box22007_0_gram13_right := by decide +kernel

private def box22007_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram13_left.bind (run row22007Orientation.signs 5 0x42104276407660727460))).map Grid.toRows)
private def box22007_0_gram14_run0 : Option (Grid 12) := box22007_0_gram14_run0Rows.map Grid.ofRows
private theorem box22007_0_gram14_run0_eq : (box22007_0_gram13_left.bind (run row22007Orientation.signs 5 0x42104276407660727460)) = box22007_0_gram14_run0 := by decide +kernel

private theorem box22007_0_gram14_run : box22007_0_gram13_left.bind (run row22007Orientation.signs 5 0x42104276407660727460) = box22007_0_gram14_run0 :=
  box22007_0_gram14_run0_eq

def box22007_0_gram14 : Tree 12 := .close 5 0x42104276407660727460
private theorem box22007_0_gram14_checked : box22007_0_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_0_gram14_run (by decide +kernel)

private def box22007_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram13_right.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5a940a64095baa5b985a6a586a086853286714051802195609460a940a6409510a086a674a764904354328132867185718271405154214321802194607460a0874276a764716490438132827140515421432180219460746042606520612060728132827165417120))).map Grid.toRows)
private def box22007_0_gram15_run0 : Option (Grid 12) := box22007_0_gram15_run0Rows.map Grid.ofRows
private theorem box22007_0_gram15_run0_eq : (box22007_0_gram13_right.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5a940a64095baa5b985a6a586a086853286714051802195609460a940a6409510a086a674a764904354328132867185718271405154214321802194607460a0874276a764716490438132827140515421432180219460746042606520612060728132827165417120)) = box22007_0_gram15_run0 := by decide +kernel

private def box22007_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram15_run0.bind (run row22007Orientation.signs 24 0x95baa5b9a586a9b5a940a64095baa5b985a6a586a086853286714051802195609460a940a6409510a086a674a7649043))).map Grid.toRows)
private def box22007_0_gram15_run32 : Option (Grid 12) := box22007_0_gram15_run32Rows.map Grid.ofRows
private theorem box22007_0_gram15_run32_eq : (box22007_0_gram15_run0.bind (run row22007Orientation.signs 24 0x95baa5b9a586a9b5a940a64095baa5b985a6a586a086853286714051802195609460a940a6409510a086a674a7649043)) = box22007_0_gram15_run32 := by decide +kernel

private theorem box22007_0_gram15_run : box22007_0_gram13_right.bind (run row22007Orientation.signs 56 0x95baa5b9a586a9b5a940a64095baa5b985a6a586a086853286714051802195609460a940a6409510a086a674a764904354328132867185718271405154214321802194607460a0874276a764716490438132827140515421432180219460746042606520612060728132827165417120) = box22007_0_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 24 0x95baa5b9a586a9b5a940a64095baa5b985a6a586a086853286714051802195609460a940a6409510a086a674a764904354328132867185718271405154214321802194607460a0874276a764716490438132827140515421432180219460746042606520612060728132827165417120 box22007_0_gram15_run0_eq (box22007_0_gram15_run32_eq)

def box22007_0_gram15 : Tree 12 := .close 56 0x95baa5b9a586a9b5a940a64095baa5b985a6a586a086853286714051802195609460a940a6409510a086a674a764904354328132867185718271405154214321802194607460a0874276a764716490438132827140515421432180219460746042606520612060728132827165417120
private theorem box22007_0_gram15_checked : box22007_0_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box22007_0_gram15_run (by decide +kernel)

def box22007_0_gram13 : Tree 12 := .split 12 0x405154214276746040515421426054328672607282717120 0 7 (167220028640793) box22007_0_gram14 box22007_0_gram15
private theorem box22007_0_gram13_checked : box22007_0_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box22007_0_gram13_run box22007_0_gram13_left_eq box22007_0_gram13_right_eq box22007_0_gram14_checked box22007_0_gram15_checked

private def box22007_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram12_right.bind (run row22007Orientation.signs 4 0x8632827173207120))).map Grid.toRows)
private def box22007_0_gram16_run0 : Option (Grid 12) := box22007_0_gram16_run0Rows.map Grid.ofRows
private theorem box22007_0_gram16_run0_eq : (box22007_0_gram12_right.bind (run row22007Orientation.signs 4 0x8632827173207120)) = box22007_0_gram16_run0 := by decide +kernel

private theorem box22007_0_gram16_run : box22007_0_gram12_right.bind (run row22007Orientation.signs 4 0x8632827173207120) = box22007_0_gram16_run0 :=
  box22007_0_gram16_run0_eq

private def box22007_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram16_run0 0 0 0 7 (191844888910561) false).map Grid.toRows)
private def box22007_0_gram16_left : Option (Grid 12) := box22007_0_gram16_leftRows.map Grid.ofRows
private theorem box22007_0_gram16_left_eq : splitChild? row22007Orientation.signs box22007_0_gram16_run0 0 0 0 7 (191844888910561) false = box22007_0_gram16_left := by decide +kernel

private def box22007_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram16_run0 0 0 0 7 (191844888910561) true).map Grid.toRows)
private def box22007_0_gram16_right : Option (Grid 12) := box22007_0_gram16_rightRows.map Grid.ofRows
private theorem box22007_0_gram16_right_eq : splitChild? row22007Orientation.signs box22007_0_gram16_run0 0 0 0 7 (191844888910561) true = box22007_0_gram16_right := by decide +kernel

private def box22007_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram16_left.bind (run row22007Orientation.signs 30 0x427690439460746040515432432142767460405154324321427674608132827140515421427674608132827140515421427674606372607254327120))).map Grid.toRows)
private def box22007_0_gram17_run0 : Option (Grid 12) := box22007_0_gram17_run0Rows.map Grid.ofRows
private theorem box22007_0_gram17_run0_eq : (box22007_0_gram16_left.bind (run row22007Orientation.signs 30 0x427690439460746040515432432142767460405154324321427674608132827140515421427674608132827140515421427674606372607254327120)) = box22007_0_gram17_run0 := by decide +kernel

private theorem box22007_0_gram17_run : box22007_0_gram16_left.bind (run row22007Orientation.signs 30 0x427690439460746040515432432142767460405154324321427674608132827140515421427674608132827140515421427674606372607254327120) = box22007_0_gram17_run0 :=
  box22007_0_gram17_run0_eq

private def box22007_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram17_run0 0 0 1 2 (86996262235487) false).map Grid.toRows)
private def box22007_0_gram17_left : Option (Grid 12) := box22007_0_gram17_leftRows.map Grid.ofRows
private theorem box22007_0_gram17_left_eq : splitChild? row22007Orientation.signs box22007_0_gram17_run0 0 0 1 2 (86996262235487) false = box22007_0_gram17_left := by decide +kernel

private def box22007_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram17_run0 0 0 1 2 (86996262235487) true).map Grid.toRows)
private def box22007_0_gram17_right : Option (Grid 12) := box22007_0_gram17_rightRows.map Grid.ofRows
private theorem box22007_0_gram17_right_eq : splitChild? row22007Orientation.signs box22007_0_gram17_run0 0 0 1 2 (86996262235487) true = box22007_0_gram17_right := by decide +kernel

private def box22007_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram17_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a065a56095609460a940a6409510a086a0514051a586a186a684a1549143904384328132803286718571827165415421432150219460712061203210))).map Grid.toRows)
private def box22007_0_gram18_run0 : Option (Grid 12) := box22007_0_gram18_run0Rows.map Grid.ofRows
private theorem box22007_0_gram18_run0_eq : (box22007_0_gram17_left.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a065a56095609460a940a6409510a086a0514051a586a186a684a1549143904384328132803286718571827165415421432150219460712061203210)) = box22007_0_gram18_run0 := by decide +kernel

private def box22007_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram18_run0.bind (run row22007Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box22007_0_gram18_run32 : Option (Grid 12) := box22007_0_gram18_run32Rows.map Grid.ofRows
private theorem box22007_0_gram18_run32_eq : (box22007_0_gram18_run0.bind (run row22007Orientation.signs 1 0x40a9)) = box22007_0_gram18_run32 := by decide +kernel

private theorem box22007_0_gram18_run : box22007_0_gram17_left.bind (run row22007Orientation.signs 33 0x40a9a086a9b5a065a56095609460a940a6409510a086a0514051a586a186a684a1549143904384328132803286718571827165415421432150219460712061203210) = box22007_0_gram18_run32 :=
  run_from_eq row22007Orientation.signs 32 1 0x40a9a086a9b5a065a56095609460a940a6409510a086a0514051a586a186a684a1549143904384328132803286718571827165415421432150219460712061203210 box22007_0_gram18_run0_eq (box22007_0_gram18_run32_eq)

def box22007_0_gram18 : Tree 12 := .close 33 0x40a9a086a9b5a065a56095609460a940a6409510a086a0514051a586a186a684a1549143904384328132803286718571827165415421432150219460712061203210
private theorem box22007_0_gram18_checked : box22007_0_gram18.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box22007_0_gram18_run (by decide +kernel)

private def box22007_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram17_right.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a684a974a05490438432803286718271a751a051405154214321802150219560946074604260954021306520712061203210a586a186a684a154904361728532753265328432813286718271405154217321532143215021946021306320712061203210))).map Grid.toRows)
private def box22007_0_gram19_run0 : Option (Grid 12) := box22007_0_gram19_run0Rows.map Grid.ofRows
private theorem box22007_0_gram19_run0_eq : (box22007_0_gram17_right.bind (run row22007Orientation.signs 32 0x40a9a086a9b5a684a974a05490438432803286718271a751a051405154214321802150219560946074604260954021306520712061203210a586a186a684a154904361728532753265328432813286718271405154217321532143215021946021306320712061203210)) = box22007_0_gram19_run0 := by decide +kernel

private def box22007_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram19_run0.bind (run row22007Orientation.signs 21 0x40a9a086a9b5a684a974a05490438432803286718271a751a05140515421432180215021956094607460))).map Grid.toRows)
private def box22007_0_gram19_run32 : Option (Grid 12) := box22007_0_gram19_run32Rows.map Grid.ofRows
private theorem box22007_0_gram19_run32_eq : (box22007_0_gram19_run0.bind (run row22007Orientation.signs 21 0x40a9a086a9b5a684a974a05490438432803286718271a751a05140515421432180215021956094607460)) = box22007_0_gram19_run32 := by decide +kernel

private theorem box22007_0_gram19_run : box22007_0_gram17_right.bind (run row22007Orientation.signs 53 0x40a9a086a9b5a684a974a05490438432803286718271a751a051405154214321802150219560946074604260954021306520712061203210a586a186a684a154904361728532753265328432813286718271405154217321532143215021946021306320712061203210) = box22007_0_gram19_run32 :=
  run_from_eq row22007Orientation.signs 32 21 0x40a9a086a9b5a684a974a05490438432803286718271a751a051405154214321802150219560946074604260954021306520712061203210a586a186a684a154904361728532753265328432813286718271405154217321532143215021946021306320712061203210 box22007_0_gram19_run0_eq (box22007_0_gram19_run32_eq)

def box22007_0_gram19 : Tree 12 := .close 53 0x40a9a086a9b5a684a974a05490438432803286718271a751a051405154214321802150219560946074604260954021306520712061203210a586a186a684a154904361728532753265328432813286718271405154217321532143215021946021306320712061203210
private theorem box22007_0_gram19_checked : box22007_0_gram19.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box22007_0_gram19_run (by decide +kernel)

def box22007_0_gram17 : Tree 12 := .split 30 0x427690439460746040515432432142767460405154324321427674608132827140515421427674608132827140515421427674606372607254327120 1 2 (86996262235487) box22007_0_gram18 box22007_0_gram19
private theorem box22007_0_gram17_checked : box22007_0_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box22007_0_gram17_run box22007_0_gram17_left_eq box22007_0_gram17_right_eq box22007_0_gram18_checked box22007_0_gram19_checked

private def box22007_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram16_right.bind (run row22007Orientation.signs 29 0x94604276b26590436532813294607460904353718271405143215476427675326532543281325371827194607460637260727532432173207120))).map Grid.toRows)
private def box22007_0_gram20_run0 : Option (Grid 12) := box22007_0_gram20_run0Rows.map Grid.ofRows
private theorem box22007_0_gram20_run0_eq : (box22007_0_gram16_right.bind (run row22007Orientation.signs 29 0x94604276b26590436532813294607460904353718271405143215476427675326532543281325371827194607460637260727532432173207120)) = box22007_0_gram20_run0 := by decide +kernel

private theorem box22007_0_gram20_run : box22007_0_gram16_right.bind (run row22007Orientation.signs 29 0x94604276b26590436532813294607460904353718271405143215476427675326532543281325371827194607460637260727532432173207120) = box22007_0_gram20_run0 :=
  box22007_0_gram20_run0_eq

private def box22007_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram20_run0 0 0 1 2 (86996262235487) false).map Grid.toRows)
private def box22007_0_gram20_left : Option (Grid 12) := box22007_0_gram20_leftRows.map Grid.ofRows
private theorem box22007_0_gram20_left_eq : splitChild? row22007Orientation.signs box22007_0_gram20_run0 0 0 1 2 (86996262235487) false = box22007_0_gram20_left := by decide +kernel

private def box22007_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_0_gram20_run0 0 0 1 2 (86996262235487) true).map Grid.toRows)
private def box22007_0_gram20_right : Option (Grid 12) := box22007_0_gram20_rightRows.map Grid.ofRows
private theorem box22007_0_gram20_right_eq : splitChild? row22007Orientation.signs box22007_0_gram20_run0 0 0 1 2 (86996262235487) true = box22007_0_gram20_right := by decide +kernel

private def box22007_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram20_left.bind (run row22007Orientation.signs 32 0x86b586a5a685b865b8a485a485328432867182715421b690b490a560a64054a8a586a0864276a065a68490436182b052853284328132803286718271a051946074606520a586a186b265b065a684a15490436172653284328132867185718271405154215321432150216320712061203210))).map Grid.toRows)
private def box22007_0_gram21_run0 : Option (Grid 12) := box22007_0_gram21_run0Rows.map Grid.ofRows
private theorem box22007_0_gram21_run0_eq : (box22007_0_gram20_left.bind (run row22007Orientation.signs 32 0x86b586a5a685b865b8a485a485328432867182715421b690b490a560a64054a8a586a0864276a065a68490436182b052853284328132803286718271a051946074606520a586a186b265b065a684a15490436172653284328132867185718271405154215321432150216320712061203210)) = box22007_0_gram21_run0 := by decide +kernel

private def box22007_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram21_run0.bind (run row22007Orientation.signs 25 0x86b586a5a685b865b8a485a485328432867182715421b690b490a560a64054a8a586a0864276a065a68490436182b0528532))).map Grid.toRows)
private def box22007_0_gram21_run32 : Option (Grid 12) := box22007_0_gram21_run32Rows.map Grid.ofRows
private theorem box22007_0_gram21_run32_eq : (box22007_0_gram21_run0.bind (run row22007Orientation.signs 25 0x86b586a5a685b865b8a485a485328432867182715421b690b490a560a64054a8a586a0864276a065a68490436182b0528532)) = box22007_0_gram21_run32 := by decide +kernel

private theorem box22007_0_gram21_run : box22007_0_gram20_left.bind (run row22007Orientation.signs 57 0x86b586a5a685b865b8a485a485328432867182715421b690b490a560a64054a8a586a0864276a065a68490436182b052853284328132803286718271a051946074606520a586a186b265b065a684a15490436172653284328132867185718271405154215321432150216320712061203210) = box22007_0_gram21_run32 :=
  run_from_eq row22007Orientation.signs 32 25 0x86b586a5a685b865b8a485a485328432867182715421b690b490a560a64054a8a586a0864276a065a68490436182b052853284328132803286718271a051946074606520a586a186b265b065a684a15490436172653284328132867185718271405154215321432150216320712061203210 box22007_0_gram21_run0_eq (box22007_0_gram21_run32_eq)

def box22007_0_gram21 : Tree 12 := .close 57 0x86b586a5a685b865b8a485a485328432867182715421b690b490a560a64054a8a586a0864276a065a68490436182b052853284328132803286718271a051946074606520a586a186b265b065a684a15490436172653284328132867185718271405154215321432150216320712061203210
private theorem box22007_0_gram21_checked : box22007_0_gram21.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box22007_0_gram21_run (by decide +kernel)

private def box22007_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram20_right.bind (run row22007Orientation.signs 32 0xb960b650b64065b940a9b096a086a9b5b685b065a065b8a4a684b69390436372b352853265328432803286718271405154217321532143215021b490956094604260213071203210a586b265b065a684a043904363726172b05285326532843281328671827140515421732153214321502121306320712061203210))).map Grid.toRows)
private def box22007_0_gram22_run0 : Option (Grid 12) := box22007_0_gram22_run0Rows.map Grid.ofRows
private theorem box22007_0_gram22_run0_eq : (box22007_0_gram20_right.bind (run row22007Orientation.signs 32 0xb960b650b64065b940a9b096a086a9b5b685b065a065b8a4a684b69390436372b352853265328432803286718271405154217321532143215021b490956094604260213071203210a586b265b065a684a043904363726172b05285326532843281328671827140515421732153214321502121306320712061203210)) = box22007_0_gram22_run0 := by decide +kernel

private def box22007_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_0_gram22_run0.bind (run row22007Orientation.signs 30 0xb960b650b64065b940a9b096a086a9b5b685b065a065b8a4a684b69390436372b352853265328432803286718271405154217321532143215021b490))).map Grid.toRows)
private def box22007_0_gram22_run32 : Option (Grid 12) := box22007_0_gram22_run32Rows.map Grid.ofRows
private theorem box22007_0_gram22_run32_eq : (box22007_0_gram22_run0.bind (run row22007Orientation.signs 30 0xb960b650b64065b940a9b096a086a9b5b685b065a065b8a4a684b69390436372b352853265328432803286718271405154217321532143215021b490)) = box22007_0_gram22_run32 := by decide +kernel

private theorem box22007_0_gram22_run : box22007_0_gram20_right.bind (run row22007Orientation.signs 62 0xb960b650b64065b940a9b096a086a9b5b685b065a065b8a4a684b69390436372b352853265328432803286718271405154217321532143215021b490956094604260213071203210a586b265b065a684a043904363726172b05285326532843281328671827140515421732153214321502121306320712061203210) = box22007_0_gram22_run32 :=
  run_from_eq row22007Orientation.signs 32 30 0xb960b650b64065b940a9b096a086a9b5b685b065a065b8a4a684b69390436372b352853265328432803286718271405154217321532143215021b490956094604260213071203210a586b265b065a684a043904363726172b05285326532843281328671827140515421732153214321502121306320712061203210 box22007_0_gram22_run0_eq (box22007_0_gram22_run32_eq)

def box22007_0_gram22 : Tree 12 := .close 62 0xb960b650b64065b940a9b096a086a9b5b685b065a065b8a4a684b69390436372b352853265328432803286718271405154217321532143215021b490956094604260213071203210a586b265b065a684a043904363726172b05285326532843281328671827140515421732153214321502121306320712061203210
private theorem box22007_0_gram22_checked : box22007_0_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box22007_0_gram22_run (by decide +kernel)

def box22007_0_gram20 : Tree 12 := .split 29 0x94604276b26590436532813294607460904353718271405143215476427675326532543281325371827194607460637260727532432173207120 1 2 (86996262235487) box22007_0_gram21 box22007_0_gram22
private theorem box22007_0_gram20_checked : box22007_0_gram20.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box22007_0_gram20_run box22007_0_gram20_left_eq box22007_0_gram20_right_eq box22007_0_gram21_checked box22007_0_gram22_checked

def box22007_0_gram16 : Tree 12 := .split 4 0x8632827173207120 0 7 (191844888910561) box22007_0_gram17 box22007_0_gram20
private theorem box22007_0_gram16_checked : box22007_0_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box22007_0_gram16_run box22007_0_gram16_left_eq box22007_0_gram16_right_eq box22007_0_gram17_checked box22007_0_gram20_checked

def box22007_0_gram12 : Tree 12 := .split 12 0x502121303210213032102130632032106542543221303210 0 7 (179532458775677) box22007_0_gram13 box22007_0_gram16
private theorem box22007_0_gram12_checked : box22007_0_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_0_gram12_run box22007_0_gram12_left_eq box22007_0_gram12_right_eq box22007_0_gram13_checked box22007_0_gram16_checked

def box22007_0_gram2 : Tree 12 := .split 0 0x0 1 2 (76634095005883) box22007_0_gram3 box22007_0_gram12
private theorem box22007_0_gram2_checked : box22007_0_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_0_gram2_run box22007_0_gram2_left_eq box22007_0_gram2_right_eq box22007_0_gram3_checked box22007_0_gram12_checked

def box22007_0_gram0 : Tree 12 := .split 9 0x213032107064215385317490946021303210 0 7 (154907598505909) box22007_0_gram1 box22007_0_gram2
private theorem box22007_0_gram0_checked : box22007_0_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_0_start = true :=
  Tree.checkToFrom_split_eq box22007_0_gram0_run box22007_0_gram0_left_eq box22007_0_gram0_right_eq box22007_0_gram1_checked box22007_0_gram2_checked

def box22007_0 : CoherenceTree 12 := .box box22007_0_gram0

theorem box22007_0_checked : box22007_0.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box22007_0_gram0)
    box22007_0_start_eq box22007_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
