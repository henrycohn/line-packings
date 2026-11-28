module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28716 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28716_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28716Pattern row28716Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box28716_5_start : Option (Grid 12) := box28716_5_startRows.map Grid.ofRows
private theorem box28716_5_start_eq : (some (angleStart row28716Pattern row28716Cuts (208221114021707, 208590549928640))) = box28716_5_start := by decide +kernel

private def box28716_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_start.bind (run row28716Orientation.signs 32 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a085ba60a8b198a1b591a3a983a85385bab198a1b5b9a3a853503185ba53bab198b3a5b1a5a5b3b9a391a3ba53a853a15385ba53bab3a5a5b385a3ba53a8538671))).map Grid.toRows)
private def box28716_5_gram0_run0 : Option (Grid 12) := box28716_5_gram0_run0Rows.map Grid.ofRows
private theorem box28716_5_gram0_run0_eq : (box28716_5_start.bind (run row28716Orientation.signs 32 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a085ba60a8b198a1b591a3a983a85385bab198a1b5b9a3a853503185ba53bab198b3a5b1a5a5b3b9a391a3ba53a853a15385ba53bab3a5a5b385a3ba53a8538671)) = box28716_5_gram0_run0 := by decide +kernel

private def box28716_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram0_run0.bind (run row28716Orientation.signs 32 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a0))).map Grid.toRows)
private def box28716_5_gram0_run32 : Option (Grid 12) := box28716_5_gram0_run32Rows.map Grid.ofRows
private theorem box28716_5_gram0_run32_eq : (box28716_5_gram0_run0.bind (run row28716Orientation.signs 32 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a0)) = box28716_5_gram0_run32 := by decide +kernel

private def box28716_5_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram0_run32.bind (run row28716Orientation.signs 2 0xb198a1b5))).map Grid.toRows)
private def box28716_5_gram0_run64 : Option (Grid 12) := box28716_5_gram0_run64Rows.map Grid.ofRows
private theorem box28716_5_gram0_run64_eq : (box28716_5_gram0_run32.bind (run row28716Orientation.signs 2 0xb198a1b5)) = box28716_5_gram0_run64 := by decide +kernel

private theorem box28716_5_gram0_run : box28716_5_start.bind (run row28716Orientation.signs 66 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a085ba60a8b198a1b591a3a983a85385bab198a1b5b9a3a853503185ba53bab198b3a5b1a5a5b3b9a391a3ba53a853a15385ba53bab3a5a5b385a3ba53a8538671) = box28716_5_gram0_run64 :=
  run_from_eq row28716Orientation.signs 32 34 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a085ba60a8b198a1b591a3a983a85385bab198a1b5b9a3a853503185ba53bab198b3a5b1a5a5b3b9a391a3ba53a853a15385ba53bab3a5a5b385a3ba53a8538671 box28716_5_gram0_run0_eq (run_from_eq row28716Orientation.signs 32 2 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a0 box28716_5_gram0_run32_eq (box28716_5_gram0_run64_eq))

private def box28716_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram0_run64 0 0 3 4 (125822252558863) false).map Grid.toRows)
private def box28716_5_gram0_left : Option (Grid 12) := box28716_5_gram0_leftRows.map Grid.ofRows
private theorem box28716_5_gram0_left_eq : splitChild? row28716Orientation.signs box28716_5_gram0_run64 0 0 3 4 (125822252558863) false = box28716_5_gram0_left := by decide +kernel

private def box28716_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram0_run64 0 0 3 4 (125822252558863) true).map Grid.toRows)
private def box28716_5_gram0_right : Option (Grid 12) := box28716_5_gram0_rightRows.map Grid.ofRows
private theorem box28716_5_gram0_right_eq : splitChild? row28716Orientation.signs box28716_5_gram0_run64 0 0 3 4 (125822252558863) true = box28716_5_gram0_right := by decide +kernel

private def box28716_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram0_left.bind (run row28716Orientation.signs 5 0x61a891a3869161a843a5))).map Grid.toRows)
private def box28716_5_gram1_run0 : Option (Grid 12) := box28716_5_gram1_run0Rows.map Grid.ofRows
private theorem box28716_5_gram1_run0_eq : (box28716_5_gram0_left.bind (run row28716Orientation.signs 5 0x61a891a3869161a843a5)) = box28716_5_gram1_run0 := by decide +kernel

private theorem box28716_5_gram1_run : box28716_5_gram0_left.bind (run row28716Orientation.signs 5 0x61a891a3869161a843a5) = box28716_5_gram1_run0 :=
  box28716_5_gram1_run0_eq

private def box28716_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram1_run0 0 0 4 8 (-95594433678113) false).map Grid.toRows)
private def box28716_5_gram1_left : Option (Grid 12) := box28716_5_gram1_leftRows.map Grid.ofRows
private theorem box28716_5_gram1_left_eq : splitChild? row28716Orientation.signs box28716_5_gram1_run0 0 0 4 8 (-95594433678113) false = box28716_5_gram1_left := by decide +kernel

private def box28716_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram1_run0 0 0 4 8 (-95594433678113) true).map Grid.toRows)
private def box28716_5_gram1_right : Option (Grid 12) := box28716_5_gram1_rightRows.map Grid.ofRows
private theorem box28716_5_gram1_right_eq : splitChild? row28716Orientation.signs box28716_5_gram1_run0 0 0 4 8 (-95594433678113) true = box28716_5_gram1_right := by decide +kernel

private def box28716_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram1_left.bind (run row28716Orientation.signs 22 0x961061a890a6a096a143604286916491609142314031942143213240321061a8428743a58691829154812190))).map Grid.toRows)
private def box28716_5_gram2_run0 : Option (Grid 12) := box28716_5_gram2_run0Rows.map Grid.ofRows
private theorem box28716_5_gram2_run0_eq : (box28716_5_gram1_left.bind (run row28716Orientation.signs 22 0x961061a890a6a096a143604286916491609142314031942143213240321061a8428743a58691829154812190)) = box28716_5_gram2_run0 := by decide +kernel

private theorem box28716_5_gram2_run : box28716_5_gram1_left.bind (run row28716Orientation.signs 22 0x961061a890a6a096a143604286916491609142314031942143213240321061a8428743a58691829154812190) = box28716_5_gram2_run0 :=
  box28716_5_gram2_run0_eq

def box28716_5_gram2 : Tree 12 := .close 22 0x961061a890a6a096a143604286916491609142314031942143213240321061a8428743a58691829154812190
private theorem box28716_5_gram2_checked : box28716_5_gram2.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box28716_5_gram2_run (by decide +kernel)

private def box28716_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram1_right.bind (run row28716Orientation.signs 3 0x321064312190))).map Grid.toRows)
private def box28716_5_gram3_run0 : Option (Grid 12) := box28716_5_gram3_run0Rows.map Grid.ofRows
private theorem box28716_5_gram3_run0_eq : (box28716_5_gram1_right.bind (run row28716Orientation.signs 3 0x321064312190)) = box28716_5_gram3_run0 := by decide +kernel

private theorem box28716_5_gram3_run : box28716_5_gram1_right.bind (run row28716Orientation.signs 3 0x321064312190) = box28716_5_gram3_run0 :=
  box28716_5_gram3_run0_eq

private def box28716_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram3_run0 0 0 4 8 (-61091297581286) false).map Grid.toRows)
private def box28716_5_gram3_left : Option (Grid 12) := box28716_5_gram3_leftRows.map Grid.ofRows
private theorem box28716_5_gram3_left_eq : splitChild? row28716Orientation.signs box28716_5_gram3_run0 0 0 4 8 (-61091297581286) false = box28716_5_gram3_left := by decide +kernel

private def box28716_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram3_run0 0 0 4 8 (-61091297581286) true).map Grid.toRows)
private def box28716_5_gram3_right : Option (Grid 12) := box28716_5_gram3_rightRows.map Grid.ofRows
private theorem box28716_5_gram3_right_eq : splitChild? row28716Orientation.signs box28716_5_gram3_run0 0 0 4 8 (-61091297581286) true = box28716_5_gram3_right := by decide +kernel

private def box28716_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram3_left.bind (run row28716Orientation.signs 3 0xa7b8b7849481))).map Grid.toRows)
private def box28716_5_gram4_run0 : Option (Grid 12) := box28716_5_gram4_run0Rows.map Grid.ofRows
private theorem box28716_5_gram4_run0_eq : (box28716_5_gram3_left.bind (run row28716Orientation.signs 3 0xa7b8b7849481)) = box28716_5_gram4_run0 := by decide +kernel

private theorem box28716_5_gram4_run : box28716_5_gram3_left.bind (run row28716Orientation.signs 3 0xa7b8b7849481) = box28716_5_gram4_run0 :=
  box28716_5_gram4_run0_eq

private def box28716_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram4_run0 0 0 3 4 (95448991557120) false).map Grid.toRows)
private def box28716_5_gram4_left : Option (Grid 12) := box28716_5_gram4_leftRows.map Grid.ofRows
private theorem box28716_5_gram4_left_eq : splitChild? row28716Orientation.signs box28716_5_gram4_run0 0 0 3 4 (95448991557120) false = box28716_5_gram4_left := by decide +kernel

private def box28716_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram4_run0 0 0 3 4 (95448991557120) true).map Grid.toRows)
private def box28716_5_gram4_right : Option (Grid 12) := box28716_5_gram4_rightRows.map Grid.ofRows
private theorem box28716_5_gram4_right_eq : splitChild? row28716Orientation.signs box28716_5_gram4_run0 0 0 3 4 (95448991557120) true = box28716_5_gram4_right := by decide +kernel

private def box28716_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram4_left.bind (run row28716Orientation.signs 4 0x9384849394839431))).map Grid.toRows)
private def box28716_5_gram5_run0 : Option (Grid 12) := box28716_5_gram5_run0Rows.map Grid.ofRows
private theorem box28716_5_gram5_run0_eq : (box28716_5_gram4_left.bind (run row28716Orientation.signs 4 0x9384849394839431)) = box28716_5_gram5_run0 := by decide +kernel

private theorem box28716_5_gram5_run : box28716_5_gram4_left.bind (run row28716Orientation.signs 4 0x9384849394839431) = box28716_5_gram5_run0 :=
  box28716_5_gram5_run0_eq

def box28716_5_gram5 : Tree 12 := .close 4 0x9384849394839431
private theorem box28716_5_gram5_checked : box28716_5_gram5.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box28716_5_gram5_run (by decide +kernel)

private def box28716_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram4_right.bind (run row28716Orientation.signs 32 0x64a82197b287428791a3829182719721a1b571b4b19891a3b9323240b2874287a1b5829182712190b198219771b491a3a1b5b198b9323240b28742878691829191a382712197a1b571b44290b198b97494a34031))).map Grid.toRows)
private def box28716_5_gram6_run0 : Option (Grid 12) := box28716_5_gram6_run0Rows.map Grid.ofRows
private theorem box28716_5_gram6_run0_eq : (box28716_5_gram4_right.bind (run row28716Orientation.signs 32 0x64a82197b287428791a3829182719721a1b571b4b19891a3b9323240b2874287a1b5829182712190b198219771b491a3a1b5b198b9323240b28742878691829191a382712197a1b571b44290b198b97494a34031)) = box28716_5_gram6_run0 := by decide +kernel

private def box28716_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram6_run0.bind (run row28716Orientation.signs 10 0x64a82197b287428791a3829182719721a1b571b4))).map Grid.toRows)
private def box28716_5_gram6_run32 : Option (Grid 12) := box28716_5_gram6_run32Rows.map Grid.ofRows
private theorem box28716_5_gram6_run32_eq : (box28716_5_gram6_run0.bind (run row28716Orientation.signs 10 0x64a82197b287428791a3829182719721a1b571b4)) = box28716_5_gram6_run32 := by decide +kernel

private theorem box28716_5_gram6_run : box28716_5_gram4_right.bind (run row28716Orientation.signs 42 0x64a82197b287428791a3829182719721a1b571b4b19891a3b9323240b2874287a1b5829182712190b198219771b491a3a1b5b198b9323240b28742878691829191a382712197a1b571b44290b198b97494a34031) = box28716_5_gram6_run32 :=
  run_from_eq row28716Orientation.signs 32 10 0x64a82197b287428791a3829182719721a1b571b4b19891a3b9323240b2874287a1b5829182712190b198219771b491a3a1b5b198b9323240b28742878691829191a382712197a1b571b44290b198b97494a34031 box28716_5_gram6_run0_eq (box28716_5_gram6_run32_eq)

private def box28716_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram6_run32 0 0 4 8 (-78342865629700) false).map Grid.toRows)
private def box28716_5_gram6_left : Option (Grid 12) := box28716_5_gram6_leftRows.map Grid.ofRows
private theorem box28716_5_gram6_left_eq : splitChild? row28716Orientation.signs box28716_5_gram6_run32 0 0 4 8 (-78342865629700) false = box28716_5_gram6_left := by decide +kernel

private def box28716_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_5_gram6_run32 0 0 4 8 (-78342865629700) true).map Grid.toRows)
private def box28716_5_gram6_right : Option (Grid 12) := box28716_5_gram6_rightRows.map Grid.ofRows
private theorem box28716_5_gram6_right_eq : splitChild? row28716Orientation.signs box28716_5_gram6_run32 0 0 4 8 (-78342865629700) true = box28716_5_gram6_right := by decide +kernel

private def box28716_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram6_left.bind (run row28716Orientation.signs 17 0x9062904260426091423140314321924032409420642061a842878291609194812190))).map Grid.toRows)
private def box28716_5_gram7_run0 : Option (Grid 12) := box28716_5_gram7_run0Rows.map Grid.ofRows
private theorem box28716_5_gram7_run0_eq : (box28716_5_gram6_left.bind (run row28716Orientation.signs 17 0x9062904260426091423140314321924032409420642061a842878291609194812190)) = box28716_5_gram7_run0 := by decide +kernel

private theorem box28716_5_gram7_run : box28716_5_gram6_left.bind (run row28716Orientation.signs 17 0x9062904260426091423140314321924032409420642061a842878291609194812190) = box28716_5_gram7_run0 :=
  box28716_5_gram7_run0_eq

def box28716_5_gram7 : Tree 12 := .close 17 0x9062904260426091423140314321924032409420642061a842878291609194812190
private theorem box28716_5_gram7_checked : box28716_5_gram7.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box28716_5_gram7_run (by decide +kernel)

private def box28716_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram6_right.bind (run row28716Orientation.signs 23 0x946294329281827142902190942032102197428792a681a471a4a784a284a184a2b3829142919481827197212190))).map Grid.toRows)
private def box28716_5_gram8_run0 : Option (Grid 12) := box28716_5_gram8_run0Rows.map Grid.ofRows
private theorem box28716_5_gram8_run0_eq : (box28716_5_gram6_right.bind (run row28716Orientation.signs 23 0x946294329281827142902190942032102197428792a681a471a4a784a284a184a2b3829142919481827197212190)) = box28716_5_gram8_run0 := by decide +kernel

private theorem box28716_5_gram8_run : box28716_5_gram6_right.bind (run row28716Orientation.signs 23 0x946294329281827142902190942032102197428792a681a471a4a784a284a184a2b3829142919481827197212190) = box28716_5_gram8_run0 :=
  box28716_5_gram8_run0_eq

def box28716_5_gram8 : Tree 12 := .close 23 0x946294329281827142902190942032102197428792a681a471a4a784a284a184a2b3829142919481827197212190
private theorem box28716_5_gram8_checked : box28716_5_gram8.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box28716_5_gram8_run (by decide +kernel)

def box28716_5_gram6 : Tree 12 := .split 42 0x64a82197b287428791a3829182719721a1b571b4b19891a3b9323240b2874287a1b5829182712190b198219771b491a3a1b5b198b9323240b28742878691829191a382712197a1b571b44290b198b97494a34031 4 8 (-78342865629700) box28716_5_gram7 box28716_5_gram8
private theorem box28716_5_gram6_checked : box28716_5_gram6.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box28716_5_gram6_run box28716_5_gram6_left_eq box28716_5_gram6_right_eq box28716_5_gram7_checked box28716_5_gram8_checked

def box28716_5_gram4 : Tree 12 := .split 3 0xa7b8b7849481 3 4 (95448991557120) box28716_5_gram5 box28716_5_gram6
private theorem box28716_5_gram4_checked : box28716_5_gram4.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box28716_5_gram4_run box28716_5_gram4_left_eq box28716_5_gram4_right_eq box28716_5_gram5_checked box28716_5_gram6_checked

private def box28716_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram3_right.bind (run row28716Orientation.signs 5 0xb8748493948343919481))).map Grid.toRows)
private def box28716_5_gram9_run0 : Option (Grid 12) := box28716_5_gram9_run0Rows.map Grid.ofRows
private theorem box28716_5_gram9_run0_eq : (box28716_5_gram3_right.bind (run row28716Orientation.signs 5 0xb8748493948343919481)) = box28716_5_gram9_run0 := by decide +kernel

private theorem box28716_5_gram9_run : box28716_5_gram3_right.bind (run row28716Orientation.signs 5 0xb8748493948343919481) = box28716_5_gram9_run0 :=
  box28716_5_gram9_run0_eq

def box28716_5_gram9 : Tree 12 := .close 5 0xb8748493948343919481
private theorem box28716_5_gram9_checked : box28716_5_gram9.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box28716_5_gram9_run (by decide +kernel)

def box28716_5_gram3 : Tree 12 := .split 3 0x321064312190 4 8 (-61091297581286) box28716_5_gram4 box28716_5_gram9
private theorem box28716_5_gram3_checked : box28716_5_gram3.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box28716_5_gram3_run box28716_5_gram3_left_eq box28716_5_gram3_right_eq box28716_5_gram4_checked box28716_5_gram9_checked

def box28716_5_gram1 : Tree 12 := .split 5 0x61a891a3869161a843a5 4 8 (-95594433678113) box28716_5_gram2 box28716_5_gram3
private theorem box28716_5_gram1_checked : box28716_5_gram1.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box28716_5_gram1_run box28716_5_gram1_left_eq box28716_5_gram1_right_eq box28716_5_gram2_checked box28716_5_gram3_checked

private def box28716_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram0_right.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a85343b28291409182715341423194a054a02190943043103210b19842972197b287a1b571b454b391a3b74382914091827194a021909430))).map Grid.toRows)
private def box28716_5_gram10_run0 : Option (Grid 12) := box28716_5_gram10_run0Rows.map Grid.ofRows
private theorem box28716_5_gram10_run0_eq : (box28716_5_gram0_right.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a85343b28291409182715341423194a054a02190943043103210b19842972197b287a1b571b454b391a3b74382914091827194a021909430)) = box28716_5_gram10_run0 := by decide +kernel

private def box28716_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram10_run0.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a3))).map Grid.toRows)
private def box28716_5_gram10_run32 : Option (Grid 12) := box28716_5_gram10_run32Rows.map Grid.ofRows
private theorem box28716_5_gram10_run32_eq : (box28716_5_gram10_run0.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a3)) = box28716_5_gram10_run32 := by decide +kernel

private def box28716_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram10_run32.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430))).map Grid.toRows)
private def box28716_5_gram10_run64 : Option (Grid 12) := box28716_5_gram10_run64Rows.map Grid.ofRows
private theorem box28716_5_gram10_run64_eq : (box28716_5_gram10_run32.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430)) = box28716_5_gram10_run64 := by decide +kernel

private def box28716_5_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram10_run64.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031))).map Grid.toRows)
private def box28716_5_gram10_run96 : Option (Grid 12) := box28716_5_gram10_run96Rows.map Grid.ofRows
private theorem box28716_5_gram10_run96_eq : (box28716_5_gram10_run64.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031)) = box28716_5_gram10_run96 := by decide +kernel

private def box28716_5_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram10_run96.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b042829170914091))).map Grid.toRows)
private def box28716_5_gram10_run128 : Option (Grid 12) := box28716_5_gram10_run128Rows.map Grid.ofRows
private theorem box28716_5_gram10_run128_eq : (box28716_5_gram10_run96.bind (run row28716Orientation.signs 32 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b042829170914091)) = box28716_5_gram10_run128 := by decide +kernel

private def box28716_5_gram10_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_5_gram10_run128.bind (run row28716Orientation.signs 7 0x31203298219792a6a29671b4a2b3))).map Grid.toRows)
private def box28716_5_gram10_run160 : Option (Grid 12) := box28716_5_gram10_run160Rows.map Grid.ofRows
private theorem box28716_5_gram10_run160_eq : (box28716_5_gram10_run128.bind (run row28716Orientation.signs 7 0x31203298219792a6a29671b4a2b3)) = box28716_5_gram10_run160 := by decide +kernel

private theorem box28716_5_gram10_run : box28716_5_gram0_right.bind (run row28716Orientation.signs 167 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a85343b28291409182715341423194a054a02190943043103210b19842972197b287a1b571b454b391a3b74382914091827194a021909430) = box28716_5_gram10_run160 :=
  run_from_eq row28716Orientation.signs 32 135 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a85343b28291409182715341423194a054a02190943043103210b19842972197b287a1b571b454b391a3b74382914091827194a021909430 box28716_5_gram10_run0_eq (run_from_eq row28716Orientation.signs 32 103 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a3 box28716_5_gram10_run32_eq (run_from_eq row28716Orientation.signs 32 71 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430 box28716_5_gram10_run64_eq (run_from_eq row28716Orientation.signs 32 39 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031 box28716_5_gram10_run96_eq (run_from_eq row28716Orientation.signs 32 7 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b042829170914091 box28716_5_gram10_run128_eq (box28716_5_gram10_run160_eq)))))

def box28716_5_gram10 : Tree 12 := .close 167 0x31203298219792a6a29671b4a2b391a3a14343b28291978192718271a231423197212190ba403210b19842972197b287b3a5b1a571b491a381a39083a853a143b04343b28072b04282917091409182714231a031972194a02190321085bab19842972197b287a596b3a5b1a571b491a381a3a9839583a853a14343b29472b932829140919271827195414231a031972194a021909430321085bab19842972197b287a59671b4b9a354a391a381a3a9839583ba53a853b243a14343b282914091827195415341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a853a153b24343b28291409182715341423194a021909430321085bab19842972197b28771b4b9a354a391a3a983ba53a85343b28291409182715341423194a054a02190943043103210b19842972197b287a1b571b454b391a3b74382914091827194a021909430
private theorem box28716_5_gram10_checked : box28716_5_gram10.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box28716_5_gram10_run (by decide +kernel)

def box28716_5_gram0 : Tree 12 := .split 66 0xb198a1b591a3409194a0b198a1b591a3409194a0b198a1b591a3a983a853409194a085ba50a8b198a1b591a3a983a853409194a085bab198a1b591a3a983a853409194a085ba60a8b198a1b591a3a983a85385bab198a1b5b9a3a853503185ba53bab198b3a5b1a5a5b3b9a391a3ba53a853a15385ba53bab3a5a5b385a3ba53a8538671 3 4 (125822252558863) box28716_5_gram1 box28716_5_gram10
private theorem box28716_5_gram0_checked : box28716_5_gram0.checkToFrom row28716Orientation.signs (fun _ => false) box28716_5_start = true :=
  Tree.checkToFrom_split_eq box28716_5_gram0_run box28716_5_gram0_left_eq box28716_5_gram0_right_eq box28716_5_gram1_checked box28716_5_gram10_checked

def box28716_5 : CoherenceTree 12 := .box box28716_5_gram0

theorem box28716_5_checked : box28716_5.withAngles row28716Pattern row28716Orientation.signs row28716Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28716Pattern) (s := row28716Orientation.signs) (cuts := row28716Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box28716_5_gram0)
    box28716_5_start_eq box28716_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
