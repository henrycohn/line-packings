module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram134_run : box19941_29_gram6_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram6_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram6_right

private def box19941_29_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram6_right 0 0 3 11 (-141828560338007) false).map Grid.toRows)
private def box19941_29_gram134_left : Option (Grid 12) := box19941_29_gram134_leftRows.map Grid.ofRows
private theorem box19941_29_gram134_left_eq : splitChild? row19941Orientation.signs box19941_29_gram6_right 0 0 3 11 (-141828560338007) false = box19941_29_gram134_left := by decide +kernel

private def box19941_29_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram6_right 0 0 3 11 (-141828560338007) true).map Grid.toRows)
private def box19941_29_gram134_right : Option (Grid 12) := box19941_29_gram134_rightRows.map Grid.ofRows
private theorem box19941_29_gram134_right_eq : splitChild? row19941Orientation.signs box19941_29_gram6_right 0 0 3 11 (-141828560338007) true = box19941_29_gram134_right := by decide +kernel

private def box19941_29_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram134_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_29_gram135_run0 : Option (Grid 12) := box19941_29_gram135_run0Rows.map Grid.ofRows
private theorem box19941_29_gram135_run0_eq : (box19941_29_gram134_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_29_gram135_run0 := by decide +kernel

private theorem box19941_29_gram135_run : box19941_29_gram134_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_29_gram135_run0 :=
  box19941_29_gram135_run0_eq

private def box19941_29_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram135_run0 0 0 4 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram135_left : Option (Grid 12) := box19941_29_gram135_leftRows.map Grid.ofRows
private theorem box19941_29_gram135_left_eq : splitChild? row19941Orientation.signs box19941_29_gram135_run0 0 0 4 11 (96827986068339) false = box19941_29_gram135_left := by decide +kernel

private def box19941_29_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram135_run0 0 0 4 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram135_right : Option (Grid 12) := box19941_29_gram135_rightRows.map Grid.ofRows
private theorem box19941_29_gram135_right_eq : splitChild? row19941Orientation.signs box19941_29_gram135_run0 0 0 4 11 (96827986068339) true = box19941_29_gram135_right := by decide +kernel

private def box19941_29_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram135_left.bind (run row19941Orientation.signs 21 0xb031b1a7a1b471b4b174b47174bab74174bab7a1b74174bab74174bab74174bab74174ba71baa1b4b741))).map Grid.toRows)
private def box19941_29_gram136_run0 : Option (Grid 12) := box19941_29_gram136_run0Rows.map Grid.ofRows
private theorem box19941_29_gram136_run0_eq : (box19941_29_gram135_left.bind (run row19941Orientation.signs 21 0xb031b1a7a1b471b4b174b47174bab74174bab7a1b74174bab74174bab74174bab74174ba71baa1b4b741)) = box19941_29_gram136_run0 := by decide +kernel

private theorem box19941_29_gram136_run : box19941_29_gram135_left.bind (run row19941Orientation.signs 21 0xb031b1a7a1b471b4b174b47174bab74174bab7a1b74174bab74174bab74174bab74174ba71baa1b4b741) = box19941_29_gram136_run0 :=
  box19941_29_gram136_run0_eq

def box19941_29_gram136 : Tree 12 := .close 21 0xb031b1a7a1b471b4b174b47174bab74174bab7a1b74174bab74174bab74174bab74174ba71baa1b4b741
private theorem box19941_29_gram136_checked : box19941_29_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram136_run (by decide +kernel)

private def box19941_29_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram135_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4))).map Grid.toRows)
private def box19941_29_gram137_run0 : Option (Grid 12) := box19941_29_gram137_run0Rows.map Grid.ofRows
private theorem box19941_29_gram137_run0_eq : (box19941_29_gram135_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4)) = box19941_29_gram137_run0 := by decide +kernel

private theorem box19941_29_gram137_run : box19941_29_gram135_right.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174baa1b4) = box19941_29_gram137_run0 :=
  box19941_29_gram137_run0_eq

def box19941_29_gram137 : Tree 12 := .close 6 0xb7a474b1b7a1b74174baa1b4
private theorem box19941_29_gram137_checked : box19941_29_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram137_run (by decide +kernel)

def box19941_29_gram135 : Tree 12 := .split 2 0x74bab731 4 11 (96827986068339) box19941_29_gram136 box19941_29_gram137
private theorem box19941_29_gram135_checked : box19941_29_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram134_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram135_run box19941_29_gram135_left_eq box19941_29_gram135_right_eq box19941_29_gram136_checked box19941_29_gram137_checked

private theorem box19941_29_gram138_run : box19941_29_gram134_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram134_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram134_right

private def box19941_29_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram134_right 0 0 4 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram138_left : Option (Grid 12) := box19941_29_gram138_leftRows.map Grid.ofRows
private theorem box19941_29_gram138_left_eq : splitChild? row19941Orientation.signs box19941_29_gram134_right 0 0 4 11 (96827986068339) false = box19941_29_gram138_left := by decide +kernel

private def box19941_29_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram134_right 0 0 4 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram138_right : Option (Grid 12) := box19941_29_gram138_rightRows.map Grid.ofRows
private theorem box19941_29_gram138_right_eq : splitChild? row19941Orientation.signs box19941_29_gram134_right 0 0 4 11 (96827986068339) true = box19941_29_gram138_right := by decide +kernel

private theorem box19941_29_gram139_run : box19941_29_gram138_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram138_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram138_left

private def box19941_29_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram138_left 0 0 1 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram139_left : Option (Grid 12) := box19941_29_gram139_leftRows.map Grid.ofRows
private theorem box19941_29_gram139_left_eq : splitChild? row19941Orientation.signs box19941_29_gram138_left 0 0 1 11 (51827411798673) false = box19941_29_gram139_left := by decide +kernel

private def box19941_29_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram138_left 0 0 1 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram139_right : Option (Grid 12) := box19941_29_gram139_rightRows.map Grid.ofRows
private theorem box19941_29_gram139_right_eq : splitChild? row19941Orientation.signs box19941_29_gram138_left 0 0 1 11 (51827411798673) true = box19941_29_gram139_right := by decide +kernel

private def box19941_29_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram139_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b052b251))).map Grid.toRows)
private def box19941_29_gram140_run0 : Option (Grid 12) := box19941_29_gram140_run0Rows.map Grid.ofRows
private theorem box19941_29_gram140_run0_eq : (box19941_29_gram139_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b052b251)) = box19941_29_gram140_run0 := by decide +kernel

private theorem box19941_29_gram140_run : box19941_29_gram139_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b052b251) = box19941_29_gram140_run0 :=
  box19941_29_gram140_run0_eq

private def box19941_29_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram140_run0 0 0 3 11 (-130578416770590) false).map Grid.toRows)
private def box19941_29_gram140_left : Option (Grid 12) := box19941_29_gram140_leftRows.map Grid.ofRows
private theorem box19941_29_gram140_left_eq : splitChild? row19941Orientation.signs box19941_29_gram140_run0 0 0 3 11 (-130578416770590) false = box19941_29_gram140_left := by decide +kernel

private def box19941_29_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram140_run0 0 0 3 11 (-130578416770590) true).map Grid.toRows)
private def box19941_29_gram140_right : Option (Grid 12) := box19941_29_gram140_rightRows.map Grid.ofRows
private theorem box19941_29_gram140_right_eq : splitChild? row19941Orientation.signs box19941_29_gram140_run0 0 0 3 11 (-130578416770590) true = box19941_29_gram140_right := by decide +kernel

private def box19941_29_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram140_left.bind (run row19941Orientation.signs 3 0x74ba71bab731))).map Grid.toRows)
private def box19941_29_gram141_run0 : Option (Grid 12) := box19941_29_gram141_run0Rows.map Grid.ofRows
private theorem box19941_29_gram141_run0_eq : (box19941_29_gram140_left.bind (run row19941Orientation.signs 3 0x74ba71bab731)) = box19941_29_gram141_run0 := by decide +kernel

private theorem box19941_29_gram141_run : box19941_29_gram140_left.bind (run row19941Orientation.signs 3 0x74ba71bab731) = box19941_29_gram141_run0 :=
  box19941_29_gram141_run0_eq

private def box19941_29_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram141_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram141_left : Option (Grid 12) := box19941_29_gram141_leftRows.map Grid.ofRows
private theorem box19941_29_gram141_left_eq : splitChild? row19941Orientation.signs box19941_29_gram141_run0 0 0 1 11 (40577268231256) false = box19941_29_gram141_left := by decide +kernel

private def box19941_29_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram141_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram141_right : Option (Grid 12) := box19941_29_gram141_rightRows.map Grid.ofRows
private theorem box19941_29_gram141_right_eq : splitChild? row19941Orientation.signs box19941_29_gram141_run0 0 0 1 11 (40577268231256) true = box19941_29_gram141_right := by decide +kernel

private def box19941_29_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram141_left.bind (run row19941Orientation.signs 4 0xb47174bab7a1b731))).map Grid.toRows)
private def box19941_29_gram142_run0 : Option (Grid 12) := box19941_29_gram142_run0Rows.map Grid.ofRows
private theorem box19941_29_gram142_run0_eq : (box19941_29_gram141_left.bind (run row19941Orientation.signs 4 0xb47174bab7a1b731)) = box19941_29_gram142_run0 := by decide +kernel

private theorem box19941_29_gram142_run : box19941_29_gram141_left.bind (run row19941Orientation.signs 4 0xb47174bab7a1b731) = box19941_29_gram142_run0 :=
  box19941_29_gram142_run0_eq

def box19941_29_gram142 : Tree 12 := .close 4 0xb47174bab7a1b731
private theorem box19941_29_gram142_checked : box19941_29_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram142_run (by decide +kernel)

private def box19941_29_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram141_right.bind (run row19941Orientation.signs 4 0x71bab7a474b1b731))).map Grid.toRows)
private def box19941_29_gram143_run0 : Option (Grid 12) := box19941_29_gram143_run0Rows.map Grid.ofRows
private theorem box19941_29_gram143_run0_eq : (box19941_29_gram141_right.bind (run row19941Orientation.signs 4 0x71bab7a474b1b731)) = box19941_29_gram143_run0 := by decide +kernel

private theorem box19941_29_gram143_run : box19941_29_gram141_right.bind (run row19941Orientation.signs 4 0x71bab7a474b1b731) = box19941_29_gram143_run0 :=
  box19941_29_gram143_run0_eq

def box19941_29_gram143 : Tree 12 := .close 4 0x71bab7a474b1b731
private theorem box19941_29_gram143_checked : box19941_29_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram143_run (by decide +kernel)

def box19941_29_gram141 : Tree 12 := .split 3 0x74ba71bab731 1 11 (40577268231256) box19941_29_gram142 box19941_29_gram143
private theorem box19941_29_gram141_checked : box19941_29_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram141_run box19941_29_gram141_left_eq box19941_29_gram141_right_eq box19941_29_gram142_checked box19941_29_gram143_checked

private def box19941_29_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram140_right.bind (run row19941Orientation.signs 3 0x43b040b1b031))).map Grid.toRows)
private def box19941_29_gram144_run0 : Option (Grid 12) := box19941_29_gram144_run0Rows.map Grid.ofRows
private theorem box19941_29_gram144_run0_eq : (box19941_29_gram140_right.bind (run row19941Orientation.signs 3 0x43b040b1b031)) = box19941_29_gram144_run0 := by decide +kernel

private theorem box19941_29_gram144_run : box19941_29_gram140_right.bind (run row19941Orientation.signs 3 0x43b040b1b031) = box19941_29_gram144_run0 :=
  box19941_29_gram144_run0_eq

private def box19941_29_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram144_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram144_left : Option (Grid 12) := box19941_29_gram144_leftRows.map Grid.ofRows
private theorem box19941_29_gram144_left_eq : splitChild? row19941Orientation.signs box19941_29_gram144_run0 0 0 1 11 (40577268231256) false = box19941_29_gram144_left := by decide +kernel

private def box19941_29_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram144_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram144_right : Option (Grid 12) := box19941_29_gram144_rightRows.map Grid.ofRows
private theorem box19941_29_gram144_right_eq : splitChild? row19941Orientation.signs box19941_29_gram144_run0 0 0 1 11 (40577268231256) true = box19941_29_gram144_right := by decide +kernel

private def box19941_29_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram144_left.bind (run row19941Orientation.signs 20 0xb07370b1b7a1657161b03240b7a34253a3b1a3b4a1b4b65254b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_29_gram145_run0 : Option (Grid 12) := box19941_29_gram145_run0Rows.map Grid.ofRows
private theorem box19941_29_gram145_run0_eq : (box19941_29_gram144_left.bind (run row19941Orientation.signs 20 0xb07370b1b7a1657161b03240b7a34253a3b1a3b4a1b4b65254b143b142b140b1b671b251b731b031)) = box19941_29_gram145_run0 := by decide +kernel

private theorem box19941_29_gram145_run : box19941_29_gram144_left.bind (run row19941Orientation.signs 20 0xb07370b1b7a1657161b03240b7a34253a3b1a3b4a1b4b65254b143b142b140b1b671b251b731b031) = box19941_29_gram145_run0 :=
  box19941_29_gram145_run0_eq

private def box19941_29_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram145_run0 0 0 4 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram145_left : Option (Grid 12) := box19941_29_gram145_leftRows.map Grid.ofRows
private theorem box19941_29_gram145_left_eq : splitChild? row19941Orientation.signs box19941_29_gram145_run0 0 0 4 11 (85577842500922) false = box19941_29_gram145_left := by decide +kernel

private def box19941_29_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram145_run0 0 0 4 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram145_right : Option (Grid 12) := box19941_29_gram145_rightRows.map Grid.ofRows
private theorem box19941_29_gram145_right_eq : splitChild? row19941Orientation.signs box19941_29_gram145_run0 0 0 4 11 (85577842500922) true = box19941_29_gram145_right := by decide +kernel

private def box19941_29_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram145_left.bind (run row19941Orientation.signs 32 0x5362532121303210637521535362653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b321535362653232402130637542535362653263b142b140b161b03240213075bab0734253536260526532a5b1b7a13240a1b450b4425354b163b143b142b140b1))).map Grid.toRows)
private def box19941_29_gram146_run0 : Option (Grid 12) := box19941_29_gram146_run0Rows.map Grid.ofRows
private theorem box19941_29_gram146_run0_eq : (box19941_29_gram145_left.bind (run row19941Orientation.signs 32 0x5362532121303210637521535362653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b321535362653232402130637542535362653263b142b140b161b03240213075bab0734253536260526532a5b1b7a13240a1b450b4425354b163b143b142b140b1)) = box19941_29_gram146_run0 := by decide +kernel

private def box19941_29_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram146_run0.bind (run row19941Orientation.signs 27 0x5362532121303210637521535362653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b3))).map Grid.toRows)
private def box19941_29_gram146_run32 : Option (Grid 12) := box19941_29_gram146_run32Rows.map Grid.ofRows
private theorem box19941_29_gram146_run32_eq : (box19941_29_gram146_run0.bind (run row19941Orientation.signs 27 0x5362532121303210637521535362653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b3)) = box19941_29_gram146_run32 := by decide +kernel

private theorem box19941_29_gram146_run : box19941_29_gram145_left.bind (run row19941Orientation.signs 59 0x5362532121303210637521535362653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b321535362653232402130637542535362653263b142b140b161b03240213075bab0734253536260526532a5b1b7a13240a1b450b4425354b163b143b142b140b1) = box19941_29_gram146_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x5362532121303210637521535362653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b321535362653232402130637542535362653263b142b140b161b03240213075bab0734253536260526532a5b1b7a13240a1b450b4425354b163b143b142b140b1 box19941_29_gram146_run0_eq (box19941_29_gram146_run32_eq)

def box19941_29_gram146 : Tree 12 := .close 59 0x5362532121303210637521535362653275312130321063752153536265322130321075ba6375215353626532b7a121303210637571b321535362653232402130637542535362653263b142b140b161b03240213075bab0734253536260526532a5b1b7a13240a1b450b4425354b163b143b142b140b1
private theorem box19941_29_gram146_checked : box19941_29_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram146_run (by decide +kernel)

private def box19941_29_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram145_right.bind (run row19941Orientation.signs 32 0x215353622130321021535362537175312130321075ba21535362213032102153536232402130321071b342532153536240b1b7a13240213071b3b073425353626532a5b170b1b7a1324071baa1b4425354b163b143b140b1))).map Grid.toRows)
private def box19941_29_gram147_run0 : Option (Grid 12) := box19941_29_gram147_run0Rows.map Grid.ofRows
private theorem box19941_29_gram147_run0_eq : (box19941_29_gram145_right.bind (run row19941Orientation.signs 32 0x215353622130321021535362537175312130321075ba21535362213032102153536232402130321071b342532153536240b1b7a13240213071b3b073425353626532a5b170b1b7a1324071baa1b4425354b163b143b140b1)) = box19941_29_gram147_run0 := by decide +kernel

private def box19941_29_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram147_run0.bind (run row19941Orientation.signs 12 0x215353622130321021535362537175312130321075ba2153))).map Grid.toRows)
private def box19941_29_gram147_run32 : Option (Grid 12) := box19941_29_gram147_run32Rows.map Grid.ofRows
private theorem box19941_29_gram147_run32_eq : (box19941_29_gram147_run0.bind (run row19941Orientation.signs 12 0x215353622130321021535362537175312130321075ba2153)) = box19941_29_gram147_run32 := by decide +kernel

private theorem box19941_29_gram147_run : box19941_29_gram145_right.bind (run row19941Orientation.signs 44 0x215353622130321021535362537175312130321075ba21535362213032102153536232402130321071b342532153536240b1b7a13240213071b3b073425353626532a5b170b1b7a1324071baa1b4425354b163b143b140b1) = box19941_29_gram147_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x215353622130321021535362537175312130321075ba21535362213032102153536232402130321071b342532153536240b1b7a13240213071b3b073425353626532a5b170b1b7a1324071baa1b4425354b163b143b140b1 box19941_29_gram147_run0_eq (box19941_29_gram147_run32_eq)

def box19941_29_gram147 : Tree 12 := .close 44 0x215353622130321021535362537175312130321075ba21535362213032102153536232402130321071b342532153536240b1b7a13240213071b3b073425353626532a5b170b1b7a1324071baa1b4425354b163b143b140b1
private theorem box19941_29_gram147_checked : box19941_29_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram147_run (by decide +kernel)

def box19941_29_gram145 : Tree 12 := .split 20 0xb07370b1b7a1657161b03240b7a34253a3b1a3b4a1b4b65254b143b142b140b1b671b251b731b031 4 11 (85577842500922) box19941_29_gram146 box19941_29_gram147
private theorem box19941_29_gram145_checked : box19941_29_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram145_run box19941_29_gram145_left_eq box19941_29_gram145_right_eq box19941_29_gram146_checked box19941_29_gram147_checked

private def box19941_29_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram144_right.bind (run row19941Orientation.signs 32 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a16351b7a475a45341803161b0743081b3605243b1b671657140519541703143b081b061b074ba71baa1b450b4b65254b170b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_29_gram148_run0 : Option (Grid 12) := box19941_29_gram148_run0Rows.map Grid.ofRows
private theorem box19941_29_gram148_run0_eq : (box19941_29_gram144_right.bind (run row19941Orientation.signs 32 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a16351b7a475a45341803161b0743081b3605243b1b671657140519541703143b081b061b074ba71baa1b450b4b65254b170b140b1b671b051b731b031)) = box19941_29_gram148_run0 := by decide +kernel

private def box19941_29_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram148_run0.bind (run row19941Orientation.signs 32 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b0736532))).map Grid.toRows)
private def box19941_29_gram148_run32 : Option (Grid 12) := box19941_29_gram148_run32Rows.map Grid.ofRows
private theorem box19941_29_gram148_run32_eq : (box19941_29_gram148_run0.bind (run row19941Orientation.signs 32 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b0736532)) = box19941_29_gram148_run32 := by decide +kernel

private def box19941_29_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram148_run32.bind (run row19941Orientation.signs 10 0x6340643064988497867563759765869495749764))).map Grid.toRows)
private def box19941_29_gram148_run64 : Option (Grid 12) := box19941_29_gram148_run64Rows.map Grid.ofRows
private theorem box19941_29_gram148_run64_eq : (box19941_29_gram148_run32.bind (run row19941Orientation.signs 10 0x6340643064988497867563759765869495749764)) = box19941_29_gram148_run64 := by decide +kernel

private theorem box19941_29_gram148_run : box19941_29_gram144_right.bind (run row19941Orientation.signs 74 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a16351b7a475a45341803161b0743081b3605243b1b671657140519541703143b081b061b074ba71baa1b450b4b65254b170b140b1b671b051b731b031) = box19941_29_gram148_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a16351b7a475a45341803161b0743081b3605243b1b671657140519541703143b081b061b074ba71baa1b450b4b65254b170b140b1b671b051b731b031 box19941_29_gram148_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b0736532 box19941_29_gram148_run32_eq (box19941_29_gram148_run64_eq))

def box19941_29_gram148 : Tree 12 := .close 74 0x63406430649884978675637597658694957497646052653260b143518541b63184b06430613053103210637587b38173b07321536052653275b160b150b140b1b7a1b6716375617575b471b450b487b3b073653274b1b7a16351b7a475a45341803161b0743081b3605243b1b671657140519541703143b081b061b074ba71baa1b450b4b65254b170b140b1b671b051b731b031
private theorem box19941_29_gram148_checked : box19941_29_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram144_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram148_run (by decide +kernel)

def box19941_29_gram144 : Tree 12 := .split 3 0x43b040b1b031 1 11 (40577268231256) box19941_29_gram145 box19941_29_gram148
private theorem box19941_29_gram144_checked : box19941_29_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram140_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram144_run box19941_29_gram144_left_eq box19941_29_gram144_right_eq box19941_29_gram145_checked box19941_29_gram148_checked

def box19941_29_gram140 : Tree 12 := .split 4 0x42b5a1b4b052b251 3 11 (-130578416770590) box19941_29_gram141 box19941_29_gram144
private theorem box19941_29_gram140_checked : box19941_29_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram139_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram140_run box19941_29_gram140_left_eq box19941_29_gram140_right_eq box19941_29_gram141_checked box19941_29_gram144_checked

private def box19941_29_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram139_right.bind (run row19941Orientation.signs 6 0x708174ba71baa1b481b3b731))).map Grid.toRows)
private def box19941_29_gram149_run0 : Option (Grid 12) := box19941_29_gram149_run0Rows.map Grid.ofRows
private theorem box19941_29_gram149_run0_eq : (box19941_29_gram139_right.bind (run row19941Orientation.signs 6 0x708174ba71baa1b481b3b731)) = box19941_29_gram149_run0 := by decide +kernel

private theorem box19941_29_gram149_run : box19941_29_gram139_right.bind (run row19941Orientation.signs 6 0x708174ba71baa1b481b3b731) = box19941_29_gram149_run0 :=
  box19941_29_gram149_run0_eq

private def box19941_29_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram149_run0 0 0 3 11 (-130578416770590) false).map Grid.toRows)
private def box19941_29_gram149_left : Option (Grid 12) := box19941_29_gram149_leftRows.map Grid.ofRows
private theorem box19941_29_gram149_left_eq : splitChild? row19941Orientation.signs box19941_29_gram149_run0 0 0 3 11 (-130578416770590) false = box19941_29_gram149_left := by decide +kernel

private def box19941_29_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram149_run0 0 0 3 11 (-130578416770590) true).map Grid.toRows)
private def box19941_29_gram149_right : Option (Grid 12) := box19941_29_gram149_rightRows.map Grid.ofRows
private theorem box19941_29_gram149_right_eq : splitChild? row19941Orientation.signs box19941_29_gram149_run0 0 0 3 11 (-130578416770590) true = box19941_29_gram149_right := by decide +kernel

private def box19941_29_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram149_left.bind (run row19941Orientation.signs 11 0xba71b74174bab74174bab7a1b74174ba71ba74b1b731))).map Grid.toRows)
private def box19941_29_gram150_run0 : Option (Grid 12) := box19941_29_gram150_run0Rows.map Grid.ofRows
private theorem box19941_29_gram150_run0_eq : (box19941_29_gram149_left.bind (run row19941Orientation.signs 11 0xba71b74174bab74174bab7a1b74174ba71ba74b1b731)) = box19941_29_gram150_run0 := by decide +kernel

private theorem box19941_29_gram150_run : box19941_29_gram149_left.bind (run row19941Orientation.signs 11 0xba71b74174bab74174bab7a1b74174ba71ba74b1b731) = box19941_29_gram150_run0 :=
  box19941_29_gram150_run0_eq

def box19941_29_gram150 : Tree 12 := .close 11 0xba71b74174bab74174bab7a1b74174ba71ba74b1b731
private theorem box19941_29_gram150_checked : box19941_29_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram150_run (by decide +kernel)

private theorem box19941_29_gram151_run : box19941_29_gram149_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram149_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram149_right

private def box19941_29_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram149_right 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram151_left : Option (Grid 12) := box19941_29_gram151_leftRows.map Grid.ofRows
private theorem box19941_29_gram151_left_eq : splitChild? row19941Orientation.signs box19941_29_gram149_right 0 0 1 11 (63077555366089) false = box19941_29_gram151_left := by decide +kernel

private def box19941_29_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram149_right 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram151_right : Option (Grid 12) := box19941_29_gram151_rightRows.map Grid.ofRows
private theorem box19941_29_gram151_right_eq : splitChild? row19941Orientation.signs box19941_29_gram149_right 0 0 1 11 (63077555366089) true = box19941_29_gram151_right := by decide +kernel

private def box19941_29_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram151_left.bind (run row19941Orientation.signs 10 0x10b3b073b7a1b741703174ba71baa1b474b1b741))).map Grid.toRows)
private def box19941_29_gram152_run0 : Option (Grid 12) := box19941_29_gram152_run0Rows.map Grid.ofRows
private theorem box19941_29_gram152_run0_eq : (box19941_29_gram151_left.bind (run row19941Orientation.signs 10 0x10b3b073b7a1b741703174ba71baa1b474b1b741)) = box19941_29_gram152_run0 := by decide +kernel

private theorem box19941_29_gram152_run : box19941_29_gram151_left.bind (run row19941Orientation.signs 10 0x10b3b073b7a1b741703174ba71baa1b474b1b741) = box19941_29_gram152_run0 :=
  box19941_29_gram152_run0_eq

def box19941_29_gram152 : Tree 12 := .close 10 0x10b3b073b7a1b741703174ba71baa1b474b1b741
private theorem box19941_29_gram152_checked : box19941_29_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram152_run (by decide +kernel)

private def box19941_29_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram151_right.bind (run row19941Orientation.signs 9 0xba71b74174ba74b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_29_gram153_run0 : Option (Grid 12) := box19941_29_gram153_run0Rows.map Grid.ofRows
private theorem box19941_29_gram153_run0_eq : (box19941_29_gram151_right.bind (run row19941Orientation.signs 9 0xba71b74174ba74b1b7a1b74174ba71bab731)) = box19941_29_gram153_run0 := by decide +kernel

private theorem box19941_29_gram153_run : box19941_29_gram151_right.bind (run row19941Orientation.signs 9 0xba71b74174ba74b1b7a1b74174ba71bab731) = box19941_29_gram153_run0 :=
  box19941_29_gram153_run0_eq

def box19941_29_gram153 : Tree 12 := .close 9 0xba71b74174ba74b1b7a1b74174ba71bab731
private theorem box19941_29_gram153_checked : box19941_29_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram153_run (by decide +kernel)

def box19941_29_gram151 : Tree 12 := .split 0 0x0 1 11 (63077555366089) box19941_29_gram152 box19941_29_gram153
private theorem box19941_29_gram151_checked : box19941_29_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram149_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram151_run box19941_29_gram151_left_eq box19941_29_gram151_right_eq box19941_29_gram152_checked box19941_29_gram153_checked

def box19941_29_gram149 : Tree 12 := .split 6 0x708174ba71baa1b481b3b731 3 11 (-130578416770590) box19941_29_gram150 box19941_29_gram151
private theorem box19941_29_gram149_checked : box19941_29_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram149_run box19941_29_gram149_left_eq box19941_29_gram149_right_eq box19941_29_gram150_checked box19941_29_gram151_checked

def box19941_29_gram139 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram140 box19941_29_gram149
private theorem box19941_29_gram139_checked : box19941_29_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram138_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram139_run box19941_29_gram139_left_eq box19941_29_gram139_right_eq box19941_29_gram140_checked box19941_29_gram149_checked

private theorem box19941_29_gram154_run : box19941_29_gram138_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram138_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram138_right

private def box19941_29_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram138_right 0 0 1 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram154_left : Option (Grid 12) := box19941_29_gram154_leftRows.map Grid.ofRows
private theorem box19941_29_gram154_left_eq : splitChild? row19941Orientation.signs box19941_29_gram138_right 0 0 1 11 (51827411798673) false = box19941_29_gram154_left := by decide +kernel

private def box19941_29_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram138_right 0 0 1 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram154_right : Option (Grid 12) := box19941_29_gram154_rightRows.map Grid.ofRows
private theorem box19941_29_gram154_right_eq : splitChild? row19941Orientation.signs box19941_29_gram138_right 0 0 1 11 (51827411798673) true = box19941_29_gram154_right := by decide +kernel

private def box19941_29_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram154_left.bind (run row19941Orientation.signs 11 0x43b775b170b1b7a174baa1b4b652b05254b1b251b731))).map Grid.toRows)
private def box19941_29_gram155_run0 : Option (Grid 12) := box19941_29_gram155_run0Rows.map Grid.ofRows
private theorem box19941_29_gram155_run0_eq : (box19941_29_gram154_left.bind (run row19941Orientation.signs 11 0x43b775b170b1b7a174baa1b4b652b05254b1b251b731)) = box19941_29_gram155_run0 := by decide +kernel

private theorem box19941_29_gram155_run : box19941_29_gram154_left.bind (run row19941Orientation.signs 11 0x43b775b170b1b7a174baa1b4b652b05254b1b251b731) = box19941_29_gram155_run0 :=
  box19941_29_gram155_run0_eq

private def box19941_29_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram155_run0 0 0 3 11 (-130578416770590) false).map Grid.toRows)
private def box19941_29_gram155_left : Option (Grid 12) := box19941_29_gram155_leftRows.map Grid.ofRows
private theorem box19941_29_gram155_left_eq : splitChild? row19941Orientation.signs box19941_29_gram155_run0 0 0 3 11 (-130578416770590) false = box19941_29_gram155_left := by decide +kernel

private def box19941_29_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram155_run0 0 0 3 11 (-130578416770590) true).map Grid.toRows)
private def box19941_29_gram155_right : Option (Grid 12) := box19941_29_gram155_rightRows.map Grid.ofRows
private theorem box19941_29_gram155_right_eq : splitChild? row19941Orientation.signs box19941_29_gram155_run0 0 0 3 11 (-130578416770590) true = box19941_29_gram155_right := by decide +kernel

private def box19941_29_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram155_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_29_gram156_run0 : Option (Grid 12) := box19941_29_gram156_run0Rows.map Grid.ofRows
private theorem box19941_29_gram156_run0_eq : (box19941_29_gram155_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_29_gram156_run0 := by decide +kernel

private theorem box19941_29_gram156_run : box19941_29_gram155_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_29_gram156_run0 :=
  box19941_29_gram156_run0_eq

def box19941_29_gram156 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_29_gram156_checked : box19941_29_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram156_run (by decide +kernel)

private def box19941_29_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram155_right.bind (run row19941Orientation.signs 32 0x6375a1b471b3b1736532b7a142b5637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b07374b154b1b7a1b671b731b031703161b0617575b4a1b471b3b17374b1b7a1b671657171b3b073))).map Grid.toRows)
private def box19941_29_gram157_run0 : Option (Grid 12) := box19941_29_gram157_run0Rows.map Grid.ofRows
private theorem box19941_29_gram157_run0_eq : (box19941_29_gram155_right.bind (run row19941Orientation.signs 32 0x6375a1b471b3b1736532b7a142b5637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b07374b154b1b7a1b671b731b031703161b0617575b4a1b471b3b17374b1b7a1b671657171b3b073)) = box19941_29_gram157_run0 := by decide +kernel

private def box19941_29_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram157_run0.bind (run row19941Orientation.signs 13 0x6375a1b471b3b1736532b7a142b5637575b4a1b471b3b1736532))).map Grid.toRows)
private def box19941_29_gram157_run32 : Option (Grid 12) := box19941_29_gram157_run32Rows.map Grid.ofRows
private theorem box19941_29_gram157_run32_eq : (box19941_29_gram157_run0.bind (run row19941Orientation.signs 13 0x6375a1b471b3b1736532b7a142b5637575b4a1b471b3b1736532)) = box19941_29_gram157_run32 := by decide +kernel

private theorem box19941_29_gram157_run : box19941_29_gram155_right.bind (run row19941Orientation.signs 45 0x6375a1b471b3b1736532b7a142b5637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b07374b154b1b7a1b671b731b031703161b0617575b4a1b471b3b17374b1b7a1b671657171b3b073) = box19941_29_gram157_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x6375a1b471b3b1736532b7a142b5637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b07374b154b1b7a1b671b731b031703161b0617575b4a1b471b3b17374b1b7a1b671657171b3b073 box19941_29_gram157_run0_eq (box19941_29_gram157_run32_eq)

private def box19941_29_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram157_run32 0 0 4 11 (108078129635756) false).map Grid.toRows)
private def box19941_29_gram157_left : Option (Grid 12) := box19941_29_gram157_leftRows.map Grid.ofRows
private theorem box19941_29_gram157_left_eq : splitChild? row19941Orientation.signs box19941_29_gram157_run32 0 0 4 11 (108078129635756) false = box19941_29_gram157_left := by decide +kernel

private def box19941_29_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram157_run32 0 0 4 11 (108078129635756) true).map Grid.toRows)
private def box19941_29_gram157_right : Option (Grid 12) := box19941_29_gram157_rightRows.map Grid.ofRows
private theorem box19941_29_gram157_right_eq : splitChild? row19941Orientation.signs box19941_29_gram157_run32 0 0 4 11 (108078129635756) true = box19941_29_gram157_right := by decide +kernel

private def box19941_29_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram157_left.bind (run row19941Orientation.signs 32 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a153715071b731b031703174ba85b76375617575b4a1b487b371b3b173b073653274b154b1b7a1b731703174ba637575b4a1b471b4b7a4b173653274b1b7a1b731))).map Grid.toRows)
private def box19941_29_gram158_run0 : Option (Grid 12) := box19941_29_gram158_run0Rows.map Grid.ofRows
private theorem box19941_29_gram158_run0_eq : (box19941_29_gram157_left.bind (run row19941Orientation.signs 32 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a153715071b731b031703174ba85b76375617575b4a1b487b371b3b173b073653274b154b1b7a1b731703174ba637575b4a1b471b4b7a4b173653274b1b7a1b731)) = box19941_29_gram158_run0 := by decide +kernel

private def box19941_29_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram158_run0.bind (run row19941Orientation.signs 32 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a1))).map Grid.toRows)
private def box19941_29_gram158_run32 : Option (Grid 12) := box19941_29_gram158_run32Rows.map Grid.ofRows
private theorem box19941_29_gram158_run32_eq : (box19941_29_gram158_run0.bind (run row19941Orientation.signs 32 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a1)) = box19941_29_gram158_run32 := by decide +kernel

private def box19941_29_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram158_run32.bind (run row19941Orientation.signs 10 0x6430649884b743b7867575b4869487b360526532))).map Grid.toRows)
private def box19941_29_gram158_run64 : Option (Grid 12) := box19941_29_gram158_run64Rows.map Grid.ofRows
private theorem box19941_29_gram158_run64_eq : (box19941_29_gram158_run32.bind (run row19941Orientation.signs 10 0x6430649884b743b7867575b4869487b360526532)) = box19941_29_gram158_run64 := by decide +kernel

private theorem box19941_29_gram158_run : box19941_29_gram157_left.bind (run row19941Orientation.signs 74 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a153715071b731b031703174ba85b76375617575b4a1b487b371b3b173b073653274b154b1b7a1b731703174ba637575b4a1b471b4b7a4b173653274b1b7a1b731) = box19941_29_gram158_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a153715071b731b031703174ba85b76375617575b4a1b487b371b3b173b073653274b154b1b7a1b731703174ba637575b4a1b471b4b7a4b173653274b1b7a1b731 box19941_29_gram158_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a1 box19941_29_gram158_run32_eq (box19941_29_gram158_run64_eq))

def box19941_29_gram158 : Tree 12 := .close 74 0x6430649884b743b7867575b4869487b36052653274b154b140b15071b741b731b0313240643075ba74ba6498a5b785b784b78675637575b487b371b3b173b073425360526532a5b174b154b143b160b140b1b7a153715071b731b031703174ba85b76375617575b4a1b487b371b3b173b073653274b154b1b7a1b731703174ba637575b4a1b471b4b7a4b173653274b1b7a1b731
private theorem box19941_29_gram158_checked : box19941_29_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram158_run (by decide +kernel)

private def box19941_29_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram157_right.bind (run row19941Orientation.signs 2 0xb74174ba))).map Grid.toRows)
private def box19941_29_gram159_run0 : Option (Grid 12) := box19941_29_gram159_run0Rows.map Grid.ofRows
private theorem box19941_29_gram159_run0_eq : (box19941_29_gram157_right.bind (run row19941Orientation.signs 2 0xb74174ba)) = box19941_29_gram159_run0 := by decide +kernel

private theorem box19941_29_gram159_run : box19941_29_gram157_right.bind (run row19941Orientation.signs 2 0xb74174ba) = box19941_29_gram159_run0 :=
  box19941_29_gram159_run0_eq

def box19941_29_gram159 : Tree 12 := .close 2 0xb74174ba
private theorem box19941_29_gram159_checked : box19941_29_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram159_run (by decide +kernel)

def box19941_29_gram157 : Tree 12 := .split 45 0x6375a1b471b3b1736532b7a142b5637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b07374b154b1b7a1b671b731b031703161b0617575b4a1b471b3b17374b1b7a1b671657171b3b073 4 11 (108078129635756) box19941_29_gram158 box19941_29_gram159
private theorem box19941_29_gram157_checked : box19941_29_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram157_run box19941_29_gram157_left_eq box19941_29_gram157_right_eq box19941_29_gram158_checked box19941_29_gram159_checked

def box19941_29_gram155 : Tree 12 := .split 11 0x43b775b170b1b7a174baa1b4b652b05254b1b251b731 3 11 (-130578416770590) box19941_29_gram156 box19941_29_gram157
private theorem box19941_29_gram155_checked : box19941_29_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram155_run box19941_29_gram155_left_eq box19941_29_gram155_right_eq box19941_29_gram156_checked box19941_29_gram157_checked

private def box19941_29_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram154_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_29_gram160_run0 : Option (Grid 12) := box19941_29_gram160_run0Rows.map Grid.ofRows
private theorem box19941_29_gram160_run0_eq : (box19941_29_gram154_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731)) = box19941_29_gram160_run0 := by decide +kernel

private theorem box19941_29_gram160_run : box19941_29_gram154_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731) = box19941_29_gram160_run0 :=
  box19941_29_gram160_run0_eq

def box19941_29_gram160 : Tree 12 := .close 7 0xb7a474b1b7a1b74174baa1b4b731
private theorem box19941_29_gram160_checked : box19941_29_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram154_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram160_run (by decide +kernel)

def box19941_29_gram154 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram155 box19941_29_gram160
private theorem box19941_29_gram154_checked : box19941_29_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram138_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram154_run box19941_29_gram154_left_eq box19941_29_gram154_right_eq box19941_29_gram155_checked box19941_29_gram160_checked

def box19941_29_gram138 : Tree 12 := .split 0 0x0 4 11 (96827986068339) box19941_29_gram139 box19941_29_gram154
private theorem box19941_29_gram138_checked : box19941_29_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram134_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram138_run box19941_29_gram138_left_eq box19941_29_gram138_right_eq box19941_29_gram139_checked box19941_29_gram154_checked

def box19941_29_gram134 : Tree 12 := .split 0 0x0 3 11 (-141828560338007) box19941_29_gram135 box19941_29_gram138
theorem box19941_29_gram134_checked : box19941_29_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram134_run box19941_29_gram134_left_eq box19941_29_gram134_right_eq box19941_29_gram135_checked box19941_29_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
