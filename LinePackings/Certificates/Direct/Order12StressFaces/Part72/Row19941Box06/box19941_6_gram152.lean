module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06.Bounds

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram0_right.bind (run row19941Orientation.signs 18 0x653263207253605250218230213032102153213032102153213032102153b35121303210))).map Grid.toRows)
private def box19941_6_gram152_run0 : Option (Grid 12) := box19941_6_gram152_run0Rows.map Grid.ofRows
private theorem box19941_6_gram152_run0_eq : (box19941_6_gram0_right.bind (run row19941Orientation.signs 18 0x653263207253605250218230213032102153213032102153213032102153b35121303210)) = box19941_6_gram152_run0 := by decide +kernel

private theorem box19941_6_gram152_run : box19941_6_gram0_right.bind (run row19941Orientation.signs 18 0x653263207253605250218230213032102153213032102153213032102153b35121303210) = box19941_6_gram152_run0 :=
  box19941_6_gram152_run0_eq

private def box19941_6_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram152_run0 0 0 4 11 (110954586984710) false).map Grid.toRows)
private def box19941_6_gram152_left : Option (Grid 12) := box19941_6_gram152_leftRows.map Grid.ofRows
private theorem box19941_6_gram152_left_eq : splitChild? row19941Orientation.signs box19941_6_gram152_run0 0 0 4 11 (110954586984710) false = box19941_6_gram152_left := by decide +kernel

private def box19941_6_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram152_run0 0 0 4 11 (110954586984710) true).map Grid.toRows)
private def box19941_6_gram152_right : Option (Grid 12) := box19941_6_gram152_rightRows.map Grid.ofRows
private theorem box19941_6_gram152_right_eq : splitChild? row19941Orientation.signs box19941_6_gram152_run0 0 0 4 11 (110954586984710) true = box19941_6_gram152_right := by decide +kernel

private theorem box19941_6_gram153_run : box19941_6_gram152_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram152_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram152_left

private def box19941_6_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram152_left 0 0 3 11 (-81306293983408) false).map Grid.toRows)
private def box19941_6_gram153_left : Option (Grid 12) := box19941_6_gram153_leftRows.map Grid.ofRows
private theorem box19941_6_gram153_left_eq : splitChild? row19941Orientation.signs box19941_6_gram152_left 0 0 3 11 (-81306293983408) false = box19941_6_gram153_left := by decide +kernel

private def box19941_6_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram152_left 0 0 3 11 (-81306293983408) true).map Grid.toRows)
private def box19941_6_gram153_right : Option (Grid 12) := box19941_6_gram153_rightRows.map Grid.ofRows
private theorem box19941_6_gram153_right_eq : splitChild? row19941Orientation.signs box19941_6_gram152_left 0 0 3 11 (-81306293983408) true = box19941_6_gram153_right := by decide +kernel

private def box19941_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram153_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_6_gram154_run0 : Option (Grid 12) := box19941_6_gram154_run0Rows.map Grid.ofRows
private theorem box19941_6_gram154_run0_eq : (box19941_6_gram153_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_6_gram154_run0 := by decide +kernel

private theorem box19941_6_gram154_run : box19941_6_gram153_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_6_gram154_run0 :=
  box19941_6_gram154_run0_eq

private def box19941_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram154_run0 0 0 4 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram154_left : Option (Grid 12) := box19941_6_gram154_leftRows.map Grid.ofRows
private theorem box19941_6_gram154_left_eq : splitChild? row19941Orientation.signs box19941_6_gram154_run0 0 0 4 11 (63891426070676) false = box19941_6_gram154_left := by decide +kernel

private def box19941_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram154_run0 0 0 4 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram154_right : Option (Grid 12) := box19941_6_gram154_rightRows.map Grid.ofRows
private theorem box19941_6_gram154_right_eq : splitChild? row19941Orientation.signs box19941_6_gram154_run0 0 0 4 11 (63891426070676) true = box19941_6_gram154_right := by decide +kernel

private def box19941_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram154_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_6_gram155_run0 : Option (Grid 12) := box19941_6_gram155_run0Rows.map Grid.ofRows
private theorem box19941_6_gram155_run0_eq : (box19941_6_gram154_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_6_gram155_run0 := by decide +kernel

private theorem box19941_6_gram155_run : box19941_6_gram154_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_6_gram155_run0 :=
  box19941_6_gram155_run0_eq

private def box19941_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram155_run0 0 0 1 11 (146756824595183) false).map Grid.toRows)
private def box19941_6_gram155_left : Option (Grid 12) := box19941_6_gram155_leftRows.map Grid.ofRows
private theorem box19941_6_gram155_left_eq : splitChild? row19941Orientation.signs box19941_6_gram155_run0 0 0 1 11 (146756824595183) false = box19941_6_gram155_left := by decide +kernel

private def box19941_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram155_run0 0 0 1 11 (146756824595183) true).map Grid.toRows)
private def box19941_6_gram155_right : Option (Grid 12) := box19941_6_gram155_rightRows.map Grid.ofRows
private theorem box19941_6_gram155_right_eq : splitChild? row19941Orientation.signs box19941_6_gram155_run0 0 0 1 11 (146756824595183) true = box19941_6_gram155_right := by decide +kernel

private def box19941_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram155_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_6_gram156_run0 : Option (Grid 12) := box19941_6_gram156_run0Rows.map Grid.ofRows
private theorem box19941_6_gram156_run0_eq : (box19941_6_gram155_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731)) = box19941_6_gram156_run0 := by decide +kernel

private theorem box19941_6_gram156_run : box19941_6_gram155_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731) = box19941_6_gram156_run0 :=
  box19941_6_gram156_run0_eq

private def box19941_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram156_run0 0 0 3 11 (-107808702752368) false).map Grid.toRows)
private def box19941_6_gram156_left : Option (Grid 12) := box19941_6_gram156_leftRows.map Grid.ofRows
private theorem box19941_6_gram156_left_eq : splitChild? row19941Orientation.signs box19941_6_gram156_run0 0 0 3 11 (-107808702752368) false = box19941_6_gram156_left := by decide +kernel

private def box19941_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram156_run0 0 0 3 11 (-107808702752368) true).map Grid.toRows)
private def box19941_6_gram156_right : Option (Grid 12) := box19941_6_gram156_rightRows.map Grid.ofRows
private theorem box19941_6_gram156_right_eq : splitChild? row19941Orientation.signs box19941_6_gram156_run0 0 0 3 11 (-107808702752368) true = box19941_6_gram156_right := by decide +kernel

private def box19941_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram156_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram157_run0 : Option (Grid 12) := box19941_6_gram157_run0Rows.map Grid.ofRows
private theorem box19941_6_gram157_run0_eq : (box19941_6_gram156_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram157_run0 := by decide +kernel

private theorem box19941_6_gram157_run : box19941_6_gram156_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram157_run0 :=
  box19941_6_gram157_run0_eq

def box19941_6_gram157 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram157_checked : box19941_6_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram156_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram157_run (by decide +kernel)

private def box19941_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram156_right.bind (run row19941Orientation.signs 20 0x65326320605250b4b07370b474a5a0b375baa054a5b3b073a532a032708187b3a2b372b381b3b253))).map Grid.toRows)
private def box19941_6_gram158_run0 : Option (Grid 12) := box19941_6_gram158_run0Rows.map Grid.ofRows
private theorem box19941_6_gram158_run0_eq : (box19941_6_gram156_right.bind (run row19941Orientation.signs 20 0x65326320605250b4b07370b474a5a0b375baa054a5b3b073a532a032708187b3a2b372b381b3b253)) = box19941_6_gram158_run0 := by decide +kernel

private theorem box19941_6_gram158_run : box19941_6_gram156_right.bind (run row19941Orientation.signs 20 0x65326320605250b4b07370b474a5a0b375baa054a5b3b073a532a032708187b3a2b372b381b3b253) = box19941_6_gram158_run0 :=
  box19941_6_gram158_run0_eq

private def box19941_6_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram158_run0 0 0 4 11 (40359845613659) false).map Grid.toRows)
private def box19941_6_gram158_left : Option (Grid 12) := box19941_6_gram158_leftRows.map Grid.ofRows
private theorem box19941_6_gram158_left_eq : splitChild? row19941Orientation.signs box19941_6_gram158_run0 0 0 4 11 (40359845613659) false = box19941_6_gram158_left := by decide +kernel

private def box19941_6_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram158_run0 0 0 4 11 (40359845613659) true).map Grid.toRows)
private def box19941_6_gram158_right : Option (Grid 12) := box19941_6_gram158_rightRows.map Grid.ofRows
private theorem box19941_6_gram158_right_eq : splitChild? row19941Orientation.signs box19941_6_gram158_run0 0 0 4 11 (40359845613659) true = box19941_6_gram158_right := by decide +kernel

private def box19941_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram158_left.bind (run row19941Orientation.signs 21 0x312032ba21baa276a67575a372a3a653b253a2537253a15353a1a351a531a13075baa5b4a1b4a0b4b041))).map Grid.toRows)
private def box19941_6_gram159_run0 : Option (Grid 12) := box19941_6_gram159_run0Rows.map Grid.ofRows
private theorem box19941_6_gram159_run0_eq : (box19941_6_gram158_left.bind (run row19941Orientation.signs 21 0x312032ba21baa276a67575a372a3a653b253a2537253a15353a1a351a531a13075baa5b4a1b4a0b4b041)) = box19941_6_gram159_run0 := by decide +kernel

private theorem box19941_6_gram159_run : box19941_6_gram158_left.bind (run row19941Orientation.signs 21 0x312032ba21baa276a67575a372a3a653b253a2537253a15353a1a351a531a13075baa5b4a1b4a0b4b041) = box19941_6_gram159_run0 :=
  box19941_6_gram159_run0_eq

def box19941_6_gram159 : Tree 12 := .close 21 0x312032ba21baa276a67575a372a3a653b253a2537253a15353a1a351a531a13075baa5b4a1b4a0b4b041
private theorem box19941_6_gram159_checked : box19941_6_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram158_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram159_run (by decide +kernel)

private def box19941_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram158_right.bind (run row19941Orientation.signs 25 0x5362321065a76375a5b32153536265a7637575b4b754a63265326320a27674a575b4a653605274a5a5b475b450b4b75454b1))).map Grid.toRows)
private def box19941_6_gram160_run0 : Option (Grid 12) := box19941_6_gram160_run0Rows.map Grid.ofRows
private theorem box19941_6_gram160_run0_eq : (box19941_6_gram158_right.bind (run row19941Orientation.signs 25 0x5362321065a76375a5b32153536265a7637575b4b754a63265326320a27674a575b4a653605274a5a5b475b450b4b75454b1)) = box19941_6_gram160_run0 := by decide +kernel

private theorem box19941_6_gram160_run : box19941_6_gram158_right.bind (run row19941Orientation.signs 25 0x5362321065a76375a5b32153536265a7637575b4b754a63265326320a27674a575b4a653605274a5a5b475b450b4b75454b1) = box19941_6_gram160_run0 :=
  box19941_6_gram160_run0_eq

def box19941_6_gram160 : Tree 12 := .close 25 0x5362321065a76375a5b32153536265a7637575b4b754a63265326320a27674a575b4a653605274a5a5b475b450b4b75454b1
private theorem box19941_6_gram160_checked : box19941_6_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram158_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram160_run (by decide +kernel)

def box19941_6_gram158 : Tree 12 := .split 20 0x65326320605250b4b07370b474a5a0b375baa054a5b3b073a532a032708187b3a2b372b381b3b253 4 11 (40359845613659) box19941_6_gram159 box19941_6_gram160
private theorem box19941_6_gram158_checked : box19941_6_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram156_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram158_run box19941_6_gram158_left_eq box19941_6_gram158_right_eq box19941_6_gram159_checked box19941_6_gram160_checked

def box19941_6_gram156 : Tree 12 := .split 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731 3 11 (-107808702752368) box19941_6_gram157 box19941_6_gram158
private theorem box19941_6_gram156_checked : box19941_6_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram156_run box19941_6_gram156_left_eq box19941_6_gram156_right_eq box19941_6_gram157_checked box19941_6_gram158_checked

private def box19941_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram155_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram161_run0 : Option (Grid 12) := box19941_6_gram161_run0Rows.map Grid.ofRows
private theorem box19941_6_gram161_run0_eq : (box19941_6_gram155_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram161_run0 := by decide +kernel

private theorem box19941_6_gram161_run : box19941_6_gram155_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram161_run0 :=
  box19941_6_gram161_run0_eq

def box19941_6_gram161 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram161_checked : box19941_6_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram161_run (by decide +kernel)

def box19941_6_gram155 : Tree 12 := .split 1 0xa1b4 1 11 (146756824595183) box19941_6_gram156 box19941_6_gram161
private theorem box19941_6_gram155_checked : box19941_6_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram155_run box19941_6_gram155_left_eq box19941_6_gram155_right_eq box19941_6_gram156_checked box19941_6_gram161_checked

private theorem box19941_6_gram162_run : box19941_6_gram154_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram154_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram154_right

private def box19941_6_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram154_right 0 0 1 11 (145093414183473) false).map Grid.toRows)
private def box19941_6_gram162_left : Option (Grid 12) := box19941_6_gram162_leftRows.map Grid.ofRows
private theorem box19941_6_gram162_left_eq : splitChild? row19941Orientation.signs box19941_6_gram154_right 0 0 1 11 (145093414183473) false = box19941_6_gram162_left := by decide +kernel

private def box19941_6_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram154_right 0 0 1 11 (145093414183473) true).map Grid.toRows)
private def box19941_6_gram162_right : Option (Grid 12) := box19941_6_gram162_rightRows.map Grid.ofRows
private theorem box19941_6_gram162_right_eq : splitChild? row19941Orientation.signs box19941_6_gram154_right 0 0 1 11 (145093414183473) true = box19941_6_gram162_right := by decide +kernel

private def box19941_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram162_left.bind (run row19941Orientation.signs 11 0x70b4b34175b44351754174baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_6_gram163_run0 : Option (Grid 12) := box19941_6_gram163_run0Rows.map Grid.ofRows
private theorem box19941_6_gram163_run0_eq : (box19941_6_gram162_left.bind (run row19941Orientation.signs 11 0x70b4b34175b44351754174baa2b5a5b454b1b051b731)) = box19941_6_gram163_run0 := by decide +kernel

private theorem box19941_6_gram163_run : box19941_6_gram162_left.bind (run row19941Orientation.signs 11 0x70b4b34175b44351754174baa2b5a5b454b1b051b731) = box19941_6_gram163_run0 :=
  box19941_6_gram163_run0_eq

private def box19941_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram163_run0 0 0 4 11 (87423006527693) false).map Grid.toRows)
private def box19941_6_gram163_left : Option (Grid 12) := box19941_6_gram163_leftRows.map Grid.ofRows
private theorem box19941_6_gram163_left_eq : splitChild? row19941Orientation.signs box19941_6_gram163_run0 0 0 4 11 (87423006527693) false = box19941_6_gram163_left := by decide +kernel

private def box19941_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram163_run0 0 0 4 11 (87423006527693) true).map Grid.toRows)
private def box19941_6_gram163_right : Option (Grid 12) := box19941_6_gram163_rightRows.map Grid.ofRows
private theorem box19941_6_gram163_right_eq : splitChild? row19941Orientation.signs box19941_6_gram163_run0 0 0 4 11 (87423006527693) true = box19941_6_gram163_right := by decide +kernel

private def box19941_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram163_left.bind (run row19941Orientation.signs 27 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a653653274baa3756375a5b475b4b754a35454b1))).map Grid.toRows)
private def box19941_6_gram164_run0 : Option (Grid 12) := box19941_6_gram164_run0Rows.map Grid.ofRows
private theorem box19941_6_gram164_run0_eq : (box19941_6_gram163_left.bind (run row19941Orientation.signs 27 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a653653274baa3756375a5b475b4b754a35454b1)) = box19941_6_gram164_run0 := by decide +kernel

private theorem box19941_6_gram164_run : box19941_6_gram163_left.bind (run row19941Orientation.signs 27 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a653653274baa3756375a5b475b4b754a35454b1) = box19941_6_gram164_run0 :=
  box19941_6_gram164_run0_eq

def box19941_6_gram164 : Tree 12 := .close 27 0x32a6a675a375637575b4a5b3a2b3a653b253a2535362653274ba65a7637575b4b754a653653274baa3756375a5b475b4b754a35454b1
private theorem box19941_6_gram164_checked : box19941_6_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram164_run (by decide +kernel)

private def box19941_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram163_right.bind (run row19941Orientation.signs 21 0x10535362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b475b4a354b07354b1b741b341))).map Grid.toRows)
private def box19941_6_gram165_run0 : Option (Grid 12) := box19941_6_gram165_run0Rows.map Grid.ofRows
private theorem box19941_6_gram165_run0_eq : (box19941_6_gram163_right.bind (run row19941Orientation.signs 21 0x10535362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b475b4a354b07354b1b741b341)) = box19941_6_gram165_run0 := by decide +kernel

private theorem box19941_6_gram165_run : box19941_6_gram163_right.bind (run row19941Orientation.signs 21 0x10535362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b475b4a354b07354b1b741b341) = box19941_6_gram165_run0 :=
  box19941_6_gram165_run0_eq

def box19941_6_gram165 : Tree 12 := .close 21 0x10535362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b475b4a354b07354b1b741b341
private theorem box19941_6_gram165_checked : box19941_6_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram165_run (by decide +kernel)

def box19941_6_gram163 : Tree 12 := .split 11 0x70b4b34175b44351754174baa2b5a5b454b1b051b731 4 11 (87423006527693) box19941_6_gram164 box19941_6_gram165
private theorem box19941_6_gram163_checked : box19941_6_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram163_run box19941_6_gram163_left_eq box19941_6_gram163_right_eq box19941_6_gram164_checked box19941_6_gram165_checked

private def box19941_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram162_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram166_run0 : Option (Grid 12) := box19941_6_gram166_run0Rows.map Grid.ofRows
private theorem box19941_6_gram166_run0_eq : (box19941_6_gram162_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram166_run0 := by decide +kernel

private theorem box19941_6_gram166_run : box19941_6_gram162_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram166_run0 :=
  box19941_6_gram166_run0_eq

def box19941_6_gram166 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram166_checked : box19941_6_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram166_run (by decide +kernel)

def box19941_6_gram162 : Tree 12 := .split 0 0x0 1 11 (145093414183473) box19941_6_gram163 box19941_6_gram166
private theorem box19941_6_gram162_checked : box19941_6_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram154_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram162_run box19941_6_gram162_left_eq box19941_6_gram162_right_eq box19941_6_gram163_checked box19941_6_gram166_checked

def box19941_6_gram154 : Tree 12 := .split 1 0xb251 4 11 (63891426070676) box19941_6_gram155 box19941_6_gram162
private theorem box19941_6_gram154_checked : box19941_6_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram153_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram154_run box19941_6_gram154_left_eq box19941_6_gram154_right_eq box19941_6_gram155_checked box19941_6_gram162_checked

private def box19941_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram153_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_6_gram167_run0 : Option (Grid 12) := box19941_6_gram167_run0Rows.map Grid.ofRows
private theorem box19941_6_gram167_run0_eq : (box19941_6_gram153_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_6_gram167_run0 := by decide +kernel

private theorem box19941_6_gram167_run : box19941_6_gram153_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_6_gram167_run0 :=
  box19941_6_gram167_run0_eq

private def box19941_6_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram167_run0 0 0 1 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram167_left : Option (Grid 12) := box19941_6_gram167_leftRows.map Grid.ofRows
private theorem box19941_6_gram167_left_eq : splitChild? row19941Orientation.signs box19941_6_gram167_run0 0 0 1 11 (158017747898744) false = box19941_6_gram167_left := by decide +kernel

private def box19941_6_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram167_run0 0 0 1 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram167_right : Option (Grid 12) := box19941_6_gram167_rightRows.map Grid.ofRows
private theorem box19941_6_gram167_right_eq : splitChild? row19941Orientation.signs box19941_6_gram167_run0 0 0 1 11 (158017747898744) true = box19941_6_gram167_right := by decide +kernel

private def box19941_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram167_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_6_gram168_run0 : Option (Grid 12) := box19941_6_gram168_run0Rows.map Grid.ofRows
private theorem box19941_6_gram168_run0_eq : (box19941_6_gram167_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_6_gram168_run0 := by decide +kernel

private theorem box19941_6_gram168_run : box19941_6_gram167_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_6_gram168_run0 :=
  box19941_6_gram168_run0_eq

private def box19941_6_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram168_run0 0 0 4 11 (63891426070676) false).map Grid.toRows)
private def box19941_6_gram168_left : Option (Grid 12) := box19941_6_gram168_leftRows.map Grid.ofRows
private theorem box19941_6_gram168_left_eq : splitChild? row19941Orientation.signs box19941_6_gram168_run0 0 0 4 11 (63891426070676) false = box19941_6_gram168_left := by decide +kernel

private def box19941_6_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram168_run0 0 0 4 11 (63891426070676) true).map Grid.toRows)
private def box19941_6_gram168_right : Option (Grid 12) := box19941_6_gram168_rightRows.map Grid.ofRows
private theorem box19941_6_gram168_right_eq : splitChild? row19941Orientation.signs box19941_6_gram168_run0 0 0 4 11 (63891426070676) true = box19941_6_gram168_right := by decide +kernel

private def box19941_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram168_left.bind (run row19941Orientation.signs 32 0x32ba32a6a276a675637575b4b754b7a3a653b253a2537253a35175ba54bab4a574a5a5b475b4b754b354a5b354b37541a341743143ba43b5a1b4b35454b354b143b0))).map Grid.toRows)
private def box19941_6_gram169_run0 : Option (Grid 12) := box19941_6_gram169_run0Rows.map Grid.ofRows
private theorem box19941_6_gram169_run0_eq : (box19941_6_gram168_left.bind (run row19941Orientation.signs 32 0x32ba32a6a276a675637575b4b754b7a3a653b253a2537253a35175ba54bab4a574a5a5b475b4b754b354a5b354b37541a341743143ba43b5a1b4b35454b354b143b0)) = box19941_6_gram169_run0 := by decide +kernel

private def box19941_6_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram169_run0.bind (run row19941Orientation.signs 1 0x32ba))).map Grid.toRows)
private def box19941_6_gram169_run32 : Option (Grid 12) := box19941_6_gram169_run32Rows.map Grid.ofRows
private theorem box19941_6_gram169_run32_eq : (box19941_6_gram169_run0.bind (run row19941Orientation.signs 1 0x32ba)) = box19941_6_gram169_run32 := by decide +kernel

private theorem box19941_6_gram169_run : box19941_6_gram168_left.bind (run row19941Orientation.signs 33 0x32ba32a6a276a675637575b4b754b7a3a653b253a2537253a35175ba54bab4a574a5a5b475b4b754b354a5b354b37541a341743143ba43b5a1b4b35454b354b143b0) = box19941_6_gram169_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x32ba32a6a276a675637575b4b754b7a3a653b253a2537253a35175ba54bab4a574a5a5b475b4b754b354a5b354b37541a341743143ba43b5a1b4b35454b354b143b0 box19941_6_gram169_run0_eq (box19941_6_gram169_run32_eq)

def box19941_6_gram169 : Tree 12 := .close 33 0x32ba32a6a276a675637575b4b754b7a3a653b253a2537253a35175ba54bab4a574a5a5b475b4b754b354a5b354b37541a341743143ba43b5a1b4b35454b354b143b0
private theorem box19941_6_gram169_checked : box19941_6_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram168_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram169_run (by decide +kernel)

private theorem box19941_6_gram170_run : box19941_6_gram168_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram168_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram168_right

private def box19941_6_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram168_right 0 0 3 11 (-49067279570025) false).map Grid.toRows)
private def box19941_6_gram170_left : Option (Grid 12) := box19941_6_gram170_leftRows.map Grid.ofRows
private theorem box19941_6_gram170_left_eq : splitChild? row19941Orientation.signs box19941_6_gram168_right 0 0 3 11 (-49067279570025) false = box19941_6_gram170_left := by decide +kernel

private def box19941_6_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram168_right 0 0 3 11 (-49067279570025) true).map Grid.toRows)
private def box19941_6_gram170_right : Option (Grid 12) := box19941_6_gram170_rightRows.map Grid.ofRows
private theorem box19941_6_gram170_right_eq : splitChild? row19941Orientation.signs box19941_6_gram168_right 0 0 3 11 (-49067279570025) true = box19941_6_gram170_right := by decide +kernel

private def box19941_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram170_left.bind (run row19941Orientation.signs 2 0x74bab721))).map Grid.toRows)
private def box19941_6_gram171_run0 : Option (Grid 12) := box19941_6_gram171_run0Rows.map Grid.ofRows
private theorem box19941_6_gram171_run0_eq : (box19941_6_gram170_left.bind (run row19941Orientation.signs 2 0x74bab721)) = box19941_6_gram171_run0 := by decide +kernel

private theorem box19941_6_gram171_run : box19941_6_gram170_left.bind (run row19941Orientation.signs 2 0x74bab721) = box19941_6_gram171_run0 :=
  box19941_6_gram171_run0_eq

private def box19941_6_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram171_run0 0 0 1 11 (134486167441727) false).map Grid.toRows)
private def box19941_6_gram171_left : Option (Grid 12) := box19941_6_gram171_leftRows.map Grid.ofRows
private theorem box19941_6_gram171_left_eq : splitChild? row19941Orientation.signs box19941_6_gram171_run0 0 0 1 11 (134486167441727) false = box19941_6_gram171_left := by decide +kernel

private def box19941_6_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram171_run0 0 0 1 11 (134486167441727) true).map Grid.toRows)
private def box19941_6_gram171_right : Option (Grid 12) := box19941_6_gram171_rightRows.map Grid.ofRows
private theorem box19941_6_gram171_right_eq : splitChild? row19941Orientation.signs box19941_6_gram171_run0 0 0 1 11 (134486167441727) true = box19941_6_gram171_right := by decide +kernel

private def box19941_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram171_left.bind (run row19941Orientation.signs 32 0x5362635265a775b4a5b3a65375326532b7306320321074ba21b570b4a354a5b3b2536052a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721))).map Grid.toRows)
private def box19941_6_gram172_run0 : Option (Grid 12) := box19941_6_gram172_run0Rows.map Grid.ofRows
private theorem box19941_6_gram172_run0_eq : (box19941_6_gram171_left.bind (run row19941Orientation.signs 32 0x5362635265a775b4a5b3a65375326532b7306320321074ba21b570b4a354a5b3b2536052a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721)) = box19941_6_gram172_run0 := by decide +kernel

private theorem box19941_6_gram172_run : box19941_6_gram171_left.bind (run row19941Orientation.signs 32 0x5362635265a775b4a5b3a65375326532b7306320321074ba21b570b4a354a5b3b2536052a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721) = box19941_6_gram172_run0 :=
  box19941_6_gram172_run0_eq

def box19941_6_gram172 : Tree 12 := .close 32 0x5362635265a775b4a5b3a65375326532b7306320321074ba21b570b4a354a5b3b2536052a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721
private theorem box19941_6_gram172_checked : box19941_6_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram172_run (by decide +kernel)

private def box19941_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram171_right.bind (run row19941Orientation.signs 20 0x5362635265a775b4a5b3a653b73074a5a354a5b3708143517541a34143b081b0a5b4a1b454b1b051))).map Grid.toRows)
private def box19941_6_gram173_run0 : Option (Grid 12) := box19941_6_gram173_run0Rows.map Grid.ofRows
private theorem box19941_6_gram173_run0_eq : (box19941_6_gram171_right.bind (run row19941Orientation.signs 20 0x5362635265a775b4a5b3a653b73074a5a354a5b3708143517541a34143b081b0a5b4a1b454b1b051)) = box19941_6_gram173_run0 := by decide +kernel

private theorem box19941_6_gram173_run : box19941_6_gram171_right.bind (run row19941Orientation.signs 20 0x5362635265a775b4a5b3a653b73074a5a354a5b3708143517541a34143b081b0a5b4a1b454b1b051) = box19941_6_gram173_run0 :=
  box19941_6_gram173_run0_eq

def box19941_6_gram173 : Tree 12 := .close 20 0x5362635265a775b4a5b3a653b73074a5a354a5b3708143517541a34143b081b0a5b4a1b454b1b051
private theorem box19941_6_gram173_checked : box19941_6_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram173_run (by decide +kernel)

def box19941_6_gram171 : Tree 12 := .split 2 0x74bab721 1 11 (134486167441727) box19941_6_gram172 box19941_6_gram173
private theorem box19941_6_gram171_checked : box19941_6_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram171_run box19941_6_gram171_left_eq box19941_6_gram171_right_eq box19941_6_gram172_checked box19941_6_gram173_checked

private def box19941_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram170_right.bind (run row19941Orientation.signs 9 0x60b363b260b2b652603232b0b683b083b253))).map Grid.toRows)
private def box19941_6_gram174_run0 : Option (Grid 12) := box19941_6_gram174_run0Rows.map Grid.ofRows
private theorem box19941_6_gram174_run0_eq : (box19941_6_gram170_right.bind (run row19941Orientation.signs 9 0x60b363b260b2b652603232b0b683b083b253)) = box19941_6_gram174_run0 := by decide +kernel

private theorem box19941_6_gram174_run : box19941_6_gram170_right.bind (run row19941Orientation.signs 9 0x60b363b260b2b652603232b0b683b083b253) = box19941_6_gram174_run0 :=
  box19941_6_gram174_run0_eq

def box19941_6_gram174 : Tree 12 := .close 9 0x60b363b260b2b652603232b0b683b083b253
private theorem box19941_6_gram174_checked : box19941_6_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram174_run (by decide +kernel)

def box19941_6_gram170 : Tree 12 := .split 0 0x0 3 11 (-49067279570025) box19941_6_gram171 box19941_6_gram174
private theorem box19941_6_gram170_checked : box19941_6_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram168_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram170_run box19941_6_gram170_left_eq box19941_6_gram170_right_eq box19941_6_gram171_checked box19941_6_gram174_checked

def box19941_6_gram168 : Tree 12 := .split 1 0xb051 4 11 (63891426070676) box19941_6_gram169 box19941_6_gram170
private theorem box19941_6_gram168_checked : box19941_6_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram167_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram168_run box19941_6_gram168_left_eq box19941_6_gram168_right_eq box19941_6_gram169_checked box19941_6_gram170_checked

private def box19941_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram167_right.bind (run row19941Orientation.signs 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731))).map Grid.toRows)
private def box19941_6_gram175_run0 : Option (Grid 12) := box19941_6_gram175_run0Rows.map Grid.ofRows
private theorem box19941_6_gram175_run0_eq : (box19941_6_gram167_right.bind (run row19941Orientation.signs 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731)) = box19941_6_gram175_run0 := by decide +kernel

private theorem box19941_6_gram175_run : box19941_6_gram167_right.bind (run row19941Orientation.signs 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731) = box19941_6_gram175_run0 :=
  box19941_6_gram175_run0_eq

private def box19941_6_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram175_run0 0 0 3 11 (-46869984423716) false).map Grid.toRows)
private def box19941_6_gram175_left : Option (Grid 12) := box19941_6_gram175_leftRows.map Grid.ofRows
private theorem box19941_6_gram175_left_eq : splitChild? row19941Orientation.signs box19941_6_gram175_run0 0 0 3 11 (-46869984423716) false = box19941_6_gram175_left := by decide +kernel

private def box19941_6_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram175_run0 0 0 3 11 (-46869984423716) true).map Grid.toRows)
private def box19941_6_gram175_right : Option (Grid 12) := box19941_6_gram175_rightRows.map Grid.ofRows
private theorem box19941_6_gram175_right_eq : splitChild? row19941Orientation.signs box19941_6_gram175_run0 0 0 3 11 (-46869984423716) true = box19941_6_gram175_right := by decide +kernel

private def box19941_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram175_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram176_run0 : Option (Grid 12) := box19941_6_gram176_run0Rows.map Grid.ofRows
private theorem box19941_6_gram176_run0_eq : (box19941_6_gram175_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram176_run0 := by decide +kernel

private theorem box19941_6_gram176_run : box19941_6_gram175_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram176_run0 :=
  box19941_6_gram176_run0_eq

def box19941_6_gram176 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram176_checked : box19941_6_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram176_run (by decide +kernel)

private def box19941_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram175_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351))).map Grid.toRows)
private def box19941_6_gram177_run0 : Option (Grid 12) := box19941_6_gram177_run0Rows.map Grid.ofRows
private theorem box19941_6_gram177_run0_eq : (box19941_6_gram175_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351)) = box19941_6_gram177_run0 := by decide +kernel

private theorem box19941_6_gram177_run : box19941_6_gram175_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351) = box19941_6_gram177_run0 :=
  box19941_6_gram177_run0_eq

def box19941_6_gram177 : Tree 12 := .close 8 0x5362635265a775a4a5b354b3a653a351
private theorem box19941_6_gram177_checked : box19941_6_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram177_run (by decide +kernel)

def box19941_6_gram175 : Tree 12 := .split 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731 3 11 (-46869984423716) box19941_6_gram176 box19941_6_gram177
private theorem box19941_6_gram175_checked : box19941_6_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram167_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram175_run box19941_6_gram175_left_eq box19941_6_gram175_right_eq box19941_6_gram176_checked box19941_6_gram177_checked

def box19941_6_gram167 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (158017747898744) box19941_6_gram168 box19941_6_gram175
private theorem box19941_6_gram167_checked : box19941_6_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram167_run box19941_6_gram167_left_eq box19941_6_gram167_right_eq box19941_6_gram168_checked box19941_6_gram175_checked

def box19941_6_gram153 : Tree 12 := .split 0 0x0 3 11 (-81306293983408) box19941_6_gram154 box19941_6_gram167
private theorem box19941_6_gram153_checked : box19941_6_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram153_run box19941_6_gram153_left_eq box19941_6_gram153_right_eq box19941_6_gram154_checked box19941_6_gram167_checked

private theorem box19941_6_gram178_run : box19941_6_gram152_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram152_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram152_right

private def box19941_6_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram152_right 0 0 3 11 (-81306293983408) false).map Grid.toRows)
private def box19941_6_gram178_left : Option (Grid 12) := box19941_6_gram178_leftRows.map Grid.ofRows
private theorem box19941_6_gram178_left_eq : splitChild? row19941Orientation.signs box19941_6_gram152_right 0 0 3 11 (-81306293983408) false = box19941_6_gram178_left := by decide +kernel

private def box19941_6_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram152_right 0 0 3 11 (-81306293983408) true).map Grid.toRows)
private def box19941_6_gram178_right : Option (Grid 12) := box19941_6_gram178_rightRows.map Grid.ofRows
private theorem box19941_6_gram178_right_eq : splitChild? row19941Orientation.signs box19941_6_gram152_right 0 0 3 11 (-81306293983408) true = box19941_6_gram178_right := by decide +kernel

private def box19941_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram178_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731))).map Grid.toRows)
private def box19941_6_gram179_run0 : Option (Grid 12) := box19941_6_gram179_run0Rows.map Grid.ofRows
private theorem box19941_6_gram179_run0_eq : (box19941_6_gram178_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731)) = box19941_6_gram179_run0 := by decide +kernel

private theorem box19941_6_gram179_run : box19941_6_gram178_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731) = box19941_6_gram179_run0 :=
  box19941_6_gram179_run0_eq

private def box19941_6_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram179_run0 0 0 4 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram179_left : Option (Grid 12) := box19941_6_gram179_leftRows.map Grid.ofRows
private theorem box19941_6_gram179_left_eq : splitChild? row19941Orientation.signs box19941_6_gram179_run0 0 0 4 11 (158017747898744) false = box19941_6_gram179_left := by decide +kernel

private def box19941_6_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram179_run0 0 0 4 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram179_right : Option (Grid 12) := box19941_6_gram179_rightRows.map Grid.ofRows
private theorem box19941_6_gram179_right_eq : splitChild? row19941Orientation.signs box19941_6_gram179_run0 0 0 4 11 (158017747898744) true = box19941_6_gram179_right := by decide +kernel

private def box19941_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram179_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_6_gram180_run0 : Option (Grid 12) := box19941_6_gram180_run0Rows.map Grid.ofRows
private theorem box19941_6_gram180_run0_eq : (box19941_6_gram179_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_6_gram180_run0 := by decide +kernel

private theorem box19941_6_gram180_run : box19941_6_gram179_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_6_gram180_run0 :=
  box19941_6_gram180_run0_eq

private def box19941_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram180_run0 0 0 1 11 (146791923754534) false).map Grid.toRows)
private def box19941_6_gram180_left : Option (Grid 12) := box19941_6_gram180_leftRows.map Grid.ofRows
private theorem box19941_6_gram180_left_eq : splitChild? row19941Orientation.signs box19941_6_gram180_run0 0 0 1 11 (146791923754534) false = box19941_6_gram180_left := by decide +kernel

private def box19941_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram180_run0 0 0 1 11 (146791923754534) true).map Grid.toRows)
private def box19941_6_gram180_right : Option (Grid 12) := box19941_6_gram180_rightRows.map Grid.ofRows
private theorem box19941_6_gram180_right_eq : splitChild? row19941Orientation.signs box19941_6_gram180_run0 0 0 1 11 (146791923754534) true = box19941_6_gram180_right := by decide +kernel

private def box19941_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram180_left.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741))).map Grid.toRows)
private def box19941_6_gram181_run0 : Option (Grid 12) := box19941_6_gram181_run0Rows.map Grid.ofRows
private theorem box19941_6_gram181_run0_eq : (box19941_6_gram180_left.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741)) = box19941_6_gram181_run0 := by decide +kernel

private def box19941_6_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram181_run0.bind (run row19941Orientation.signs 2 0x92612130))).map Grid.toRows)
private def box19941_6_gram181_run32 : Option (Grid 12) := box19941_6_gram181_run32Rows.map Grid.ofRows
private theorem box19941_6_gram181_run32_eq : (box19941_6_gram181_run0.bind (run row19941Orientation.signs 2 0x92612130)) = box19941_6_gram181_run32 := by decide +kernel

private theorem box19941_6_gram181_run : box19941_6_gram180_left.bind (run row19941Orientation.signs 34 0x926121306120321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741) = box19941_6_gram181_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x926121306120321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741 box19941_6_gram181_run0_eq (box19941_6_gram181_run32_eq)

def box19941_6_gram181 : Tree 12 := .close 34 0x926121306120321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741
private theorem box19941_6_gram181_checked : box19941_6_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram180_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram181_run (by decide +kernel)

private def box19941_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram180_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_6_gram182_run0 : Option (Grid 12) := box19941_6_gram182_run0Rows.map Grid.ofRows
private theorem box19941_6_gram182_run0_eq : (box19941_6_gram180_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_6_gram182_run0 := by decide +kernel

private theorem box19941_6_gram182_run : box19941_6_gram180_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_6_gram182_run0 :=
  box19941_6_gram182_run0_eq

def box19941_6_gram182 : Tree 12 := .close 1 0xb031
private theorem box19941_6_gram182_checked : box19941_6_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram180_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram182_run (by decide +kernel)

def box19941_6_gram180 : Tree 12 := .split 1 0x74ba 1 11 (146791923754534) box19941_6_gram181 box19941_6_gram182
private theorem box19941_6_gram180_checked : box19941_6_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram179_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram180_run box19941_6_gram180_left_eq box19941_6_gram180_right_eq box19941_6_gram181_checked box19941_6_gram182_checked

private def box19941_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram179_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_6_gram183_run0 : Option (Grid 12) := box19941_6_gram183_run0Rows.map Grid.ofRows
private theorem box19941_6_gram183_run0_eq : (box19941_6_gram179_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0)) = box19941_6_gram183_run0 := by decide +kernel

private theorem box19941_6_gram183_run : box19941_6_gram179_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0) = box19941_6_gram183_run0 :=
  box19941_6_gram183_run0_eq

def box19941_6_gram183 : Tree 12 := .close 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0
private theorem box19941_6_gram183_checked : box19941_6_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram183_run (by decide +kernel)

def box19941_6_gram179 : Tree 12 := .split 4 0xb05174ba81b3b731 4 11 (158017747898744) box19941_6_gram180 box19941_6_gram183
private theorem box19941_6_gram179_checked : box19941_6_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram179_run box19941_6_gram179_left_eq box19941_6_gram179_right_eq box19941_6_gram180_checked box19941_6_gram183_checked

private def box19941_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram178_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_6_gram184_run0 : Option (Grid 12) := box19941_6_gram184_run0Rows.map Grid.ofRows
private theorem box19941_6_gram184_run0_eq : (box19941_6_gram178_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_6_gram184_run0 := by decide +kernel

private theorem box19941_6_gram184_run : box19941_6_gram178_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_6_gram184_run0 :=
  box19941_6_gram184_run0_eq

private def box19941_6_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram184_run0 0 0 1 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram184_left : Option (Grid 12) := box19941_6_gram184_leftRows.map Grid.ofRows
private theorem box19941_6_gram184_left_eq : splitChild? row19941Orientation.signs box19941_6_gram184_run0 0 0 1 11 (158017747898744) false = box19941_6_gram184_left := by decide +kernel

private def box19941_6_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram184_run0 0 0 1 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram184_right : Option (Grid 12) := box19941_6_gram184_rightRows.map Grid.ofRows
private theorem box19941_6_gram184_right_eq : splitChild? row19941Orientation.signs box19941_6_gram184_run0 0 0 1 11 (158017747898744) true = box19941_6_gram184_right := by decide +kernel

private def box19941_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram184_left.bind (run row19941Orientation.signs 13 0x74bab74174bab74174bab74174bab74184b081b074bab051b721))).map Grid.toRows)
private def box19941_6_gram185_run0 : Option (Grid 12) := box19941_6_gram185_run0Rows.map Grid.ofRows
private theorem box19941_6_gram185_run0_eq : (box19941_6_gram184_left.bind (run row19941Orientation.signs 13 0x74bab74174bab74174bab74174bab74184b081b074bab051b721)) = box19941_6_gram185_run0 := by decide +kernel

private theorem box19941_6_gram185_run : box19941_6_gram184_left.bind (run row19941Orientation.signs 13 0x74bab74174bab74174bab74174bab74184b081b074bab051b721) = box19941_6_gram185_run0 :=
  box19941_6_gram185_run0_eq

private def box19941_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram185_run0 0 0 4 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram185_left : Option (Grid 12) := box19941_6_gram185_leftRows.map Grid.ofRows
private theorem box19941_6_gram185_left_eq : splitChild? row19941Orientation.signs box19941_6_gram185_run0 0 0 4 11 (158017747898744) false = box19941_6_gram185_left := by decide +kernel

private def box19941_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram185_run0 0 0 4 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram185_right : Option (Grid 12) := box19941_6_gram185_rightRows.map Grid.ofRows
private theorem box19941_6_gram185_right_eq : splitChild? row19941Orientation.signs box19941_6_gram185_run0 0 0 4 11 (158017747898744) true = box19941_6_gram185_right := by decide +kernel

private def box19941_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram185_left.bind (run row19941Orientation.signs 32 0xb932936163b0b6806120b6749174978386736073615393b263b260b2b671b741874174bab6a764a7b7a47084b974a6748471b741874074ba64a7b74174bab741))).map Grid.toRows)
private def box19941_6_gram186_run0 : Option (Grid 12) := box19941_6_gram186_run0Rows.map Grid.ofRows
private theorem box19941_6_gram186_run0_eq : (box19941_6_gram185_left.bind (run row19941Orientation.signs 32 0xb932936163b0b6806120b6749174978386736073615393b263b260b2b671b741874174bab6a764a7b7a47084b974a6748471b741874074ba64a7b74174bab741)) = box19941_6_gram186_run0 := by decide +kernel

private theorem box19941_6_gram186_run : box19941_6_gram185_left.bind (run row19941Orientation.signs 32 0xb932936163b0b6806120b6749174978386736073615393b263b260b2b671b741874174bab6a764a7b7a47084b974a6748471b741874074ba64a7b74174bab741) = box19941_6_gram186_run0 :=
  box19941_6_gram186_run0_eq

def box19941_6_gram186 : Tree 12 := .close 32 0xb932936163b0b6806120b6749174978386736073615393b263b260b2b671b741874174bab6a764a7b7a47084b974a6748471b741874074ba64a7b74174bab741
private theorem box19941_6_gram186_checked : box19941_6_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram186_run (by decide +kernel)

private def box19941_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram185_right.bind (run row19941Orientation.signs 12 0x91b8b194b97491749783874174ba93b8b7a4b974b74184b0))).map Grid.toRows)
private def box19941_6_gram187_run0 : Option (Grid 12) := box19941_6_gram187_run0Rows.map Grid.ofRows
private theorem box19941_6_gram187_run0_eq : (box19941_6_gram185_right.bind (run row19941Orientation.signs 12 0x91b8b194b97491749783874174ba93b8b7a4b974b74184b0)) = box19941_6_gram187_run0 := by decide +kernel

private theorem box19941_6_gram187_run : box19941_6_gram185_right.bind (run row19941Orientation.signs 12 0x91b8b194b97491749783874174ba93b8b7a4b974b74184b0) = box19941_6_gram187_run0 :=
  box19941_6_gram187_run0_eq

def box19941_6_gram187 : Tree 12 := .close 12 0x91b8b194b97491749783874174ba93b8b7a4b974b74184b0
private theorem box19941_6_gram187_checked : box19941_6_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram187_run (by decide +kernel)

def box19941_6_gram185 : Tree 12 := .split 13 0x74bab74174bab74174bab74174bab74184b081b074bab051b721 4 11 (158017747898744) box19941_6_gram186 box19941_6_gram187
private theorem box19941_6_gram185_checked : box19941_6_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram185_run box19941_6_gram185_left_eq box19941_6_gram185_right_eq box19941_6_gram186_checked box19941_6_gram187_checked

private def box19941_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram184_right.bind (run row19941Orientation.signs 12 0x74bab730b081708181b2821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_6_gram188_run0 : Option (Grid 12) := box19941_6_gram188_run0Rows.map Grid.ofRows
private theorem box19941_6_gram188_run0_eq : (box19941_6_gram184_right.bind (run row19941Orientation.signs 12 0x74bab730b081708181b2821082b381b3b253b351b051b731)) = box19941_6_gram188_run0 := by decide +kernel

private theorem box19941_6_gram188_run : box19941_6_gram184_right.bind (run row19941Orientation.signs 12 0x74bab730b081708181b2821082b381b3b253b351b051b731) = box19941_6_gram188_run0 :=
  box19941_6_gram188_run0_eq

private def box19941_6_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram188_run0 0 0 4 11 (158017747898744) false).map Grid.toRows)
private def box19941_6_gram188_left : Option (Grid 12) := box19941_6_gram188_leftRows.map Grid.ofRows
private theorem box19941_6_gram188_left_eq : splitChild? row19941Orientation.signs box19941_6_gram188_run0 0 0 4 11 (158017747898744) false = box19941_6_gram188_left := by decide +kernel

private def box19941_6_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram188_run0 0 0 4 11 (158017747898744) true).map Grid.toRows)
private def box19941_6_gram188_right : Option (Grid 12) := box19941_6_gram188_rightRows.map Grid.ofRows
private theorem box19941_6_gram188_right_eq : splitChild? row19941Orientation.signs box19941_6_gram188_run0 0 0 4 11 (158017747898744) true = box19941_6_gram188_right := by decide +kernel

private def box19941_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram188_left.bind (run row19941Orientation.signs 4 0xb3414351a5b454b1))).map Grid.toRows)
private def box19941_6_gram189_run0 : Option (Grid 12) := box19941_6_gram189_run0Rows.map Grid.ofRows
private theorem box19941_6_gram189_run0_eq : (box19941_6_gram188_left.bind (run row19941Orientation.signs 4 0xb3414351a5b454b1)) = box19941_6_gram189_run0 := by decide +kernel

private theorem box19941_6_gram189_run : box19941_6_gram188_left.bind (run row19941Orientation.signs 4 0xb3414351a5b454b1) = box19941_6_gram189_run0 :=
  box19941_6_gram189_run0_eq

private def box19941_6_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram189_run0 0 0 3 11 (-42241527993159) false).map Grid.toRows)
private def box19941_6_gram189_left : Option (Grid 12) := box19941_6_gram189_leftRows.map Grid.ofRows
private theorem box19941_6_gram189_left_eq : splitChild? row19941Orientation.signs box19941_6_gram189_run0 0 0 3 11 (-42241527993159) false = box19941_6_gram189_left := by decide +kernel

private def box19941_6_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram189_run0 0 0 3 11 (-42241527993159) true).map Grid.toRows)
private def box19941_6_gram189_right : Option (Grid 12) := box19941_6_gram189_rightRows.map Grid.ofRows
private theorem box19941_6_gram189_right_eq : splitChild? row19941Orientation.signs box19941_6_gram189_run0 0 0 3 11 (-42241527993159) true = box19941_6_gram189_right := by decide +kernel

private def box19941_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram189_left.bind (run row19941Orientation.signs 11 0x63ba63b8b6a7a653b6326381a3b781b3b253b671b731))).map Grid.toRows)
private def box19941_6_gram190_run0 : Option (Grid 12) := box19941_6_gram190_run0Rows.map Grid.ofRows
private theorem box19941_6_gram190_run0_eq : (box19941_6_gram189_left.bind (run row19941Orientation.signs 11 0x63ba63b8b6a7a653b6326381a3b781b3b253b671b731)) = box19941_6_gram190_run0 := by decide +kernel

private theorem box19941_6_gram190_run : box19941_6_gram189_left.bind (run row19941Orientation.signs 11 0x63ba63b8b6a7a653b6326381a3b781b3b253b671b731) = box19941_6_gram190_run0 :=
  box19941_6_gram190_run0_eq

def box19941_6_gram190 : Tree 12 := .close 11 0x63ba63b8b6a7a653b6326381a3b781b3b253b671b731
private theorem box19941_6_gram190_checked : box19941_6_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram189_left = true :=
  Tree.checkToFrom_close_eq box19941_6_gram190_run (by decide +kernel)

private def box19941_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram189_right.bind (run row19941Orientation.signs 11 0x206363b260b2b062b6526532638181b3b683b083b253))).map Grid.toRows)
private def box19941_6_gram191_run0 : Option (Grid 12) := box19941_6_gram191_run0Rows.map Grid.ofRows
private theorem box19941_6_gram191_run0_eq : (box19941_6_gram189_right.bind (run row19941Orientation.signs 11 0x206363b260b2b062b6526532638181b3b683b083b253)) = box19941_6_gram191_run0 := by decide +kernel

private theorem box19941_6_gram191_run : box19941_6_gram189_right.bind (run row19941Orientation.signs 11 0x206363b260b2b062b6526532638181b3b683b083b253) = box19941_6_gram191_run0 :=
  box19941_6_gram191_run0_eq

def box19941_6_gram191 : Tree 12 := .close 11 0x206363b260b2b062b6526532638181b3b683b083b253
private theorem box19941_6_gram191_checked : box19941_6_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram189_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram191_run (by decide +kernel)

def box19941_6_gram189 : Tree 12 := .split 4 0xb3414351a5b454b1 3 11 (-42241527993159) box19941_6_gram190 box19941_6_gram191
private theorem box19941_6_gram189_checked : box19941_6_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram188_left = true :=
  Tree.checkToFrom_split_eq box19941_6_gram189_run box19941_6_gram189_left_eq box19941_6_gram189_right_eq box19941_6_gram190_checked box19941_6_gram191_checked

private def box19941_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram188_right.bind (run row19941Orientation.signs 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0))).map Grid.toRows)
private def box19941_6_gram192_run0 : Option (Grid 12) := box19941_6_gram192_run0Rows.map Grid.ofRows
private theorem box19941_6_gram192_run0_eq : (box19941_6_gram188_right.bind (run row19941Orientation.signs 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0)) = box19941_6_gram192_run0 := by decide +kernel

private theorem box19941_6_gram192_run : box19941_6_gram188_right.bind (run row19941Orientation.signs 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0) = box19941_6_gram192_run0 :=
  box19941_6_gram192_run0_eq

def box19941_6_gram192 : Tree 12 := .close 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0
private theorem box19941_6_gram192_checked : box19941_6_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_6_gram192_run (by decide +kernel)

def box19941_6_gram188 : Tree 12 := .split 12 0x74bab730b081708181b2821082b381b3b253b351b051b731 4 11 (158017747898744) box19941_6_gram189 box19941_6_gram192
private theorem box19941_6_gram188_checked : box19941_6_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram188_run box19941_6_gram188_left_eq box19941_6_gram188_right_eq box19941_6_gram189_checked box19941_6_gram192_checked

def box19941_6_gram184 : Tree 12 := .split 2 0xb083b253 1 11 (158017747898744) box19941_6_gram185 box19941_6_gram188
private theorem box19941_6_gram184_checked : box19941_6_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram178_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram184_run box19941_6_gram184_left_eq box19941_6_gram184_right_eq box19941_6_gram185_checked box19941_6_gram188_checked

def box19941_6_gram178 : Tree 12 := .split 0 0x0 3 11 (-81306293983408) box19941_6_gram179 box19941_6_gram184
private theorem box19941_6_gram178_checked : box19941_6_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram152_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram178_run box19941_6_gram178_left_eq box19941_6_gram178_right_eq box19941_6_gram179_checked box19941_6_gram184_checked

def box19941_6_gram152 : Tree 12 := .split 18 0x653263207253605250218230213032102153213032102153213032102153b35121303210 4 11 (110954586984710) box19941_6_gram153 box19941_6_gram178
theorem box19941_6_gram152_checked : box19941_6_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_6_gram152_run box19941_6_gram152_left_eq box19941_6_gram152_right_eq box19941_6_gram153_checked box19941_6_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
