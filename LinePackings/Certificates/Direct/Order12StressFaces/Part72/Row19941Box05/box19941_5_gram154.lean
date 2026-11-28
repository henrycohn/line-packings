module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05.Bounds

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram0_right.bind (run row19941Orientation.signs 19 0x6532632072536052502182302130321021533210213032102153213032102153b35121303210))).map Grid.toRows)
private def box19941_5_gram154_run0 : Option (Grid 12) := box19941_5_gram154_run0Rows.map Grid.ofRows
private theorem box19941_5_gram154_run0_eq : (box19941_5_gram0_right.bind (run row19941Orientation.signs 19 0x6532632072536052502182302130321021533210213032102153213032102153b35121303210)) = box19941_5_gram154_run0 := by decide +kernel

private theorem box19941_5_gram154_run : box19941_5_gram0_right.bind (run row19941Orientation.signs 19 0x6532632072536052502182302130321021533210213032102153213032102153b35121303210) = box19941_5_gram154_run0 :=
  box19941_5_gram154_run0_eq

private def box19941_5_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram154_run0 0 0 4 11 (110593422978630) false).map Grid.toRows)
private def box19941_5_gram154_left : Option (Grid 12) := box19941_5_gram154_leftRows.map Grid.ofRows
private theorem box19941_5_gram154_left_eq : splitChild? row19941Orientation.signs box19941_5_gram154_run0 0 0 4 11 (110593422978630) false = box19941_5_gram154_left := by decide +kernel

private def box19941_5_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram154_run0 0 0 4 11 (110593422978630) true).map Grid.toRows)
private def box19941_5_gram154_right : Option (Grid 12) := box19941_5_gram154_rightRows.map Grid.ofRows
private theorem box19941_5_gram154_right_eq : splitChild? row19941Orientation.signs box19941_5_gram154_run0 0 0 4 11 (110593422978630) true = box19941_5_gram154_right := by decide +kernel

private theorem box19941_5_gram155_run : box19941_5_gram154_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram154_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram154_left

private def box19941_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram154_left 0 0 3 11 (-81362126544432) false).map Grid.toRows)
private def box19941_5_gram155_left : Option (Grid 12) := box19941_5_gram155_leftRows.map Grid.ofRows
private theorem box19941_5_gram155_left_eq : splitChild? row19941Orientation.signs box19941_5_gram154_left 0 0 3 11 (-81362126544432) false = box19941_5_gram155_left := by decide +kernel

private def box19941_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram154_left 0 0 3 11 (-81362126544432) true).map Grid.toRows)
private def box19941_5_gram155_right : Option (Grid 12) := box19941_5_gram155_rightRows.map Grid.ofRows
private theorem box19941_5_gram155_right_eq : splitChild? row19941Orientation.signs box19941_5_gram154_left 0 0 3 11 (-81362126544432) true = box19941_5_gram155_right := by decide +kernel

private theorem box19941_5_gram156_run : box19941_5_gram155_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram155_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram155_left

private def box19941_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram155_left 0 0 4 11 (63442039038289) false).map Grid.toRows)
private def box19941_5_gram156_left : Option (Grid 12) := box19941_5_gram156_leftRows.map Grid.ofRows
private theorem box19941_5_gram156_left_eq : splitChild? row19941Orientation.signs box19941_5_gram155_left 0 0 4 11 (63442039038289) false = box19941_5_gram156_left := by decide +kernel

private def box19941_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram155_left 0 0 4 11 (63442039038289) true).map Grid.toRows)
private def box19941_5_gram156_right : Option (Grid 12) := box19941_5_gram156_rightRows.map Grid.ofRows
private theorem box19941_5_gram156_right_eq : splitChild? row19941Orientation.signs box19941_5_gram155_left 0 0 4 11 (63442039038289) true = box19941_5_gram156_right := by decide +kernel

private def box19941_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram156_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_5_gram157_run0 : Option (Grid 12) := box19941_5_gram157_run0Rows.map Grid.ofRows
private theorem box19941_5_gram157_run0_eq : (box19941_5_gram156_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_5_gram157_run0 := by decide +kernel

private theorem box19941_5_gram157_run : box19941_5_gram156_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_5_gram157_run0 :=
  box19941_5_gram157_run0_eq

private def box19941_5_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram157_run0 0 0 1 11 (146596573088731) false).map Grid.toRows)
private def box19941_5_gram157_left : Option (Grid 12) := box19941_5_gram157_leftRows.map Grid.ofRows
private theorem box19941_5_gram157_left_eq : splitChild? row19941Orientation.signs box19941_5_gram157_run0 0 0 1 11 (146596573088731) false = box19941_5_gram157_left := by decide +kernel

private def box19941_5_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram157_run0 0 0 1 11 (146596573088731) true).map Grid.toRows)
private def box19941_5_gram157_right : Option (Grid 12) := box19941_5_gram157_rightRows.map Grid.ofRows
private theorem box19941_5_gram157_right_eq : splitChild? row19941Orientation.signs box19941_5_gram157_run0 0 0 1 11 (146596573088731) true = box19941_5_gram157_right := by decide +kernel

private def box19941_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram157_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_5_gram158_run0 : Option (Grid 12) := box19941_5_gram158_run0Rows.map Grid.ofRows
private theorem box19941_5_gram158_run0_eq : (box19941_5_gram157_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731)) = box19941_5_gram158_run0 := by decide +kernel

private theorem box19941_5_gram158_run : box19941_5_gram157_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731) = box19941_5_gram158_run0 :=
  box19941_5_gram158_run0_eq

private def box19941_5_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram158_run0 0 0 3 11 (-108200945323973) false).map Grid.toRows)
private def box19941_5_gram158_left : Option (Grid 12) := box19941_5_gram158_leftRows.map Grid.ofRows
private theorem box19941_5_gram158_left_eq : splitChild? row19941Orientation.signs box19941_5_gram158_run0 0 0 3 11 (-108200945323973) false = box19941_5_gram158_left := by decide +kernel

private def box19941_5_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram158_run0 0 0 3 11 (-108200945323973) true).map Grid.toRows)
private def box19941_5_gram158_right : Option (Grid 12) := box19941_5_gram158_rightRows.map Grid.ofRows
private theorem box19941_5_gram158_right_eq : splitChild? row19941Orientation.signs box19941_5_gram158_run0 0 0 3 11 (-108200945323973) true = box19941_5_gram158_right := by decide +kernel

private def box19941_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram158_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram159_run0 : Option (Grid 12) := box19941_5_gram159_run0Rows.map Grid.ofRows
private theorem box19941_5_gram159_run0_eq : (box19941_5_gram158_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram159_run0 := by decide +kernel

private theorem box19941_5_gram159_run : box19941_5_gram158_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram159_run0 :=
  box19941_5_gram159_run0_eq

def box19941_5_gram159 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram159_checked : box19941_5_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram158_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram159_run (by decide +kernel)

private def box19941_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram158_right.bind (run row19941Orientation.signs 21 0xa276a65365326320605250b4b07370b474a5a0b3b07375baa054a5b3a532a0327081a2b372b381b3b253))).map Grid.toRows)
private def box19941_5_gram160_run0 : Option (Grid 12) := box19941_5_gram160_run0Rows.map Grid.ofRows
private theorem box19941_5_gram160_run0_eq : (box19941_5_gram158_right.bind (run row19941Orientation.signs 21 0xa276a65365326320605250b4b07370b474a5a0b3b07375baa054a5b3a532a0327081a2b372b381b3b253)) = box19941_5_gram160_run0 := by decide +kernel

private theorem box19941_5_gram160_run : box19941_5_gram158_right.bind (run row19941Orientation.signs 21 0xa276a65365326320605250b4b07370b474a5a0b3b07375baa054a5b3a532a0327081a2b372b381b3b253) = box19941_5_gram160_run0 :=
  box19941_5_gram160_run0_eq

private def box19941_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram160_run0 0 0 4 11 (39866347068118) false).map Grid.toRows)
private def box19941_5_gram160_left : Option (Grid 12) := box19941_5_gram160_leftRows.map Grid.ofRows
private theorem box19941_5_gram160_left_eq : splitChild? row19941Orientation.signs box19941_5_gram160_run0 0 0 4 11 (39866347068118) false = box19941_5_gram160_left := by decide +kernel

private def box19941_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram160_run0 0 0 4 11 (39866347068118) true).map Grid.toRows)
private def box19941_5_gram160_right : Option (Grid 12) := box19941_5_gram160_rightRows.map Grid.ofRows
private theorem box19941_5_gram160_right_eq : splitChild? row19941Orientation.signs box19941_5_gram160_run0 0 0 4 11 (39866347068118) true = box19941_5_gram160_right := by decide +kernel

private def box19941_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram160_left.bind (run row19941Orientation.signs 24 0x532053ba32ba32a6a276a6756375a5b375a372a3b253a2537253a63253a1a351a531a13075baa5b4a1b4a0b454b1b041))).map Grid.toRows)
private def box19941_5_gram161_run0 : Option (Grid 12) := box19941_5_gram161_run0Rows.map Grid.ofRows
private theorem box19941_5_gram161_run0_eq : (box19941_5_gram160_left.bind (run row19941Orientation.signs 24 0x532053ba32ba32a6a276a6756375a5b375a372a3b253a2537253a63253a1a351a531a13075baa5b4a1b4a0b454b1b041)) = box19941_5_gram161_run0 := by decide +kernel

private theorem box19941_5_gram161_run : box19941_5_gram160_left.bind (run row19941Orientation.signs 24 0x532053ba32ba32a6a276a6756375a5b375a372a3b253a2537253a63253a1a351a531a13075baa5b4a1b4a0b454b1b041) = box19941_5_gram161_run0 :=
  box19941_5_gram161_run0_eq

def box19941_5_gram161 : Tree 12 := .close 24 0x532053ba32ba32a6a276a6756375a5b375a372a3b253a2537253a63253a1a351a531a13075baa5b4a1b4a0b454b1b041
private theorem box19941_5_gram161_checked : box19941_5_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram160_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram161_run (by decide +kernel)

private def box19941_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram160_right.bind (run row19941Orientation.signs 14 0x536263526320321065a7a5b321535362605265a775b4b754a63254b1))).map Grid.toRows)
private def box19941_5_gram162_run0 : Option (Grid 12) := box19941_5_gram162_run0Rows.map Grid.ofRows
private theorem box19941_5_gram162_run0_eq : (box19941_5_gram160_right.bind (run row19941Orientation.signs 14 0x536263526320321065a7a5b321535362605265a775b4b754a63254b1)) = box19941_5_gram162_run0 := by decide +kernel

private theorem box19941_5_gram162_run : box19941_5_gram160_right.bind (run row19941Orientation.signs 14 0x536263526320321065a7a5b321535362605265a775b4b754a63254b1) = box19941_5_gram162_run0 :=
  box19941_5_gram162_run0_eq

def box19941_5_gram162 : Tree 12 := .close 14 0x536263526320321065a7a5b321535362605265a775b4b754a63254b1
private theorem box19941_5_gram162_checked : box19941_5_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram160_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram162_run (by decide +kernel)

def box19941_5_gram160 : Tree 12 := .split 21 0xa276a65365326320605250b4b07370b474a5a0b3b07375baa054a5b3a532a0327081a2b372b381b3b253 4 11 (39866347068118) box19941_5_gram161 box19941_5_gram162
private theorem box19941_5_gram160_checked : box19941_5_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram158_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram160_run box19941_5_gram160_left_eq box19941_5_gram160_right_eq box19941_5_gram161_checked box19941_5_gram162_checked

def box19941_5_gram158 : Tree 12 := .split 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731 3 11 (-108200945323973) box19941_5_gram159 box19941_5_gram160
private theorem box19941_5_gram158_checked : box19941_5_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram157_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram158_run box19941_5_gram158_left_eq box19941_5_gram158_right_eq box19941_5_gram159_checked box19941_5_gram160_checked

private def box19941_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram157_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram163_run0 : Option (Grid 12) := box19941_5_gram163_run0Rows.map Grid.ofRows
private theorem box19941_5_gram163_run0_eq : (box19941_5_gram157_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram163_run0 := by decide +kernel

private theorem box19941_5_gram163_run : box19941_5_gram157_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram163_run0 :=
  box19941_5_gram163_run0_eq

def box19941_5_gram163 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram163_checked : box19941_5_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram163_run (by decide +kernel)

def box19941_5_gram157 : Tree 12 := .split 1 0xa1b4 1 11 (146596573088731) box19941_5_gram158 box19941_5_gram163
private theorem box19941_5_gram157_checked : box19941_5_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram156_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram157_run box19941_5_gram157_left_eq box19941_5_gram157_right_eq box19941_5_gram158_checked box19941_5_gram163_checked

private theorem box19941_5_gram164_run : box19941_5_gram156_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram156_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram156_right

private def box19941_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram156_right 0 0 1 11 (144944705977232) false).map Grid.toRows)
private def box19941_5_gram164_left : Option (Grid 12) := box19941_5_gram164_leftRows.map Grid.ofRows
private theorem box19941_5_gram164_left_eq : splitChild? row19941Orientation.signs box19941_5_gram156_right 0 0 1 11 (144944705977232) false = box19941_5_gram164_left := by decide +kernel

private def box19941_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram156_right 0 0 1 11 (144944705977232) true).map Grid.toRows)
private def box19941_5_gram164_right : Option (Grid 12) := box19941_5_gram164_rightRows.map Grid.ofRows
private theorem box19941_5_gram164_right_eq : splitChild? row19941Orientation.signs box19941_5_gram156_right 0 0 1 11 (144944705977232) true = box19941_5_gram164_right := by decide +kernel

private def box19941_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram164_left.bind (run row19941Orientation.signs 9 0x70b475b44351754174baa5b454b1b051b731))).map Grid.toRows)
private def box19941_5_gram165_run0 : Option (Grid 12) := box19941_5_gram165_run0Rows.map Grid.ofRows
private theorem box19941_5_gram165_run0_eq : (box19941_5_gram164_left.bind (run row19941Orientation.signs 9 0x70b475b44351754174baa5b454b1b051b731)) = box19941_5_gram165_run0 := by decide +kernel

private theorem box19941_5_gram165_run : box19941_5_gram164_left.bind (run row19941Orientation.signs 9 0x70b475b44351754174baa5b454b1b051b731) = box19941_5_gram165_run0 :=
  box19941_5_gram165_run0_eq

private def box19941_5_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram165_run0 0 0 4 11 (87017731008459) false).map Grid.toRows)
private def box19941_5_gram165_left : Option (Grid 12) := box19941_5_gram165_leftRows.map Grid.ofRows
private theorem box19941_5_gram165_left_eq : splitChild? row19941Orientation.signs box19941_5_gram165_run0 0 0 4 11 (87017731008459) false = box19941_5_gram165_left := by decide +kernel

private def box19941_5_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram165_run0 0 0 4 11 (87017731008459) true).map Grid.toRows)
private def box19941_5_gram165_right : Option (Grid 12) := box19941_5_gram165_rightRows.map Grid.ofRows
private theorem box19941_5_gram165_right_eq : splitChild? row19941Orientation.signs box19941_5_gram165_run0 0 0 4 11 (87017731008459) true = box19941_5_gram165_right := by decide +kernel

private def box19941_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram165_left.bind (run row19941Orientation.signs 14 0x5362635265a775b4a653653274baa3756375a5b475b4b754a35454b1))).map Grid.toRows)
private def box19941_5_gram166_run0 : Option (Grid 12) := box19941_5_gram166_run0Rows.map Grid.ofRows
private theorem box19941_5_gram166_run0_eq : (box19941_5_gram165_left.bind (run row19941Orientation.signs 14 0x5362635265a775b4a653653274baa3756375a5b475b4b754a35454b1)) = box19941_5_gram166_run0 := by decide +kernel

private theorem box19941_5_gram166_run : box19941_5_gram165_left.bind (run row19941Orientation.signs 14 0x5362635265a775b4a653653274baa3756375a5b475b4b754a35454b1) = box19941_5_gram166_run0 :=
  box19941_5_gram166_run0_eq

def box19941_5_gram166 : Tree 12 := .close 14 0x5362635265a775b4a653653274baa3756375a5b475b4b754a35454b1
private theorem box19941_5_gram166_checked : box19941_5_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram166_run (by decide +kernel)

private def box19941_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram165_right.bind (run row19941Orientation.signs 17 0x5362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b4a354b073b341))).map Grid.toRows)
private def box19941_5_gram167_run0 : Option (Grid 12) := box19941_5_gram167_run0Rows.map Grid.ofRows
private theorem box19941_5_gram167_run0_eq : (box19941_5_gram165_right.bind (run row19941Orientation.signs 17 0x5362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b4a354b073b341)) = box19941_5_gram167_run0 := by decide +kernel

private theorem box19941_5_gram167_run : box19941_5_gram165_right.bind (run row19941Orientation.signs 17 0x5362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b4a354b073b341) = box19941_5_gram167_run0 :=
  box19941_5_gram167_run0_eq

def box19941_5_gram167 : Tree 12 := .close 17 0x5362635265a775b4a67464b074bab6a7a653b671b74174baa375a5b4a354b073b341
private theorem box19941_5_gram167_checked : box19941_5_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram167_run (by decide +kernel)

def box19941_5_gram165 : Tree 12 := .split 9 0x70b475b44351754174baa5b454b1b051b731 4 11 (87017731008459) box19941_5_gram166 box19941_5_gram167
private theorem box19941_5_gram165_checked : box19941_5_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram165_run box19941_5_gram165_left_eq box19941_5_gram165_right_eq box19941_5_gram166_checked box19941_5_gram167_checked

private def box19941_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram164_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram168_run0 : Option (Grid 12) := box19941_5_gram168_run0Rows.map Grid.ofRows
private theorem box19941_5_gram168_run0_eq : (box19941_5_gram164_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram168_run0 := by decide +kernel

private theorem box19941_5_gram168_run : box19941_5_gram164_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram168_run0 :=
  box19941_5_gram168_run0_eq

def box19941_5_gram168 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram168_checked : box19941_5_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram164_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram168_run (by decide +kernel)

def box19941_5_gram164 : Tree 12 := .split 0 0x0 1 11 (144944705977232) box19941_5_gram165 box19941_5_gram168
private theorem box19941_5_gram164_checked : box19941_5_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram156_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram164_run box19941_5_gram164_left_eq box19941_5_gram164_right_eq box19941_5_gram165_checked box19941_5_gram168_checked

def box19941_5_gram156 : Tree 12 := .split 0 0x0 4 11 (63442039038289) box19941_5_gram157 box19941_5_gram164
private theorem box19941_5_gram156_checked : box19941_5_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram156_run box19941_5_gram156_left_eq box19941_5_gram156_right_eq box19941_5_gram157_checked box19941_5_gram164_checked

private def box19941_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram155_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_5_gram169_run0 : Option (Grid 12) := box19941_5_gram169_run0Rows.map Grid.ofRows
private theorem box19941_5_gram169_run0_eq : (box19941_5_gram155_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_5_gram169_run0 := by decide +kernel

private theorem box19941_5_gram169_run : box19941_5_gram155_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_5_gram169_run0 :=
  box19941_5_gram169_run0_eq

private def box19941_5_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram169_run0 0 0 1 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram169_left : Option (Grid 12) := box19941_5_gram169_leftRows.map Grid.ofRows
private theorem box19941_5_gram169_left_eq : splitChild? row19941Orientation.signs box19941_5_gram169_run0 0 0 1 11 (157744806918971) false = box19941_5_gram169_left := by decide +kernel

private def box19941_5_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram169_run0 0 0 1 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram169_right : Option (Grid 12) := box19941_5_gram169_rightRows.map Grid.ofRows
private theorem box19941_5_gram169_right_eq : splitChild? row19941Orientation.signs box19941_5_gram169_run0 0 0 1 11 (157744806918971) true = box19941_5_gram169_right := by decide +kernel

private def box19941_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram169_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_5_gram170_run0 : Option (Grid 12) := box19941_5_gram170_run0Rows.map Grid.ofRows
private theorem box19941_5_gram170_run0_eq : (box19941_5_gram169_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_5_gram170_run0 := by decide +kernel

private theorem box19941_5_gram170_run : box19941_5_gram169_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_5_gram170_run0 :=
  box19941_5_gram170_run0_eq

private def box19941_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram170_run0 0 0 4 11 (63442039038289) false).map Grid.toRows)
private def box19941_5_gram170_left : Option (Grid 12) := box19941_5_gram170_leftRows.map Grid.ofRows
private theorem box19941_5_gram170_left_eq : splitChild? row19941Orientation.signs box19941_5_gram170_run0 0 0 4 11 (63442039038289) false = box19941_5_gram170_left := by decide +kernel

private def box19941_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram170_run0 0 0 4 11 (63442039038289) true).map Grid.toRows)
private def box19941_5_gram170_right : Option (Grid 12) := box19941_5_gram170_rightRows.map Grid.ofRows
private theorem box19941_5_gram170_right_eq : splitChild? row19941Orientation.signs box19941_5_gram170_run0 0 0 4 11 (63442039038289) true = box19941_5_gram170_right := by decide +kernel

private def box19941_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram170_left.bind (run row19941Orientation.signs 26 0x32a6a675637575b4b754b7a3a653a253a35154bab4a574a575b4b754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0))).map Grid.toRows)
private def box19941_5_gram171_run0 : Option (Grid 12) := box19941_5_gram171_run0Rows.map Grid.ofRows
private theorem box19941_5_gram171_run0_eq : (box19941_5_gram170_left.bind (run row19941Orientation.signs 26 0x32a6a675637575b4b754b7a3a653a253a35154bab4a574a575b4b754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0)) = box19941_5_gram171_run0 := by decide +kernel

private theorem box19941_5_gram171_run : box19941_5_gram170_left.bind (run row19941Orientation.signs 26 0x32a6a675637575b4b754b7a3a653a253a35154bab4a574a575b4b754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0) = box19941_5_gram171_run0 :=
  box19941_5_gram171_run0_eq

def box19941_5_gram171 : Tree 12 := .close 26 0x32a6a675637575b4b754b7a3a653a253a35154bab4a574a575b4b754a5b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0
private theorem box19941_5_gram171_checked : box19941_5_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram170_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram171_run (by decide +kernel)

private theorem box19941_5_gram172_run : box19941_5_gram170_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram170_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram170_right

private def box19941_5_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram170_right 0 0 3 11 (-48826390821190) false).map Grid.toRows)
private def box19941_5_gram172_left : Option (Grid 12) := box19941_5_gram172_leftRows.map Grid.ofRows
private theorem box19941_5_gram172_left_eq : splitChild? row19941Orientation.signs box19941_5_gram170_right 0 0 3 11 (-48826390821190) false = box19941_5_gram172_left := by decide +kernel

private def box19941_5_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram170_right 0 0 3 11 (-48826390821190) true).map Grid.toRows)
private def box19941_5_gram172_right : Option (Grid 12) := box19941_5_gram172_rightRows.map Grid.ofRows
private theorem box19941_5_gram172_right_eq : splitChild? row19941Orientation.signs box19941_5_gram170_right 0 0 3 11 (-48826390821190) true = box19941_5_gram172_right := by decide +kernel

private def box19941_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram172_left.bind (run row19941Orientation.signs 3 0x74bab721b253))).map Grid.toRows)
private def box19941_5_gram173_run0 : Option (Grid 12) := box19941_5_gram173_run0Rows.map Grid.ofRows
private theorem box19941_5_gram173_run0_eq : (box19941_5_gram172_left.bind (run row19941Orientation.signs 3 0x74bab721b253)) = box19941_5_gram173_run0 := by decide +kernel

private theorem box19941_5_gram173_run : box19941_5_gram172_left.bind (run row19941Orientation.signs 3 0x74bab721b253) = box19941_5_gram173_run0 :=
  box19941_5_gram173_run0_eq

private def box19941_5_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram173_run0 0 0 1 11 (134169114948800) false).map Grid.toRows)
private def box19941_5_gram173_left : Option (Grid 12) := box19941_5_gram173_leftRows.map Grid.ofRows
private theorem box19941_5_gram173_left_eq : splitChild? row19941Orientation.signs box19941_5_gram173_run0 0 0 1 11 (134169114948800) false = box19941_5_gram173_left := by decide +kernel

private def box19941_5_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram173_run0 0 0 1 11 (134169114948800) true).map Grid.toRows)
private def box19941_5_gram173_right : Option (Grid 12) := box19941_5_gram173_rightRows.map Grid.ofRows
private theorem box19941_5_gram173_right_eq : splitChild? row19941Orientation.signs box19941_5_gram173_run0 0 0 1 11 (134169114948800) true = box19941_5_gram173_right := by decide +kernel

private def box19941_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram173_left.bind (run row19941Orientation.signs 32 0x306263526052321065a721b575b4a5b3a653b253753265325021b73021306320321074ba70b4a354a5b360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721))).map Grid.toRows)
private def box19941_5_gram174_run0 : Option (Grid 12) := box19941_5_gram174_run0Rows.map Grid.ofRows
private theorem box19941_5_gram174_run0_eq : (box19941_5_gram173_left.bind (run row19941Orientation.signs 32 0x306263526052321065a721b575b4a5b3a653b253753265325021b73021306320321074ba70b4a354a5b360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721)) = box19941_5_gram174_run0 := by decide +kernel

private def box19941_5_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram174_run0.bind (run row19941Orientation.signs 5 0x306263526052321065a7))).map Grid.toRows)
private def box19941_5_gram174_run32 : Option (Grid 12) := box19941_5_gram174_run32Rows.map Grid.ofRows
private theorem box19941_5_gram174_run32_eq : (box19941_5_gram174_run0.bind (run row19941Orientation.signs 5 0x306263526052321065a7)) = box19941_5_gram174_run32 := by decide +kernel

private theorem box19941_5_gram174_run : box19941_5_gram173_left.bind (run row19941Orientation.signs 37 0x306263526052321065a721b575b4a5b3a653b253753265325021b73021306320321074ba70b4a354a5b360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721) = box19941_5_gram174_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x306263526052321065a721b575b4a5b3a653b253753265325021b73021306320321074ba70b4a354a5b360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721 box19941_5_gram174_run0_eq (box19941_5_gram174_run32_eq)

def box19941_5_gram174 : Tree 12 := .close 37 0x306263526052321065a721b575b4a5b3a653b253753265325021b73021306320321074ba70b4a354a5b360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721
private theorem box19941_5_gram174_checked : box19941_5_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram174_run (by decide +kernel)

private def box19941_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram173_right.bind (run row19941Orientation.signs 22 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b051b04181b0))).map Grid.toRows)
private def box19941_5_gram175_run0 : Option (Grid 12) := box19941_5_gram175_run0Rows.map Grid.ofRows
private theorem box19941_5_gram175_run0_eq : (box19941_5_gram173_right.bind (run row19941Orientation.signs 22 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b051b04181b0)) = box19941_5_gram175_run0 := by decide +kernel

private theorem box19941_5_gram175_run : box19941_5_gram173_right.bind (run row19941Orientation.signs 22 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b051b04181b0) = box19941_5_gram175_run0 :=
  box19941_5_gram175_run0_eq

def box19941_5_gram175 : Tree 12 := .close 22 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b051b04181b0
private theorem box19941_5_gram175_checked : box19941_5_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram175_run (by decide +kernel)

def box19941_5_gram173 : Tree 12 := .split 3 0x74bab721b253 1 11 (134169114948800) box19941_5_gram174 box19941_5_gram175
private theorem box19941_5_gram173_checked : box19941_5_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram172_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram173_run box19941_5_gram173_left_eq box19941_5_gram173_right_eq box19941_5_gram174_checked box19941_5_gram175_checked

private def box19941_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram172_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253))).map Grid.toRows)
private def box19941_5_gram176_run0 : Option (Grid 12) := box19941_5_gram176_run0Rows.map Grid.ofRows
private theorem box19941_5_gram176_run0_eq : (box19941_5_gram172_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253)) = box19941_5_gram176_run0 := by decide +kernel

private theorem box19941_5_gram176_run : box19941_5_gram172_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253) = box19941_5_gram176_run0 :=
  box19941_5_gram176_run0_eq

def box19941_5_gram176 : Tree 12 := .close 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253
private theorem box19941_5_gram176_checked : box19941_5_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram172_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram176_run (by decide +kernel)

def box19941_5_gram172 : Tree 12 := .split 0 0x0 3 11 (-48826390821190) box19941_5_gram173 box19941_5_gram176
private theorem box19941_5_gram172_checked : box19941_5_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram170_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram172_run box19941_5_gram172_left_eq box19941_5_gram172_right_eq box19941_5_gram173_checked box19941_5_gram176_checked

def box19941_5_gram170 : Tree 12 := .split 1 0xb051 4 11 (63442039038289) box19941_5_gram171 box19941_5_gram172
private theorem box19941_5_gram170_checked : box19941_5_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram170_run box19941_5_gram170_left_eq box19941_5_gram170_right_eq box19941_5_gram171_checked box19941_5_gram172_checked

private def box19941_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram169_right.bind (run row19941Orientation.signs 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731))).map Grid.toRows)
private def box19941_5_gram177_run0 : Option (Grid 12) := box19941_5_gram177_run0Rows.map Grid.ofRows
private theorem box19941_5_gram177_run0_eq : (box19941_5_gram169_right.bind (run row19941Orientation.signs 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731)) = box19941_5_gram177_run0 := by decide +kernel

private theorem box19941_5_gram177_run : box19941_5_gram169_right.bind (run row19941Orientation.signs 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731) = box19941_5_gram177_run0 :=
  box19941_5_gram177_run0_eq

private def box19941_5_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram177_run0 0 0 3 11 (-46893036829370) false).map Grid.toRows)
private def box19941_5_gram177_left : Option (Grid 12) := box19941_5_gram177_leftRows.map Grid.ofRows
private theorem box19941_5_gram177_left_eq : splitChild? row19941Orientation.signs box19941_5_gram177_run0 0 0 3 11 (-46893036829370) false = box19941_5_gram177_left := by decide +kernel

private def box19941_5_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram177_run0 0 0 3 11 (-46893036829370) true).map Grid.toRows)
private def box19941_5_gram177_right : Option (Grid 12) := box19941_5_gram177_rightRows.map Grid.ofRows
private theorem box19941_5_gram177_right_eq : splitChild? row19941Orientation.signs box19941_5_gram177_run0 0 0 3 11 (-46893036829370) true = box19941_5_gram177_right := by decide +kernel

private def box19941_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram177_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram178_run0 : Option (Grid 12) := box19941_5_gram178_run0Rows.map Grid.ofRows
private theorem box19941_5_gram178_run0_eq : (box19941_5_gram177_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram178_run0 := by decide +kernel

private theorem box19941_5_gram178_run : box19941_5_gram177_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram178_run0 :=
  box19941_5_gram178_run0_eq

def box19941_5_gram178 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram178_checked : box19941_5_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram177_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram178_run (by decide +kernel)

private def box19941_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram177_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351))).map Grid.toRows)
private def box19941_5_gram179_run0 : Option (Grid 12) := box19941_5_gram179_run0Rows.map Grid.ofRows
private theorem box19941_5_gram179_run0_eq : (box19941_5_gram177_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351)) = box19941_5_gram179_run0 := by decide +kernel

private theorem box19941_5_gram179_run : box19941_5_gram177_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351) = box19941_5_gram179_run0 :=
  box19941_5_gram179_run0_eq

def box19941_5_gram179 : Tree 12 := .close 8 0x5362635265a775a4a5b354b3a653a351
private theorem box19941_5_gram179_checked : box19941_5_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram177_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram179_run (by decide +kernel)

def box19941_5_gram177 : Tree 12 := .split 18 0x74baa5b3a351b730a5b3b0817081a34181b043b5a5b4a1b454b1b451b351b051b041b731 3 11 (-46893036829370) box19941_5_gram178 box19941_5_gram179
private theorem box19941_5_gram177_checked : box19941_5_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram177_run box19941_5_gram177_left_eq box19941_5_gram177_right_eq box19941_5_gram178_checked box19941_5_gram179_checked

def box19941_5_gram169 : Tree 12 := .split 2 0xb083b253 1 11 (157744806918971) box19941_5_gram170 box19941_5_gram177
private theorem box19941_5_gram169_checked : box19941_5_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram169_run box19941_5_gram169_left_eq box19941_5_gram169_right_eq box19941_5_gram170_checked box19941_5_gram177_checked

def box19941_5_gram155 : Tree 12 := .split 0 0x0 3 11 (-81362126544432) box19941_5_gram156 box19941_5_gram169
private theorem box19941_5_gram155_checked : box19941_5_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram155_run box19941_5_gram155_left_eq box19941_5_gram155_right_eq box19941_5_gram156_checked box19941_5_gram169_checked

private theorem box19941_5_gram180_run : box19941_5_gram154_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram154_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram154_right

private def box19941_5_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram154_right 0 0 3 11 (-81362126544432) false).map Grid.toRows)
private def box19941_5_gram180_left : Option (Grid 12) := box19941_5_gram180_leftRows.map Grid.ofRows
private theorem box19941_5_gram180_left_eq : splitChild? row19941Orientation.signs box19941_5_gram154_right 0 0 3 11 (-81362126544432) false = box19941_5_gram180_left := by decide +kernel

private def box19941_5_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram154_right 0 0 3 11 (-81362126544432) true).map Grid.toRows)
private def box19941_5_gram180_right : Option (Grid 12) := box19941_5_gram180_rightRows.map Grid.ofRows
private theorem box19941_5_gram180_right_eq : splitChild? row19941Orientation.signs box19941_5_gram154_right 0 0 3 11 (-81362126544432) true = box19941_5_gram180_right := by decide +kernel

private def box19941_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram180_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731))).map Grid.toRows)
private def box19941_5_gram181_run0 : Option (Grid 12) := box19941_5_gram181_run0Rows.map Grid.ofRows
private theorem box19941_5_gram181_run0_eq : (box19941_5_gram180_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731)) = box19941_5_gram181_run0 := by decide +kernel

private theorem box19941_5_gram181_run : box19941_5_gram180_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731) = box19941_5_gram181_run0 :=
  box19941_5_gram181_run0_eq

private def box19941_5_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram181_run0 0 0 4 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram181_left : Option (Grid 12) := box19941_5_gram181_leftRows.map Grid.ofRows
private theorem box19941_5_gram181_left_eq : splitChild? row19941Orientation.signs box19941_5_gram181_run0 0 0 4 11 (157744806918971) false = box19941_5_gram181_left := by decide +kernel

private def box19941_5_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram181_run0 0 0 4 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram181_right : Option (Grid 12) := box19941_5_gram181_rightRows.map Grid.ofRows
private theorem box19941_5_gram181_right_eq : splitChild? row19941Orientation.signs box19941_5_gram181_run0 0 0 4 11 (157744806918971) true = box19941_5_gram181_right := by decide +kernel

private theorem box19941_5_gram182_run : box19941_5_gram181_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram181_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram181_left

private def box19941_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram181_left 0 0 1 11 (146621135354302) false).map Grid.toRows)
private def box19941_5_gram182_left : Option (Grid 12) := box19941_5_gram182_leftRows.map Grid.ofRows
private theorem box19941_5_gram182_left_eq : splitChild? row19941Orientation.signs box19941_5_gram181_left 0 0 1 11 (146621135354302) false = box19941_5_gram182_left := by decide +kernel

private def box19941_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram181_left 0 0 1 11 (146621135354302) true).map Grid.toRows)
private def box19941_5_gram182_right : Option (Grid 12) := box19941_5_gram182_rightRows.map Grid.ofRows
private theorem box19941_5_gram182_right_eq : splitChild? row19941Orientation.signs box19941_5_gram181_left 0 0 1 11 (146621135354302) true = box19941_5_gram182_right := by decide +kernel

private def box19941_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram182_left.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741))).map Grid.toRows)
private def box19941_5_gram183_run0 : Option (Grid 12) := box19941_5_gram183_run0Rows.map Grid.ofRows
private theorem box19941_5_gram183_run0_eq : (box19941_5_gram182_left.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741)) = box19941_5_gram183_run0 := by decide +kernel

private def box19941_5_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram183_run0.bind (run row19941Orientation.signs 4 0x9261213061203210))).map Grid.toRows)
private def box19941_5_gram183_run32 : Option (Grid 12) := box19941_5_gram183_run32Rows.map Grid.ofRows
private theorem box19941_5_gram183_run32_eq : (box19941_5_gram183_run0.bind (run row19941Orientation.signs 4 0x9261213061203210)) = box19941_5_gram183_run32 := by decide +kernel

private theorem box19941_5_gram183_run : box19941_5_gram182_left.bind (run row19941Orientation.signs 36 0x926121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741) = box19941_5_gram183_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x926121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741 box19941_5_gram183_run0_eq (box19941_5_gram183_run32_eq)

def box19941_5_gram183 : Tree 12 := .close 36 0x926121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174bab6a76194917464a797b4b7a491a4b974a974a674a174b74174bab051b741
private theorem box19941_5_gram183_checked : box19941_5_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram182_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram183_run (by decide +kernel)

private def box19941_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram182_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_5_gram184_run0 : Option (Grid 12) := box19941_5_gram184_run0Rows.map Grid.ofRows
private theorem box19941_5_gram184_run0_eq : (box19941_5_gram182_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_5_gram184_run0 := by decide +kernel

private theorem box19941_5_gram184_run : box19941_5_gram182_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_5_gram184_run0 :=
  box19941_5_gram184_run0_eq

def box19941_5_gram184 : Tree 12 := .close 1 0xb031
private theorem box19941_5_gram184_checked : box19941_5_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram184_run (by decide +kernel)

def box19941_5_gram182 : Tree 12 := .split 0 0x0 1 11 (146621135354302) box19941_5_gram183 box19941_5_gram184
private theorem box19941_5_gram182_checked : box19941_5_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram182_run box19941_5_gram182_left_eq box19941_5_gram182_right_eq box19941_5_gram183_checked box19941_5_gram184_checked

private def box19941_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram181_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_5_gram185_run0 : Option (Grid 12) := box19941_5_gram185_run0Rows.map Grid.ofRows
private theorem box19941_5_gram185_run0_eq : (box19941_5_gram181_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0)) = box19941_5_gram185_run0 := by decide +kernel

private theorem box19941_5_gram185_run : box19941_5_gram181_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0) = box19941_5_gram185_run0 :=
  box19941_5_gram185_run0_eq

def box19941_5_gram185 : Tree 12 := .close 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0
private theorem box19941_5_gram185_checked : box19941_5_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram181_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram185_run (by decide +kernel)

def box19941_5_gram181 : Tree 12 := .split 4 0xb05174ba81b3b731 4 11 (157744806918971) box19941_5_gram182 box19941_5_gram185
private theorem box19941_5_gram181_checked : box19941_5_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram180_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram181_run box19941_5_gram181_left_eq box19941_5_gram181_right_eq box19941_5_gram182_checked box19941_5_gram185_checked

private def box19941_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram180_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_5_gram186_run0 : Option (Grid 12) := box19941_5_gram186_run0Rows.map Grid.ofRows
private theorem box19941_5_gram186_run0_eq : (box19941_5_gram180_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_5_gram186_run0 := by decide +kernel

private theorem box19941_5_gram186_run : box19941_5_gram180_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_5_gram186_run0 :=
  box19941_5_gram186_run0_eq

private def box19941_5_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram186_run0 0 0 1 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram186_left : Option (Grid 12) := box19941_5_gram186_leftRows.map Grid.ofRows
private theorem box19941_5_gram186_left_eq : splitChild? row19941Orientation.signs box19941_5_gram186_run0 0 0 1 11 (157744806918971) false = box19941_5_gram186_left := by decide +kernel

private def box19941_5_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram186_run0 0 0 1 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram186_right : Option (Grid 12) := box19941_5_gram186_rightRows.map Grid.ofRows
private theorem box19941_5_gram186_right_eq : splitChild? row19941Orientation.signs box19941_5_gram186_run0 0 0 1 11 (157744806918971) true = box19941_5_gram186_right := by decide +kernel

private def box19941_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram186_left.bind (run row19941Orientation.signs 12 0x74bab74174bab74174bab74174bab74181b074bab051b721))).map Grid.toRows)
private def box19941_5_gram187_run0 : Option (Grid 12) := box19941_5_gram187_run0Rows.map Grid.ofRows
private theorem box19941_5_gram187_run0_eq : (box19941_5_gram186_left.bind (run row19941Orientation.signs 12 0x74bab74174bab74174bab74174bab74181b074bab051b721)) = box19941_5_gram187_run0 := by decide +kernel

private theorem box19941_5_gram187_run : box19941_5_gram186_left.bind (run row19941Orientation.signs 12 0x74bab74174bab74174bab74174bab74181b074bab051b721) = box19941_5_gram187_run0 :=
  box19941_5_gram187_run0_eq

private def box19941_5_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram187_run0 0 0 4 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram187_left : Option (Grid 12) := box19941_5_gram187_leftRows.map Grid.ofRows
private theorem box19941_5_gram187_left_eq : splitChild? row19941Orientation.signs box19941_5_gram187_run0 0 0 4 11 (157744806918971) false = box19941_5_gram187_left := by decide +kernel

private def box19941_5_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram187_run0 0 0 4 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram187_right : Option (Grid 12) := box19941_5_gram187_rightRows.map Grid.ofRows
private theorem box19941_5_gram187_right_eq : splitChild? row19941Orientation.signs box19941_5_gram187_run0 0 0 4 11 (157744806918971) true = box19941_5_gram187_right := by decide +kernel

private def box19941_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram187_left.bind (run row19941Orientation.signs 27 0x9074706363b290b260b26391927190419731903174bab6a7b7a4b974b674a6749174978393b2b74174ba64a7b97487b3b74174bab741))).map Grid.toRows)
private def box19941_5_gram188_run0 : Option (Grid 12) := box19941_5_gram188_run0Rows.map Grid.ofRows
private theorem box19941_5_gram188_run0_eq : (box19941_5_gram187_left.bind (run row19941Orientation.signs 27 0x9074706363b290b260b26391927190419731903174bab6a7b7a4b974b674a6749174978393b2b74174ba64a7b97487b3b74174bab741)) = box19941_5_gram188_run0 := by decide +kernel

private theorem box19941_5_gram188_run : box19941_5_gram187_left.bind (run row19941Orientation.signs 27 0x9074706363b290b260b26391927190419731903174bab6a7b7a4b974b674a6749174978393b2b74174ba64a7b97487b3b74174bab741) = box19941_5_gram188_run0 :=
  box19941_5_gram188_run0_eq

def box19941_5_gram188 : Tree 12 := .close 27 0x9074706363b290b260b26391927190419731903174bab6a7b7a4b974b674a6749174978393b2b74174ba64a7b97487b3b74174bab741
private theorem box19941_5_gram188_checked : box19941_5_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram187_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram188_run (by decide +kernel)

private def box19941_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram187_right.bind (run row19941Orientation.signs 16 0xb198b1949184b9749174978393b2b741874174bab7a4b97492b3b74184b0b940))).map Grid.toRows)
private def box19941_5_gram189_run0 : Option (Grid 12) := box19941_5_gram189_run0Rows.map Grid.ofRows
private theorem box19941_5_gram189_run0_eq : (box19941_5_gram187_right.bind (run row19941Orientation.signs 16 0xb198b1949184b9749174978393b2b741874174bab7a4b97492b3b74184b0b940)) = box19941_5_gram189_run0 := by decide +kernel

private theorem box19941_5_gram189_run : box19941_5_gram187_right.bind (run row19941Orientation.signs 16 0xb198b1949184b9749174978393b2b741874174bab7a4b97492b3b74184b0b940) = box19941_5_gram189_run0 :=
  box19941_5_gram189_run0_eq

def box19941_5_gram189 : Tree 12 := .close 16 0xb198b1949184b9749174978393b2b741874174bab7a4b97492b3b74184b0b940
private theorem box19941_5_gram189_checked : box19941_5_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram187_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram189_run (by decide +kernel)

def box19941_5_gram187 : Tree 12 := .split 12 0x74bab74174bab74174bab74174bab74181b074bab051b721 4 11 (157744806918971) box19941_5_gram188 box19941_5_gram189
private theorem box19941_5_gram187_checked : box19941_5_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram186_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram187_run box19941_5_gram187_left_eq box19941_5_gram187_right_eq box19941_5_gram188_checked box19941_5_gram189_checked

private def box19941_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram186_right.bind (run row19941Orientation.signs 18 0xb73074bab08170818731b73081b2b0817081821081b2821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_5_gram190_run0 : Option (Grid 12) := box19941_5_gram190_run0Rows.map Grid.ofRows
private theorem box19941_5_gram190_run0_eq : (box19941_5_gram186_right.bind (run row19941Orientation.signs 18 0xb73074bab08170818731b73081b2b0817081821081b2821082b381b3b253b351b051b731)) = box19941_5_gram190_run0 := by decide +kernel

private theorem box19941_5_gram190_run : box19941_5_gram186_right.bind (run row19941Orientation.signs 18 0xb73074bab08170818731b73081b2b0817081821081b2821082b381b3b253b351b051b731) = box19941_5_gram190_run0 :=
  box19941_5_gram190_run0_eq

private def box19941_5_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram190_run0 0 0 4 11 (157744806918971) false).map Grid.toRows)
private def box19941_5_gram190_left : Option (Grid 12) := box19941_5_gram190_leftRows.map Grid.ofRows
private theorem box19941_5_gram190_left_eq : splitChild? row19941Orientation.signs box19941_5_gram190_run0 0 0 4 11 (157744806918971) false = box19941_5_gram190_left := by decide +kernel

private def box19941_5_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram190_run0 0 0 4 11 (157744806918971) true).map Grid.toRows)
private def box19941_5_gram190_right : Option (Grid 12) := box19941_5_gram190_rightRows.map Grid.ofRows
private theorem box19941_5_gram190_right_eq : splitChild? row19941Orientation.signs box19941_5_gram190_run0 0 0 4 11 (157744806918971) true = box19941_5_gram190_right := by decide +kernel

private def box19941_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram190_left.bind (run row19941Orientation.signs 5 0xb253b3414351a5b454b1))).map Grid.toRows)
private def box19941_5_gram191_run0 : Option (Grid 12) := box19941_5_gram191_run0Rows.map Grid.ofRows
private theorem box19941_5_gram191_run0_eq : (box19941_5_gram190_left.bind (run row19941Orientation.signs 5 0xb253b3414351a5b454b1)) = box19941_5_gram191_run0 := by decide +kernel

private theorem box19941_5_gram191_run : box19941_5_gram190_left.bind (run row19941Orientation.signs 5 0xb253b3414351a5b454b1) = box19941_5_gram191_run0 :=
  box19941_5_gram191_run0_eq

private def box19941_5_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram191_run0 0 0 3 11 (-42250084476983) false).map Grid.toRows)
private def box19941_5_gram191_left : Option (Grid 12) := box19941_5_gram191_leftRows.map Grid.ofRows
private theorem box19941_5_gram191_left_eq : splitChild? row19941Orientation.signs box19941_5_gram191_run0 0 0 3 11 (-42250084476983) false = box19941_5_gram191_left := by decide +kernel

private def box19941_5_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram191_run0 0 0 3 11 (-42250084476983) true).map Grid.toRows)
private def box19941_5_gram191_right : Option (Grid 12) := box19941_5_gram191_rightRows.map Grid.ofRows
private theorem box19941_5_gram191_right_eq : splitChild? row19941Orientation.signs box19941_5_gram191_run0 0 0 3 11 (-42250084476983) true = box19941_5_gram191_right := by decide +kernel

private def box19941_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram191_left.bind (run row19941Orientation.signs 14 0x63ba63b8b6a7a653b63265326381b671b731a3b781b3b253b132b731))).map Grid.toRows)
private def box19941_5_gram192_run0 : Option (Grid 12) := box19941_5_gram192_run0Rows.map Grid.ofRows
private theorem box19941_5_gram192_run0_eq : (box19941_5_gram191_left.bind (run row19941Orientation.signs 14 0x63ba63b8b6a7a653b63265326381b671b731a3b781b3b253b132b731)) = box19941_5_gram192_run0 := by decide +kernel

private theorem box19941_5_gram192_run : box19941_5_gram191_left.bind (run row19941Orientation.signs 14 0x63ba63b8b6a7a653b63265326381b671b731a3b781b3b253b132b731) = box19941_5_gram192_run0 :=
  box19941_5_gram192_run0_eq

def box19941_5_gram192 : Tree 12 := .close 14 0x63ba63b8b6a7a653b63265326381b671b731a3b781b3b253b132b731
private theorem box19941_5_gram192_checked : box19941_5_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram191_left = true :=
  Tree.checkToFrom_close_eq box19941_5_gram192_run (by decide +kernel)

private def box19941_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram191_right.bind (run row19941Orientation.signs 11 0x206363b260b2b682867187b382b3b683b083b253b730))).map Grid.toRows)
private def box19941_5_gram193_run0 : Option (Grid 12) := box19941_5_gram193_run0Rows.map Grid.ofRows
private theorem box19941_5_gram193_run0_eq : (box19941_5_gram191_right.bind (run row19941Orientation.signs 11 0x206363b260b2b682867187b382b3b683b083b253b730)) = box19941_5_gram193_run0 := by decide +kernel

private theorem box19941_5_gram193_run : box19941_5_gram191_right.bind (run row19941Orientation.signs 11 0x206363b260b2b682867187b382b3b683b083b253b730) = box19941_5_gram193_run0 :=
  box19941_5_gram193_run0_eq

def box19941_5_gram193 : Tree 12 := .close 11 0x206363b260b2b682867187b382b3b683b083b253b730
private theorem box19941_5_gram193_checked : box19941_5_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram191_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram193_run (by decide +kernel)

def box19941_5_gram191 : Tree 12 := .split 5 0xb253b3414351a5b454b1 3 11 (-42250084476983) box19941_5_gram192 box19941_5_gram193
private theorem box19941_5_gram191_checked : box19941_5_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram190_left = true :=
  Tree.checkToFrom_split_eq box19941_5_gram191_run box19941_5_gram191_left_eq box19941_5_gram191_right_eq box19941_5_gram192_checked box19941_5_gram193_checked

private def box19941_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram190_right.bind (run row19941Orientation.signs 19 0xb798b7a4b9747481874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0))).map Grid.toRows)
private def box19941_5_gram194_run0 : Option (Grid 12) := box19941_5_gram194_run0Rows.map Grid.ofRows
private theorem box19941_5_gram194_run0_eq : (box19941_5_gram190_right.bind (run row19941Orientation.signs 19 0xb798b7a4b9747481874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0)) = box19941_5_gram194_run0 := by decide +kernel

private theorem box19941_5_gram194_run : box19941_5_gram190_right.bind (run row19941Orientation.signs 19 0xb798b7a4b9747481874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0) = box19941_5_gram194_run0 :=
  box19941_5_gram194_run0_eq

def box19941_5_gram194 : Tree 12 := .close 19 0xb798b7a4b9747481874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0
private theorem box19941_5_gram194_checked : box19941_5_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram190_right = true :=
  Tree.checkToFrom_close_eq box19941_5_gram194_run (by decide +kernel)

def box19941_5_gram190 : Tree 12 := .split 18 0xb73074bab08170818731b73081b2b0817081821081b2821082b381b3b253b351b051b731 4 11 (157744806918971) box19941_5_gram191 box19941_5_gram194
private theorem box19941_5_gram190_checked : box19941_5_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram186_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram190_run box19941_5_gram190_left_eq box19941_5_gram190_right_eq box19941_5_gram191_checked box19941_5_gram194_checked

def box19941_5_gram186 : Tree 12 := .split 2 0xb083b253 1 11 (157744806918971) box19941_5_gram187 box19941_5_gram190
private theorem box19941_5_gram186_checked : box19941_5_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram180_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram186_run box19941_5_gram186_left_eq box19941_5_gram186_right_eq box19941_5_gram187_checked box19941_5_gram190_checked

def box19941_5_gram180 : Tree 12 := .split 0 0x0 3 11 (-81362126544432) box19941_5_gram181 box19941_5_gram186
private theorem box19941_5_gram180_checked : box19941_5_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram154_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram180_run box19941_5_gram180_left_eq box19941_5_gram180_right_eq box19941_5_gram181_checked box19941_5_gram186_checked

def box19941_5_gram154 : Tree 12 := .split 19 0x6532632072536052502182302130321021533210213032102153213032102153b35121303210 4 11 (110593422978630) box19941_5_gram155 box19941_5_gram180
theorem box19941_5_gram154_checked : box19941_5_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_5_gram154_run box19941_5_gram154_left_eq box19941_5_gram154_right_eq box19941_5_gram155_checked box19941_5_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
