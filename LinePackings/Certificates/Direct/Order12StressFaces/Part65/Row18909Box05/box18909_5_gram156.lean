module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_5_gram156_run : box18909_5_gram128_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram128_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram128_right

private def box18909_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram128_right 0 0 5 9 (92181634401681) false).map Grid.toRows)
private def box18909_5_gram156_left : Option (Grid 12) := box18909_5_gram156_leftRows.map Grid.ofRows
private theorem box18909_5_gram156_left_eq : splitChild? row18909Orientation.signs box18909_5_gram128_right 0 0 5 9 (92181634401681) false = box18909_5_gram156_left := by decide +kernel

private def box18909_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram128_right 0 0 5 9 (92181634401681) true).map Grid.toRows)
private def box18909_5_gram156_right : Option (Grid 12) := box18909_5_gram156_rightRows.map Grid.ofRows
private theorem box18909_5_gram156_right_eq : splitChild? row18909Orientation.signs box18909_5_gram128_right 0 0 5 9 (92181634401681) true = box18909_5_gram156_right := by decide +kernel

private theorem box18909_5_gram157_run : box18909_5_gram156_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram156_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram156_left

private def box18909_5_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram156_left 0 0 1 9 (50091510373168) false).map Grid.toRows)
private def box18909_5_gram157_left : Option (Grid 12) := box18909_5_gram157_leftRows.map Grid.ofRows
private theorem box18909_5_gram157_left_eq : splitChild? row18909Orientation.signs box18909_5_gram156_left 0 0 1 9 (50091510373168) false = box18909_5_gram157_left := by decide +kernel

private def box18909_5_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram156_left 0 0 1 9 (50091510373168) true).map Grid.toRows)
private def box18909_5_gram157_right : Option (Grid 12) := box18909_5_gram157_rightRows.map Grid.ofRows
private theorem box18909_5_gram157_right_eq : splitChild? row18909Orientation.signs box18909_5_gram156_left 0 0 1 9 (50091510373168) true = box18909_5_gram157_right := by decide +kernel

private def box18909_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram157_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251))).map Grid.toRows)
private def box18909_5_gram158_run0 : Option (Grid 12) := box18909_5_gram158_run0Rows.map Grid.ofRows
private theorem box18909_5_gram158_run0_eq : (box18909_5_gram157_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251)) = box18909_5_gram158_run0 := by decide +kernel

private theorem box18909_5_gram158_run : box18909_5_gram157_left.bind (run row18909Orientation.signs 7 0x9152925192312130321021939251) = box18909_5_gram158_run0 :=
  box18909_5_gram158_run0_eq

def box18909_5_gram158 : Tree 12 := .close 7 0x9152925192312130321021939251
private theorem box18909_5_gram158_checked : box18909_5_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram157_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram158_run (by decide +kernel)

private def box18909_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram157_right.bind (run row18909Orientation.signs 20 0x21539051213032102153213032102153213032102153213032102153213032104395215354915391))).map Grid.toRows)
private def box18909_5_gram159_run0 : Option (Grid 12) := box18909_5_gram159_run0Rows.map Grid.ofRows
private theorem box18909_5_gram159_run0_eq : (box18909_5_gram157_right.bind (run row18909Orientation.signs 20 0x21539051213032102153213032102153213032102153213032102153213032104395215354915391)) = box18909_5_gram159_run0 := by decide +kernel

private theorem box18909_5_gram159_run : box18909_5_gram157_right.bind (run row18909Orientation.signs 20 0x21539051213032102153213032102153213032102153213032102153213032104395215354915391) = box18909_5_gram159_run0 :=
  box18909_5_gram159_run0_eq

private def box18909_5_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram159_run0 0 0 3 9 (-42361172280489) false).map Grid.toRows)
private def box18909_5_gram159_left : Option (Grid 12) := box18909_5_gram159_leftRows.map Grid.ofRows
private theorem box18909_5_gram159_left_eq : splitChild? row18909Orientation.signs box18909_5_gram159_run0 0 0 3 9 (-42361172280489) false = box18909_5_gram159_left := by decide +kernel

private def box18909_5_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram159_run0 0 0 3 9 (-42361172280489) true).map Grid.toRows)
private def box18909_5_gram159_right : Option (Grid 12) := box18909_5_gram159_rightRows.map Grid.ofRows
private theorem box18909_5_gram159_right_eq : splitChild? row18909Orientation.signs box18909_5_gram159_run0 0 0 3 9 (-42361172280489) true = box18909_5_gram159_right := by decide +kernel

private def box18909_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram159_left.bind (run row18909Orientation.signs 3 0x439190313210))).map Grid.toRows)
private def box18909_5_gram160_run0 : Option (Grid 12) := box18909_5_gram160_run0Rows.map Grid.ofRows
private theorem box18909_5_gram160_run0_eq : (box18909_5_gram159_left.bind (run row18909Orientation.signs 3 0x439190313210)) = box18909_5_gram160_run0 := by decide +kernel

private theorem box18909_5_gram160_run : box18909_5_gram159_left.bind (run row18909Orientation.signs 3 0x439190313210) = box18909_5_gram160_run0 :=
  box18909_5_gram160_run0_eq

private def box18909_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram160_run0 0 0 5 9 (73863735497860) false).map Grid.toRows)
private def box18909_5_gram160_left : Option (Grid 12) := box18909_5_gram160_leftRows.map Grid.ofRows
private theorem box18909_5_gram160_left_eq : splitChild? row18909Orientation.signs box18909_5_gram160_run0 0 0 5 9 (73863735497860) false = box18909_5_gram160_left := by decide +kernel

private def box18909_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram160_run0 0 0 5 9 (73863735497860) true).map Grid.toRows)
private def box18909_5_gram160_right : Option (Grid 12) := box18909_5_gram160_rightRows.map Grid.ofRows
private theorem box18909_5_gram160_right_eq : splitChild? row18909Orientation.signs box18909_5_gram160_run0 0 0 5 9 (73863735497860) true = box18909_5_gram160_right := by decide +kernel

private def box18909_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram160_left.bind (run row18909Orientation.signs 24 0x219661956194645392536392615265326391213032102196619465936493619392536392639021303210925321535391))).map Grid.toRows)
private def box18909_5_gram161_run0 : Option (Grid 12) := box18909_5_gram161_run0Rows.map Grid.ofRows
private theorem box18909_5_gram161_run0_eq : (box18909_5_gram160_left.bind (run row18909Orientation.signs 24 0x219661956194645392536392615265326391213032102196619465936493619392536392639021303210925321535391)) = box18909_5_gram161_run0 := by decide +kernel

private theorem box18909_5_gram161_run : box18909_5_gram160_left.bind (run row18909Orientation.signs 24 0x219661956194645392536392615265326391213032102196619465936493619392536392639021303210925321535391) = box18909_5_gram161_run0 :=
  box18909_5_gram161_run0_eq

def box18909_5_gram161 : Tree 12 := .close 24 0x219661956194645392536392615265326391213032102196619465936493619392536392639021303210925321535391
private theorem box18909_5_gram161_checked : box18909_5_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram160_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram161_run (by decide +kernel)

private def box18909_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram160_right.bind (run row18909Orientation.signs 27 0x906290426042643260326391934192413241423140314321213032104296219661946493619392536392639021303210219392535391))).map Grid.toRows)
private def box18909_5_gram162_run0 : Option (Grid 12) := box18909_5_gram162_run0Rows.map Grid.ofRows
private theorem box18909_5_gram162_run0_eq : (box18909_5_gram160_right.bind (run row18909Orientation.signs 27 0x906290426042643260326391934192413241423140314321213032104296219661946493619392536392639021303210219392535391)) = box18909_5_gram162_run0 := by decide +kernel

private theorem box18909_5_gram162_run : box18909_5_gram160_right.bind (run row18909Orientation.signs 27 0x906290426042643260326391934192413241423140314321213032104296219661946493619392536392639021303210219392535391) = box18909_5_gram162_run0 :=
  box18909_5_gram162_run0_eq

def box18909_5_gram162 : Tree 12 := .close 27 0x906290426042643260326391934192413241423140314321213032104296219661946493619392536392639021303210219392535391
private theorem box18909_5_gram162_checked : box18909_5_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram160_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram162_run (by decide +kernel)

def box18909_5_gram160 : Tree 12 := .split 3 0x439190313210 5 9 (73863735497860) box18909_5_gram161 box18909_5_gram162
private theorem box18909_5_gram160_checked : box18909_5_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram159_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram160_run box18909_5_gram160_left_eq box18909_5_gram160_right_eq box18909_5_gram161_checked box18909_5_gram162_checked

private def box18909_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram159_right.bind (run row18909Orientation.signs 15 0x219661946493619392536392439192316390213032104395219392535391))).map Grid.toRows)
private def box18909_5_gram163_run0 : Option (Grid 12) := box18909_5_gram163_run0Rows.map Grid.ofRows
private theorem box18909_5_gram163_run0_eq : (box18909_5_gram159_right.bind (run row18909Orientation.signs 15 0x219661946493619392536392439192316390213032104395219392535391)) = box18909_5_gram163_run0 := by decide +kernel

private theorem box18909_5_gram163_run : box18909_5_gram159_right.bind (run row18909Orientation.signs 15 0x219661946493619392536392439192316390213032104395219392535391) = box18909_5_gram163_run0 :=
  box18909_5_gram163_run0_eq

def box18909_5_gram163 : Tree 12 := .close 15 0x219661946493619392536392439192316390213032104395219392535391
private theorem box18909_5_gram163_checked : box18909_5_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram159_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram163_run (by decide +kernel)

def box18909_5_gram159 : Tree 12 := .split 20 0x21539051213032102153213032102153213032102153213032102153213032104395215354915391 3 9 (-42361172280489) box18909_5_gram160 box18909_5_gram163
private theorem box18909_5_gram159_checked : box18909_5_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram157_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram159_run box18909_5_gram159_left_eq box18909_5_gram159_right_eq box18909_5_gram160_checked box18909_5_gram163_checked

def box18909_5_gram157 : Tree 12 := .split 0 0x0 1 9 (50091510373168) box18909_5_gram158 box18909_5_gram159
private theorem box18909_5_gram157_checked : box18909_5_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram156_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram157_run box18909_5_gram157_left_eq box18909_5_gram157_right_eq box18909_5_gram158_checked box18909_5_gram159_checked

private def box18909_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram156_right.bind (run row18909Orientation.signs 32 0x2196619461929132925192312130321064936193219363929132925192319321639021303210219391329251905190319321213032102193925391329251905192312130321021939253))).map Grid.toRows)
private def box18909_5_gram164_run0 : Option (Grid 12) := box18909_5_gram164_run0Rows.map Grid.ofRows
private theorem box18909_5_gram164_run0_eq : (box18909_5_gram156_right.bind (run row18909Orientation.signs 32 0x2196619461929132925192312130321064936193219363929132925192319321639021303210219391329251905190319321213032102193925391329251905192312130321021939253)) = box18909_5_gram164_run0 := by decide +kernel

private def box18909_5_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram164_run0.bind (run row18909Orientation.signs 5 0x21966194619291329251))).map Grid.toRows)
private def box18909_5_gram164_run32 : Option (Grid 12) := box18909_5_gram164_run32Rows.map Grid.ofRows
private theorem box18909_5_gram164_run32_eq : (box18909_5_gram164_run0.bind (run row18909Orientation.signs 5 0x21966194619291329251)) = box18909_5_gram164_run32 := by decide +kernel

private theorem box18909_5_gram164_run : box18909_5_gram156_right.bind (run row18909Orientation.signs 37 0x2196619461929132925192312130321064936193219363929132925192319321639021303210219391329251905190319321213032102193925391329251905192312130321021939253) = box18909_5_gram164_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x2196619461929132925192312130321064936193219363929132925192319321639021303210219391329251905190319321213032102193925391329251905192312130321021939253 box18909_5_gram164_run0_eq (box18909_5_gram164_run32_eq)

def box18909_5_gram164 : Tree 12 := .close 37 0x2196619461929132925192312130321064936193219363929132925192319321639021303210219391329251905190319321213032102193925391329251905192312130321021939253
private theorem box18909_5_gram164_checked : box18909_5_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram156_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram164_run (by decide +kernel)

def box18909_5_gram156 : Tree 12 := .split 0 0x0 5 9 (92181634401681) box18909_5_gram157 box18909_5_gram164
theorem box18909_5_gram156_checked : box18909_5_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram128_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram156_run box18909_5_gram156_left_eq box18909_5_gram156_right_eq box18909_5_gram157_checked box18909_5_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
