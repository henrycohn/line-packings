module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_6_gram160_run : box18909_6_gram130_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram130_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram130_right

private def box18909_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram130_right 0 0 5 9 (93349245035687) false).map Grid.toRows)
private def box18909_6_gram160_left : Option (Grid 12) := box18909_6_gram160_leftRows.map Grid.ofRows
private theorem box18909_6_gram160_left_eq : splitChild? row18909Orientation.signs box18909_6_gram130_right 0 0 5 9 (93349245035687) false = box18909_6_gram160_left := by decide +kernel

private def box18909_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram130_right 0 0 5 9 (93349245035687) true).map Grid.toRows)
private def box18909_6_gram160_right : Option (Grid 12) := box18909_6_gram160_rightRows.map Grid.ofRows
private theorem box18909_6_gram160_right_eq : splitChild? row18909Orientation.signs box18909_6_gram130_right 0 0 5 9 (93349245035687) true = box18909_6_gram160_right := by decide +kernel

private theorem box18909_6_gram161_run : box18909_6_gram160_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram160_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram160_left

private def box18909_6_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram160_left 0 0 1 9 (50914250039888) false).map Grid.toRows)
private def box18909_6_gram161_left : Option (Grid 12) := box18909_6_gram161_leftRows.map Grid.ofRows
private theorem box18909_6_gram161_left_eq : splitChild? row18909Orientation.signs box18909_6_gram160_left 0 0 1 9 (50914250039888) false = box18909_6_gram161_left := by decide +kernel

private def box18909_6_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram160_left 0 0 1 9 (50914250039888) true).map Grid.toRows)
private def box18909_6_gram161_right : Option (Grid 12) := box18909_6_gram161_rightRows.map Grid.ofRows
private theorem box18909_6_gram161_right_eq : splitChild? row18909Orientation.signs box18909_6_gram160_left 0 0 1 9 (50914250039888) true = box18909_6_gram161_right := by decide +kernel

private def box18909_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram161_left.bind (run row18909Orientation.signs 8 0x91529251923121303210219332919251))).map Grid.toRows)
private def box18909_6_gram162_run0 : Option (Grid 12) := box18909_6_gram162_run0Rows.map Grid.ofRows
private theorem box18909_6_gram162_run0_eq : (box18909_6_gram161_left.bind (run row18909Orientation.signs 8 0x91529251923121303210219332919251)) = box18909_6_gram162_run0 := by decide +kernel

private theorem box18909_6_gram162_run : box18909_6_gram161_left.bind (run row18909Orientation.signs 8 0x91529251923121303210219332919251) = box18909_6_gram162_run0 :=
  box18909_6_gram162_run0_eq

def box18909_6_gram162 : Tree 12 := .close 8 0x91529251923121303210219332919251
private theorem box18909_6_gram162_checked : box18909_6_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram161_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram162_run (by decide +kernel)

private def box18909_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram161_right.bind (run row18909Orientation.signs 4 0x4395549143919051))).map Grid.toRows)
private def box18909_6_gram163_run0 : Option (Grid 12) := box18909_6_gram163_run0Rows.map Grid.ofRows
private theorem box18909_6_gram163_run0_eq : (box18909_6_gram161_right.bind (run row18909Orientation.signs 4 0x4395549143919051)) = box18909_6_gram163_run0 := by decide +kernel

private theorem box18909_6_gram163_run : box18909_6_gram161_right.bind (run row18909Orientation.signs 4 0x4395549143919051) = box18909_6_gram163_run0 :=
  box18909_6_gram163_run0_eq

private def box18909_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram163_run0 0 0 3 9 (-43352836386112) false).map Grid.toRows)
private def box18909_6_gram163_left : Option (Grid 12) := box18909_6_gram163_leftRows.map Grid.ofRows
private theorem box18909_6_gram163_left_eq : splitChild? row18909Orientation.signs box18909_6_gram163_run0 0 0 3 9 (-43352836386112) false = box18909_6_gram163_left := by decide +kernel

private def box18909_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram163_run0 0 0 3 9 (-43352836386112) true).map Grid.toRows)
private def box18909_6_gram163_right : Option (Grid 12) := box18909_6_gram163_rightRows.map Grid.ofRows
private theorem box18909_6_gram163_right_eq : splitChild? row18909Orientation.signs box18909_6_gram163_run0 0 0 3 9 (-43352836386112) true = box18909_6_gram163_right := by decide +kernel

private def box18909_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram163_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_6_gram164_run0 : Option (Grid 12) := box18909_6_gram164_run0Rows.map Grid.ofRows
private theorem box18909_6_gram164_run0_eq : (box18909_6_gram163_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_6_gram164_run0 := by decide +kernel

private theorem box18909_6_gram164_run : box18909_6_gram163_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_6_gram164_run0 :=
  box18909_6_gram164_run0_eq

private def box18909_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram164_run0 0 0 5 9 (75364528846224) false).map Grid.toRows)
private def box18909_6_gram164_left : Option (Grid 12) := box18909_6_gram164_leftRows.map Grid.ofRows
private theorem box18909_6_gram164_left_eq : splitChild? row18909Orientation.signs box18909_6_gram164_run0 0 0 5 9 (75364528846224) false = box18909_6_gram164_left := by decide +kernel

private def box18909_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram164_run0 0 0 5 9 (75364528846224) true).map Grid.toRows)
private def box18909_6_gram164_right : Option (Grid 12) := box18909_6_gram164_rightRows.map Grid.ofRows
private theorem box18909_6_gram164_right_eq : splitChild? row18909Orientation.signs box18909_6_gram164_run0 0 0 5 9 (75364528846224) true = box18909_6_gram164_right := by decide +kernel

private def box18909_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram164_left.bind (run row18909Orientation.signs 31 0x9165619491626152653264324321213032104296219664939253639261526532639142313210619465936493215363926390213032109253215353919051))).map Grid.toRows)
private def box18909_6_gram165_run0 : Option (Grid 12) := box18909_6_gram165_run0Rows.map Grid.ofRows
private theorem box18909_6_gram165_run0_eq : (box18909_6_gram164_left.bind (run row18909Orientation.signs 31 0x9165619491626152653264324321213032104296219664939253639261526532639142313210619465936493215363926390213032109253215353919051)) = box18909_6_gram165_run0 := by decide +kernel

private theorem box18909_6_gram165_run : box18909_6_gram164_left.bind (run row18909Orientation.signs 31 0x9165619491626152653264324321213032104296219664939253639261526532639142313210619465936493215363926390213032109253215353919051) = box18909_6_gram165_run0 :=
  box18909_6_gram165_run0_eq

def box18909_6_gram165 : Tree 12 := .close 31 0x9165619491626152653264324321213032104296219664939253639261526532639142313210619465936493215363926390213032109253215353919051
private theorem box18909_6_gram165_checked : box18909_6_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram164_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram165_run (by decide +kernel)

private def box18909_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram164_right.bind (run row18909Orientation.signs 27 0x312021966194645392536392615265326391534143213210429661946593649321939253639242316390213032109253215353919051))).map Grid.toRows)
private def box18909_6_gram166_run0 : Option (Grid 12) := box18909_6_gram166_run0Rows.map Grid.ofRows
private theorem box18909_6_gram166_run0_eq : (box18909_6_gram164_right.bind (run row18909Orientation.signs 27 0x312021966194645392536392615265326391534143213210429661946593649321939253639242316390213032109253215353919051)) = box18909_6_gram166_run0 := by decide +kernel

private theorem box18909_6_gram166_run : box18909_6_gram164_right.bind (run row18909Orientation.signs 27 0x312021966194645392536392615265326391534143213210429661946593649321939253639242316390213032109253215353919051) = box18909_6_gram166_run0 :=
  box18909_6_gram166_run0_eq

def box18909_6_gram166 : Tree 12 := .close 27 0x312021966194645392536392615265326391534143213210429661946593649321939253639242316390213032109253215353919051
private theorem box18909_6_gram166_checked : box18909_6_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram164_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram166_run (by decide +kernel)

def box18909_6_gram164 : Tree 12 := .split 2 0x43919031 5 9 (75364528846224) box18909_6_gram165 box18909_6_gram166
private theorem box18909_6_gram164_checked : box18909_6_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram163_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram164_run box18909_6_gram164_left_eq box18909_6_gram164_right_eq box18909_6_gram165_checked box18909_6_gram166_checked

private def box18909_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram163_right.bind (run row18909Orientation.signs 14 0x42966493925363924391923142316390213032104395219392535391))).map Grid.toRows)
private def box18909_6_gram167_run0 : Option (Grid 12) := box18909_6_gram167_run0Rows.map Grid.ofRows
private theorem box18909_6_gram167_run0_eq : (box18909_6_gram163_right.bind (run row18909Orientation.signs 14 0x42966493925363924391923142316390213032104395219392535391)) = box18909_6_gram167_run0 := by decide +kernel

private theorem box18909_6_gram167_run : box18909_6_gram163_right.bind (run row18909Orientation.signs 14 0x42966493925363924391923142316390213032104395219392535391) = box18909_6_gram167_run0 :=
  box18909_6_gram167_run0_eq

def box18909_6_gram167 : Tree 12 := .close 14 0x42966493925363924391923142316390213032104395219392535391
private theorem box18909_6_gram167_checked : box18909_6_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram163_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram167_run (by decide +kernel)

def box18909_6_gram163 : Tree 12 := .split 4 0x4395549143919051 3 9 (-43352836386112) box18909_6_gram164 box18909_6_gram167
private theorem box18909_6_gram163_checked : box18909_6_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram161_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram163_run box18909_6_gram163_left_eq box18909_6_gram163_right_eq box18909_6_gram164_checked box18909_6_gram167_checked

def box18909_6_gram161 : Tree 12 := .split 0 0x0 1 9 (50914250039888) box18909_6_gram162 box18909_6_gram163
private theorem box18909_6_gram161_checked : box18909_6_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram160_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram161_run box18909_6_gram161_left_eq box18909_6_gram161_right_eq box18909_6_gram162_checked box18909_6_gram163_checked

private def box18909_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram160_right.bind (run row18909Orientation.signs 32 0x31202196619464936392439261926152913292519231423193212130321042964395659364932193639291325491925193216390213032102193605291329251905192319031502121303210219392539132905192312130321021939253))).map Grid.toRows)
private def box18909_6_gram168_run0 : Option (Grid 12) := box18909_6_gram168_run0Rows.map Grid.ofRows
private theorem box18909_6_gram168_run0_eq : (box18909_6_gram160_right.bind (run row18909Orientation.signs 32 0x31202196619464936392439261926152913292519231423193212130321042964395659364932193639291325491925193216390213032102193605291329251905192319031502121303210219392539132905192312130321021939253)) = box18909_6_gram168_run0 := by decide +kernel

private def box18909_6_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram168_run0.bind (run row18909Orientation.signs 15 0x312021966194649363924392619261529132925192314231932121303210))).map Grid.toRows)
private def box18909_6_gram168_run32 : Option (Grid 12) := box18909_6_gram168_run32Rows.map Grid.ofRows
private theorem box18909_6_gram168_run32_eq : (box18909_6_gram168_run0.bind (run row18909Orientation.signs 15 0x312021966194649363924392619261529132925192314231932121303210)) = box18909_6_gram168_run32 := by decide +kernel

private theorem box18909_6_gram168_run : box18909_6_gram160_right.bind (run row18909Orientation.signs 47 0x31202196619464936392439261926152913292519231423193212130321042964395659364932193639291325491925193216390213032102193605291329251905192319031502121303210219392539132905192312130321021939253) = box18909_6_gram168_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x31202196619464936392439261926152913292519231423193212130321042964395659364932193639291325491925193216390213032102193605291329251905192319031502121303210219392539132905192312130321021939253 box18909_6_gram168_run0_eq (box18909_6_gram168_run32_eq)

def box18909_6_gram168 : Tree 12 := .close 47 0x31202196619464936392439261926152913292519231423193212130321042964395659364932193639291325491925193216390213032102193605291329251905192319031502121303210219392539132905192312130321021939253
private theorem box18909_6_gram168_checked : box18909_6_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram160_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram168_run (by decide +kernel)

def box18909_6_gram160 : Tree 12 := .split 0 0x0 5 9 (93349245035687) box18909_6_gram161 box18909_6_gram168
theorem box18909_6_gram160_checked : box18909_6_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram130_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram160_run box18909_6_gram160_left_eq box18909_6_gram160_right_eq box18909_6_gram161_checked box18909_6_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
