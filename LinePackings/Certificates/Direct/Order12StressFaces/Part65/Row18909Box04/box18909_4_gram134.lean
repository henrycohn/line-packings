module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_4_gram134_run : box18909_4_gram114_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram114_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram114_right

private def box18909_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram114_right 0 0 5 9 (91034913658524) false).map Grid.toRows)
private def box18909_4_gram134_left : Option (Grid 12) := box18909_4_gram134_leftRows.map Grid.ofRows
private theorem box18909_4_gram134_left_eq : splitChild? row18909Orientation.signs box18909_4_gram114_right 0 0 5 9 (91034913658524) false = box18909_4_gram134_left := by decide +kernel

private def box18909_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram114_right 0 0 5 9 (91034913658524) true).map Grid.toRows)
private def box18909_4_gram134_right : Option (Grid 12) := box18909_4_gram134_rightRows.map Grid.ofRows
private theorem box18909_4_gram134_right_eq : splitChild? row18909Orientation.signs box18909_4_gram114_right 0 0 5 9 (91034913658524) true = box18909_4_gram134_right := by decide +kernel

private theorem box18909_4_gram135_run : box18909_4_gram134_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram134_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram134_left

private def box18909_4_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram134_left 0 0 1 9 (49267977706223) false).map Grid.toRows)
private def box18909_4_gram135_left : Option (Grid 12) := box18909_4_gram135_leftRows.map Grid.ofRows
private theorem box18909_4_gram135_left_eq : splitChild? row18909Orientation.signs box18909_4_gram134_left 0 0 1 9 (49267977706223) false = box18909_4_gram135_left := by decide +kernel

private def box18909_4_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram134_left 0 0 1 9 (49267977706223) true).map Grid.toRows)
private def box18909_4_gram135_right : Option (Grid 12) := box18909_4_gram135_rightRows.map Grid.ofRows
private theorem box18909_4_gram135_right_eq : splitChild? row18909Orientation.signs box18909_4_gram134_left 0 0 1 9 (49267977706223) true = box18909_4_gram135_right := by decide +kernel

private def box18909_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram135_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251))).map Grid.toRows)
private def box18909_4_gram136_run0 : Option (Grid 12) := box18909_4_gram136_run0Rows.map Grid.ofRows
private theorem box18909_4_gram136_run0_eq : (box18909_4_gram135_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251)) = box18909_4_gram136_run0 := by decide +kernel

private theorem box18909_4_gram136_run : box18909_4_gram135_left.bind (run row18909Orientation.signs 6 0x915292312130321021939251) = box18909_4_gram136_run0 :=
  box18909_4_gram136_run0_eq

def box18909_4_gram136 : Tree 12 := .close 6 0x915292312130321021939251
private theorem box18909_4_gram136_checked : box18909_4_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram135_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram136_run (by decide +kernel)

private def box18909_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram135_right.bind (run row18909Orientation.signs 8 0x21539051213032104395215354915391))).map Grid.toRows)
private def box18909_4_gram137_run0 : Option (Grid 12) := box18909_4_gram137_run0Rows.map Grid.ofRows
private theorem box18909_4_gram137_run0_eq : (box18909_4_gram135_right.bind (run row18909Orientation.signs 8 0x21539051213032104395215354915391)) = box18909_4_gram137_run0 := by decide +kernel

private theorem box18909_4_gram137_run : box18909_4_gram135_right.bind (run row18909Orientation.signs 8 0x21539051213032104395215354915391) = box18909_4_gram137_run0 :=
  box18909_4_gram137_run0_eq

private def box18909_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram137_run0 0 0 3 9 (-41371205271069) false).map Grid.toRows)
private def box18909_4_gram137_left : Option (Grid 12) := box18909_4_gram137_leftRows.map Grid.ofRows
private theorem box18909_4_gram137_left_eq : splitChild? row18909Orientation.signs box18909_4_gram137_run0 0 0 3 9 (-41371205271069) false = box18909_4_gram137_left := by decide +kernel

private def box18909_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram137_run0 0 0 3 9 (-41371205271069) true).map Grid.toRows)
private def box18909_4_gram137_right : Option (Grid 12) := box18909_4_gram137_rightRows.map Grid.ofRows
private theorem box18909_4_gram137_right_eq : splitChild? row18909Orientation.signs box18909_4_gram137_run0 0 0 3 9 (-41371205271069) true = box18909_4_gram137_right := by decide +kernel

private def box18909_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram137_left.bind (run row18909Orientation.signs 4 0x4391903121303210))).map Grid.toRows)
private def box18909_4_gram138_run0 : Option (Grid 12) := box18909_4_gram138_run0Rows.map Grid.ofRows
private theorem box18909_4_gram138_run0_eq : (box18909_4_gram137_left.bind (run row18909Orientation.signs 4 0x4391903121303210)) = box18909_4_gram138_run0 := by decide +kernel

private theorem box18909_4_gram138_run : box18909_4_gram137_left.bind (run row18909Orientation.signs 4 0x4391903121303210) = box18909_4_gram138_run0 :=
  box18909_4_gram138_run0_eq

private def box18909_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram138_run0 0 0 5 9 (72387465145694) false).map Grid.toRows)
private def box18909_4_gram138_left : Option (Grid 12) := box18909_4_gram138_leftRows.map Grid.ofRows
private theorem box18909_4_gram138_left_eq : splitChild? row18909Orientation.signs box18909_4_gram138_run0 0 0 5 9 (72387465145694) false = box18909_4_gram138_left := by decide +kernel

private def box18909_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram138_run0 0 0 5 9 (72387465145694) true).map Grid.toRows)
private def box18909_4_gram138_right : Option (Grid 12) := box18909_4_gram138_rightRows.map Grid.ofRows
private theorem box18909_4_gram138_right_eq : splitChild? row18909Orientation.signs box18909_4_gram138_run0 0 0 5 9 (72387465145694) true = box18909_4_gram138_right := by decide +kernel

private def box18909_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram138_left.bind (run row18909Orientation.signs 32 0x216565946194219454939253619291626152653264325432639153414231432121303210429621966194659364936193925363926390213032109253215354915391))).map Grid.toRows)
private def box18909_4_gram139_run0 : Option (Grid 12) := box18909_4_gram139_run0Rows.map Grid.ofRows
private theorem box18909_4_gram139_run0_eq : (box18909_4_gram138_left.bind (run row18909Orientation.signs 32 0x216565946194219454939253619291626152653264325432639153414231432121303210429621966194659364936193925363926390213032109253215354915391)) = box18909_4_gram139_run0 := by decide +kernel

private def box18909_4_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram139_run0.bind (run row18909Orientation.signs 1 0x2165))).map Grid.toRows)
private def box18909_4_gram139_run32 : Option (Grid 12) := box18909_4_gram139_run32Rows.map Grid.ofRows
private theorem box18909_4_gram139_run32_eq : (box18909_4_gram139_run0.bind (run row18909Orientation.signs 1 0x2165)) = box18909_4_gram139_run32 := by decide +kernel

private theorem box18909_4_gram139_run : box18909_4_gram138_left.bind (run row18909Orientation.signs 33 0x216565946194219454939253619291626152653264325432639153414231432121303210429621966194659364936193925363926390213032109253215354915391) = box18909_4_gram139_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x216565946194219454939253619291626152653264325432639153414231432121303210429621966194659364936193925363926390213032109253215354915391 box18909_4_gram139_run0_eq (box18909_4_gram139_run32_eq)

def box18909_4_gram139 : Tree 12 := .close 33 0x216565946194219454939253619291626152653264325432639153414231432121303210429621966194659364936193925363926390213032109253215354915391
private theorem box18909_4_gram139_checked : box18909_4_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram138_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram139_run (by decide +kernel)

private def box18909_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram138_right.bind (run row18909Orientation.signs 16 0x4321213032104296219661946493619392536392639021303210219392535391))).map Grid.toRows)
private def box18909_4_gram140_run0 : Option (Grid 12) := box18909_4_gram140_run0Rows.map Grid.ofRows
private theorem box18909_4_gram140_run0_eq : (box18909_4_gram138_right.bind (run row18909Orientation.signs 16 0x4321213032104296219661946493619392536392639021303210219392535391)) = box18909_4_gram140_run0 := by decide +kernel

private theorem box18909_4_gram140_run : box18909_4_gram138_right.bind (run row18909Orientation.signs 16 0x4321213032104296219661946493619392536392639021303210219392535391) = box18909_4_gram140_run0 :=
  box18909_4_gram140_run0_eq

def box18909_4_gram140 : Tree 12 := .close 16 0x4321213032104296219661946493619392536392639021303210219392535391
private theorem box18909_4_gram140_checked : box18909_4_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram138_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram140_run (by decide +kernel)

def box18909_4_gram138 : Tree 12 := .split 4 0x4391903121303210 5 9 (72387465145694) box18909_4_gram139 box18909_4_gram140
private theorem box18909_4_gram138_checked : box18909_4_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram137_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram138_run box18909_4_gram138_left_eq box18909_4_gram138_right_eq box18909_4_gram139_checked box18909_4_gram140_checked

private def box18909_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram137_right.bind (run row18909Orientation.signs 14 0x21966194649361939253639292316390213032104395219392535391))).map Grid.toRows)
private def box18909_4_gram141_run0 : Option (Grid 12) := box18909_4_gram141_run0Rows.map Grid.ofRows
private theorem box18909_4_gram141_run0_eq : (box18909_4_gram137_right.bind (run row18909Orientation.signs 14 0x21966194649361939253639292316390213032104395219392535391)) = box18909_4_gram141_run0 := by decide +kernel

private theorem box18909_4_gram141_run : box18909_4_gram137_right.bind (run row18909Orientation.signs 14 0x21966194649361939253639292316390213032104395219392535391) = box18909_4_gram141_run0 :=
  box18909_4_gram141_run0_eq

def box18909_4_gram141 : Tree 12 := .close 14 0x21966194649361939253639292316390213032104395219392535391
private theorem box18909_4_gram141_checked : box18909_4_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram137_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram141_run (by decide +kernel)

def box18909_4_gram137 : Tree 12 := .split 8 0x21539051213032104395215354915391 3 9 (-41371205271069) box18909_4_gram138 box18909_4_gram141
private theorem box18909_4_gram137_checked : box18909_4_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram135_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram137_run box18909_4_gram137_left_eq box18909_4_gram137_right_eq box18909_4_gram138_checked box18909_4_gram141_checked

def box18909_4_gram135 : Tree 12 := .split 0 0x0 1 9 (49267977706223) box18909_4_gram136 box18909_4_gram137
private theorem box18909_4_gram135_checked : box18909_4_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram134_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram135_run box18909_4_gram135_left_eq box18909_4_gram135_right_eq box18909_4_gram136_checked box18909_4_gram137_checked

private def box18909_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram134_right.bind (run row18909Orientation.signs 32 0x2196619464936392619261529132925192319321213032106593639291329251923163902130321021939253605291329051923190315021213032106593219392539051))).map Grid.toRows)
private def box18909_4_gram142_run0 : Option (Grid 12) := box18909_4_gram142_run0Rows.map Grid.ofRows
private theorem box18909_4_gram142_run0_eq : (box18909_4_gram134_right.bind (run row18909Orientation.signs 32 0x2196619464936392619261529132925192319321213032106593639291329251923163902130321021939253605291329051923190315021213032106593219392539051)) = box18909_4_gram142_run0 := by decide +kernel

private def box18909_4_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram142_run0.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_4_gram142_run32 : Option (Grid 12) := box18909_4_gram142_run32Rows.map Grid.ofRows
private theorem box18909_4_gram142_run32_eq : (box18909_4_gram142_run0.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_4_gram142_run32 := by decide +kernel

private theorem box18909_4_gram142_run : box18909_4_gram134_right.bind (run row18909Orientation.signs 34 0x2196619464936392619261529132925192319321213032106593639291329251923163902130321021939253605291329051923190315021213032106593219392539051) = box18909_4_gram142_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x2196619464936392619261529132925192319321213032106593639291329251923163902130321021939253605291329051923190315021213032106593219392539051 box18909_4_gram142_run0_eq (box18909_4_gram142_run32_eq)

def box18909_4_gram142 : Tree 12 := .close 34 0x2196619464936392619261529132925192319321213032106593639291329251923163902130321021939253605291329051923190315021213032106593219392539051
private theorem box18909_4_gram142_checked : box18909_4_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram134_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram142_run (by decide +kernel)

def box18909_4_gram134 : Tree 12 := .split 0 0x0 5 9 (91034913658524) box18909_4_gram135 box18909_4_gram142
theorem box18909_4_gram134_checked : box18909_4_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram114_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram134_run box18909_4_gram134_left_eq box18909_4_gram134_right_eq box18909_4_gram135_checked box18909_4_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
