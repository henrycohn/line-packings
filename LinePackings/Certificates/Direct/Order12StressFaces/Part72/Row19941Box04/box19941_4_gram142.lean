module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04.Bounds

/-! # Gram checks for row 19941 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram0_right.bind (run row19941Orientation.signs 19 0x6120653260328230632032107253605250212130321021533210213032102153b35121303210))).map Grid.toRows)
private def box19941_4_gram142_run0 : Option (Grid 12) := box19941_4_gram142_run0Rows.map Grid.ofRows
private theorem box19941_4_gram142_run0_eq : (box19941_4_gram0_right.bind (run row19941Orientation.signs 19 0x6120653260328230632032107253605250212130321021533210213032102153b35121303210)) = box19941_4_gram142_run0 := by decide +kernel

private theorem box19941_4_gram142_run : box19941_4_gram0_right.bind (run row19941Orientation.signs 19 0x6120653260328230632032107253605250212130321021533210213032102153b35121303210) = box19941_4_gram142_run0 :=
  box19941_4_gram142_run0_eq

private def box19941_4_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram142_run0 0 0 4 11 (110232501414865) false).map Grid.toRows)
private def box19941_4_gram142_left : Option (Grid 12) := box19941_4_gram142_leftRows.map Grid.ofRows
private theorem box19941_4_gram142_left_eq : splitChild? row19941Orientation.signs box19941_4_gram142_run0 0 0 4 11 (110232501414865) false = box19941_4_gram142_left := by decide +kernel

private def box19941_4_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram142_run0 0 0 4 11 (110232501414865) true).map Grid.toRows)
private def box19941_4_gram142_right : Option (Grid 12) := box19941_4_gram142_rightRows.map Grid.ofRows
private theorem box19941_4_gram142_right_eq : splitChild? row19941Orientation.signs box19941_4_gram142_run0 0 0 4 11 (110232501414865) true = box19941_4_gram142_right := by decide +kernel

private theorem box19941_4_gram143_run : box19941_4_gram142_left.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram142_left :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram142_left

private def box19941_4_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram142_left 0 0 3 11 (-81417349752075) false).map Grid.toRows)
private def box19941_4_gram143_left : Option (Grid 12) := box19941_4_gram143_leftRows.map Grid.ofRows
private theorem box19941_4_gram143_left_eq : splitChild? row19941Orientation.signs box19941_4_gram142_left 0 0 3 11 (-81417349752075) false = box19941_4_gram143_left := by decide +kernel

private def box19941_4_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram142_left 0 0 3 11 (-81417349752075) true).map Grid.toRows)
private def box19941_4_gram143_right : Option (Grid 12) := box19941_4_gram143_rightRows.map Grid.ofRows
private theorem box19941_4_gram143_right_eq : splitChild? row19941Orientation.signs box19941_4_gram142_left 0 0 3 11 (-81417349752075) true = box19941_4_gram143_right := by decide +kernel

private def box19941_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram143_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_4_gram144_run0 : Option (Grid 12) := box19941_4_gram144_run0Rows.map Grid.ofRows
private theorem box19941_4_gram144_run0_eq : (box19941_4_gram143_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_4_gram144_run0 := by decide +kernel

private theorem box19941_4_gram144_run : box19941_4_gram143_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_4_gram144_run0 :=
  box19941_4_gram144_run0_eq

private def box19941_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram144_run0 0 0 4 11 (62993015669375) false).map Grid.toRows)
private def box19941_4_gram144_left : Option (Grid 12) := box19941_4_gram144_leftRows.map Grid.ofRows
private theorem box19941_4_gram144_left_eq : splitChild? row19941Orientation.signs box19941_4_gram144_run0 0 0 4 11 (62993015669375) false = box19941_4_gram144_left := by decide +kernel

private def box19941_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram144_run0 0 0 4 11 (62993015669375) true).map Grid.toRows)
private def box19941_4_gram144_right : Option (Grid 12) := box19941_4_gram144_rightRows.map Grid.ofRows
private theorem box19941_4_gram144_right_eq : splitChild? row19941Orientation.signs box19941_4_gram144_run0 0 0 4 11 (62993015669375) true = box19941_4_gram144_right := by decide +kernel

private def box19941_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram144_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_4_gram145_run0 : Option (Grid 12) := box19941_4_gram145_run0Rows.map Grid.ofRows
private theorem box19941_4_gram145_run0_eq : (box19941_4_gram144_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_4_gram145_run0 := by decide +kernel

private theorem box19941_4_gram145_run : box19941_4_gram144_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_4_gram145_run0 :=
  box19941_4_gram145_run0_eq

private def box19941_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram145_run0 0 0 1 11 (146434892760998) false).map Grid.toRows)
private def box19941_4_gram145_left : Option (Grid 12) := box19941_4_gram145_leftRows.map Grid.ofRows
private theorem box19941_4_gram145_left_eq : splitChild? row19941Orientation.signs box19941_4_gram145_run0 0 0 1 11 (146434892760998) false = box19941_4_gram145_left := by decide +kernel

private def box19941_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram145_run0 0 0 1 11 (146434892760998) true).map Grid.toRows)
private def box19941_4_gram145_right : Option (Grid 12) := box19941_4_gram145_rightRows.map Grid.ofRows
private theorem box19941_4_gram145_right_eq : splitChild? row19941Orientation.signs box19941_4_gram145_run0 0 0 1 11 (146434892760998) true = box19941_4_gram145_right := by decide +kernel

private def box19941_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram145_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_4_gram146_run0 : Option (Grid 12) := box19941_4_gram146_run0Rows.map Grid.ofRows
private theorem box19941_4_gram146_run0_eq : (box19941_4_gram145_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731)) = box19941_4_gram146_run0 := by decide +kernel

private theorem box19941_4_gram146_run : box19941_4_gram145_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731) = box19941_4_gram146_run0 :=
  box19941_4_gram146_run0_eq

private def box19941_4_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram146_run0 0 0 3 11 (-108591859112944) false).map Grid.toRows)
private def box19941_4_gram146_left : Option (Grid 12) := box19941_4_gram146_leftRows.map Grid.ofRows
private theorem box19941_4_gram146_left_eq : splitChild? row19941Orientation.signs box19941_4_gram146_run0 0 0 3 11 (-108591859112944) false = box19941_4_gram146_left := by decide +kernel

private def box19941_4_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram146_run0 0 0 3 11 (-108591859112944) true).map Grid.toRows)
private def box19941_4_gram146_right : Option (Grid 12) := box19941_4_gram146_rightRows.map Grid.ofRows
private theorem box19941_4_gram146_right_eq : splitChild? row19941Orientation.signs box19941_4_gram146_run0 0 0 3 11 (-108591859112944) true = box19941_4_gram146_right := by decide +kernel

private def box19941_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram146_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_4_gram147_run0 : Option (Grid 12) := box19941_4_gram147_run0Rows.map Grid.ofRows
private theorem box19941_4_gram147_run0_eq : (box19941_4_gram146_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_4_gram147_run0 := by decide +kernel

private theorem box19941_4_gram147_run : box19941_4_gram146_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_4_gram147_run0 :=
  box19941_4_gram147_run0_eq

def box19941_4_gram147 : Tree 12 := .close 1 0xb031
private theorem box19941_4_gram147_checked : box19941_4_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram146_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram147_run (by decide +kernel)

private def box19941_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram146_right.bind (run row19941Orientation.signs 14 0x605250b4b073a27670b4a65374a5a35175baa5b3a532a2b372b3b253))).map Grid.toRows)
private def box19941_4_gram148_run0 : Option (Grid 12) := box19941_4_gram148_run0Rows.map Grid.ofRows
private theorem box19941_4_gram148_run0_eq : (box19941_4_gram146_right.bind (run row19941Orientation.signs 14 0x605250b4b073a27670b4a65374a5a35175baa5b3a532a2b372b3b253)) = box19941_4_gram148_run0 := by decide +kernel

private theorem box19941_4_gram148_run : box19941_4_gram146_right.bind (run row19941Orientation.signs 14 0x605250b4b073a27670b4a65374a5a35175baa5b3a532a2b372b3b253) = box19941_4_gram148_run0 :=
  box19941_4_gram148_run0_eq

private def box19941_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram148_run0 0 0 4 11 (39373272796630) false).map Grid.toRows)
private def box19941_4_gram148_left : Option (Grid 12) := box19941_4_gram148_leftRows.map Grid.ofRows
private theorem box19941_4_gram148_left_eq : splitChild? row19941Orientation.signs box19941_4_gram148_run0 0 0 4 11 (39373272796630) false = box19941_4_gram148_left := by decide +kernel

private def box19941_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram148_run0 0 0 4 11 (39373272796630) true).map Grid.toRows)
private def box19941_4_gram148_right : Option (Grid 12) := box19941_4_gram148_rightRows.map Grid.ofRows
private theorem box19941_4_gram148_right_eq : splitChild? row19941Orientation.signs box19941_4_gram148_run0 0 0 4 11 (39373272796630) true = box19941_4_gram148_right := by decide +kernel

private def box19941_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram148_left.bind (run row19941Orientation.signs 9 0xa5b35362a53165a775b4a1b4a63254b16320))).map Grid.toRows)
private def box19941_4_gram149_run0 : Option (Grid 12) := box19941_4_gram149_run0Rows.map Grid.ofRows
private theorem box19941_4_gram149_run0_eq : (box19941_4_gram148_left.bind (run row19941Orientation.signs 9 0xa5b35362a53165a775b4a1b4a63254b16320)) = box19941_4_gram149_run0 := by decide +kernel

private theorem box19941_4_gram149_run : box19941_4_gram148_left.bind (run row19941Orientation.signs 9 0xa5b35362a53165a775b4a1b4a63254b16320) = box19941_4_gram149_run0 :=
  box19941_4_gram149_run0_eq

def box19941_4_gram149 : Tree 12 := .close 9 0xa5b35362a53165a775b4a1b4a63254b16320
private theorem box19941_4_gram149_checked : box19941_4_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram149_run (by decide +kernel)

private def box19941_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram148_right.bind (run row19941Orientation.signs 19 0x653263516130632065a775b460b4a5b353626052b6a765a774a575b450b4b754a63254b16320))).map Grid.toRows)
private def box19941_4_gram150_run0 : Option (Grid 12) := box19941_4_gram150_run0Rows.map Grid.ofRows
private theorem box19941_4_gram150_run0_eq : (box19941_4_gram148_right.bind (run row19941Orientation.signs 19 0x653263516130632065a775b460b4a5b353626052b6a765a774a575b450b4b754a63254b16320)) = box19941_4_gram150_run0 := by decide +kernel

private theorem box19941_4_gram150_run : box19941_4_gram148_right.bind (run row19941Orientation.signs 19 0x653263516130632065a775b460b4a5b353626052b6a765a774a575b450b4b754a63254b16320) = box19941_4_gram150_run0 :=
  box19941_4_gram150_run0_eq

def box19941_4_gram150 : Tree 12 := .close 19 0x653263516130632065a775b460b4a5b353626052b6a765a774a575b450b4b754a63254b16320
private theorem box19941_4_gram150_checked : box19941_4_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram150_run (by decide +kernel)

def box19941_4_gram148 : Tree 12 := .split 14 0x605250b4b073a27670b4a65374a5a35175baa5b3a532a2b372b3b253 4 11 (39373272796630) box19941_4_gram149 box19941_4_gram150
private theorem box19941_4_gram148_checked : box19941_4_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram146_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram148_run box19941_4_gram148_left_eq box19941_4_gram148_right_eq box19941_4_gram149_checked box19941_4_gram150_checked

def box19941_4_gram146 : Tree 12 := .split 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731 3 11 (-108591859112944) box19941_4_gram147 box19941_4_gram148
private theorem box19941_4_gram146_checked : box19941_4_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram146_run box19941_4_gram146_left_eq box19941_4_gram146_right_eq box19941_4_gram147_checked box19941_4_gram148_checked

private def box19941_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram145_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_4_gram151_run0 : Option (Grid 12) := box19941_4_gram151_run0Rows.map Grid.ofRows
private theorem box19941_4_gram151_run0_eq : (box19941_4_gram145_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_4_gram151_run0 := by decide +kernel

private theorem box19941_4_gram151_run : box19941_4_gram145_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_4_gram151_run0 :=
  box19941_4_gram151_run0_eq

def box19941_4_gram151 : Tree 12 := .close 1 0xb031
private theorem box19941_4_gram151_checked : box19941_4_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram151_run (by decide +kernel)

def box19941_4_gram145 : Tree 12 := .split 1 0xa1b4 1 11 (146434892760998) box19941_4_gram146 box19941_4_gram151
private theorem box19941_4_gram145_checked : box19941_4_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram145_run box19941_4_gram145_left_eq box19941_4_gram145_right_eq box19941_4_gram146_checked box19941_4_gram151_checked

private theorem box19941_4_gram152_run : box19941_4_gram144_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram144_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram144_right

private def box19941_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram144_right 0 0 1 11 (144794593924724) false).map Grid.toRows)
private def box19941_4_gram152_left : Option (Grid 12) := box19941_4_gram152_leftRows.map Grid.ofRows
private theorem box19941_4_gram152_left_eq : splitChild? row19941Orientation.signs box19941_4_gram144_right 0 0 1 11 (144794593924724) false = box19941_4_gram152_left := by decide +kernel

private def box19941_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram144_right 0 0 1 11 (144794593924724) true).map Grid.toRows)
private def box19941_4_gram152_right : Option (Grid 12) := box19941_4_gram152_rightRows.map Grid.ofRows
private theorem box19941_4_gram152_right_eq : splitChild? row19941Orientation.signs box19941_4_gram144_right 0 0 1 11 (144794593924724) true = box19941_4_gram152_right := by decide +kernel

private def box19941_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram152_left.bind (run row19941Orientation.signs 9 0x70b47532435174baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_4_gram153_run0 : Option (Grid 12) := box19941_4_gram153_run0Rows.map Grid.ofRows
private theorem box19941_4_gram153_run0_eq : (box19941_4_gram152_left.bind (run row19941Orientation.signs 9 0x70b47532435174baa2b5a5b454b1b051b731)) = box19941_4_gram153_run0 := by decide +kernel

private theorem box19941_4_gram153_run : box19941_4_gram152_left.bind (run row19941Orientation.signs 9 0x70b47532435174baa2b5a5b454b1b051b731) = box19941_4_gram153_run0 :=
  box19941_4_gram153_run0_eq

private def box19941_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram153_run0 0 0 4 11 (86612758542120) false).map Grid.toRows)
private def box19941_4_gram153_left : Option (Grid 12) := box19941_4_gram153_leftRows.map Grid.ofRows
private theorem box19941_4_gram153_left_eq : splitChild? row19941Orientation.signs box19941_4_gram153_run0 0 0 4 11 (86612758542120) false = box19941_4_gram153_left := by decide +kernel

private def box19941_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram153_run0 0 0 4 11 (86612758542120) true).map Grid.toRows)
private def box19941_4_gram153_right : Option (Grid 12) := box19941_4_gram153_rightRows.map Grid.ofRows
private theorem box19941_4_gram153_right_eq : splitChild? row19941Orientation.signs box19941_4_gram153_run0 0 0 4 11 (86612758542120) true = box19941_4_gram153_right := by decide +kernel

private def box19941_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram153_left.bind (run row19941Orientation.signs 14 0x5362635265a7637575b4b754a6536532a3756375a5b475b4a35454b1))).map Grid.toRows)
private def box19941_4_gram154_run0 : Option (Grid 12) := box19941_4_gram154_run0Rows.map Grid.ofRows
private theorem box19941_4_gram154_run0_eq : (box19941_4_gram153_left.bind (run row19941Orientation.signs 14 0x5362635265a7637575b4b754a6536532a3756375a5b475b4a35454b1)) = box19941_4_gram154_run0 := by decide +kernel

private theorem box19941_4_gram154_run : box19941_4_gram153_left.bind (run row19941Orientation.signs 14 0x5362635265a7637575b4b754a6536532a3756375a5b475b4a35454b1) = box19941_4_gram154_run0 :=
  box19941_4_gram154_run0_eq

def box19941_4_gram154 : Tree 12 := .close 14 0x5362635265a7637575b4b754a6536532a3756375a5b475b4a35454b1
private theorem box19941_4_gram154_checked : box19941_4_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram154_run (by decide +kernel)

private def box19941_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram153_right.bind (run row19941Orientation.signs 32 0x742142b072302130321074ba72ba42ba4296a276a674a2b392b372b3b2537253715321535362b74164b074bab6a765a775b4b974a653b671b74174baa375a5b475b4a354b07354b1b741b341))).map Grid.toRows)
private def box19941_4_gram155_run0 : Option (Grid 12) := box19941_4_gram155_run0Rows.map Grid.ofRows
private theorem box19941_4_gram155_run0_eq : (box19941_4_gram153_right.bind (run row19941Orientation.signs 32 0x742142b072302130321074ba72ba42ba4296a276a674a2b392b372b3b2537253715321535362b74164b074bab6a765a775b4b974a653b671b74174baa375a5b475b4a354b07354b1b741b341)) = box19941_4_gram155_run0 := by decide +kernel

private def box19941_4_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram155_run0.bind (run row19941Orientation.signs 6 0x742142b072302130321074ba))).map Grid.toRows)
private def box19941_4_gram155_run32 : Option (Grid 12) := box19941_4_gram155_run32Rows.map Grid.ofRows
private theorem box19941_4_gram155_run32_eq : (box19941_4_gram155_run0.bind (run row19941Orientation.signs 6 0x742142b072302130321074ba)) = box19941_4_gram155_run32 := by decide +kernel

private theorem box19941_4_gram155_run : box19941_4_gram153_right.bind (run row19941Orientation.signs 38 0x742142b072302130321074ba72ba42ba4296a276a674a2b392b372b3b2537253715321535362b74164b074bab6a765a775b4b974a653b671b74174baa375a5b475b4a354b07354b1b741b341) = box19941_4_gram155_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x742142b072302130321074ba72ba42ba4296a276a674a2b392b372b3b2537253715321535362b74164b074bab6a765a775b4b974a653b671b74174baa375a5b475b4a354b07354b1b741b341 box19941_4_gram155_run0_eq (box19941_4_gram155_run32_eq)

def box19941_4_gram155 : Tree 12 := .close 38 0x742142b072302130321074ba72ba42ba4296a276a674a2b392b372b3b2537253715321535362b74164b074bab6a765a775b4b974a653b671b74174baa375a5b475b4a354b07354b1b741b341
private theorem box19941_4_gram155_checked : box19941_4_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram153_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram155_run (by decide +kernel)

def box19941_4_gram153 : Tree 12 := .split 9 0x70b47532435174baa2b5a5b454b1b051b731 4 11 (86612758542120) box19941_4_gram154 box19941_4_gram155
private theorem box19941_4_gram153_checked : box19941_4_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram153_run box19941_4_gram153_left_eq box19941_4_gram153_right_eq box19941_4_gram154_checked box19941_4_gram155_checked

private def box19941_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram152_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_4_gram156_run0 : Option (Grid 12) := box19941_4_gram156_run0Rows.map Grid.ofRows
private theorem box19941_4_gram156_run0_eq : (box19941_4_gram152_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_4_gram156_run0 := by decide +kernel

private theorem box19941_4_gram156_run : box19941_4_gram152_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_4_gram156_run0 :=
  box19941_4_gram156_run0_eq

def box19941_4_gram156 : Tree 12 := .close 1 0xb031
private theorem box19941_4_gram156_checked : box19941_4_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram156_run (by decide +kernel)

def box19941_4_gram152 : Tree 12 := .split 0 0x0 1 11 (144794593924724) box19941_4_gram153 box19941_4_gram156
private theorem box19941_4_gram152_checked : box19941_4_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram152_run box19941_4_gram152_left_eq box19941_4_gram152_right_eq box19941_4_gram153_checked box19941_4_gram156_checked

def box19941_4_gram144 : Tree 12 := .split 1 0xb251 4 11 (62993015669375) box19941_4_gram145 box19941_4_gram152
private theorem box19941_4_gram144_checked : box19941_4_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram144_run box19941_4_gram144_left_eq box19941_4_gram144_right_eq box19941_4_gram145_checked box19941_4_gram152_checked

private def box19941_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram143_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_4_gram157_run0 : Option (Grid 12) := box19941_4_gram157_run0Rows.map Grid.ofRows
private theorem box19941_4_gram157_run0_eq : (box19941_4_gram143_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_4_gram157_run0 := by decide +kernel

private theorem box19941_4_gram157_run : box19941_4_gram143_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_4_gram157_run0 :=
  box19941_4_gram157_run0_eq

private def box19941_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram157_run0 0 0 1 11 (157471987160355) false).map Grid.toRows)
private def box19941_4_gram157_left : Option (Grid 12) := box19941_4_gram157_leftRows.map Grid.ofRows
private theorem box19941_4_gram157_left_eq : splitChild? row19941Orientation.signs box19941_4_gram157_run0 0 0 1 11 (157471987160355) false = box19941_4_gram157_left := by decide +kernel

private def box19941_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram157_run0 0 0 1 11 (157471987160355) true).map Grid.toRows)
private def box19941_4_gram157_right : Option (Grid 12) := box19941_4_gram157_rightRows.map Grid.ofRows
private theorem box19941_4_gram157_right_eq : splitChild? row19941Orientation.signs box19941_4_gram157_run0 0 0 1 11 (157471987160355) true = box19941_4_gram157_right := by decide +kernel

private def box19941_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram157_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_4_gram158_run0 : Option (Grid 12) := box19941_4_gram158_run0Rows.map Grid.ofRows
private theorem box19941_4_gram158_run0_eq : (box19941_4_gram157_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_4_gram158_run0 := by decide +kernel

private theorem box19941_4_gram158_run : box19941_4_gram157_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_4_gram158_run0 :=
  box19941_4_gram158_run0_eq

private def box19941_4_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram158_run0 0 0 4 11 (62993015669375) false).map Grid.toRows)
private def box19941_4_gram158_left : Option (Grid 12) := box19941_4_gram158_leftRows.map Grid.ofRows
private theorem box19941_4_gram158_left_eq : splitChild? row19941Orientation.signs box19941_4_gram158_run0 0 0 4 11 (62993015669375) false = box19941_4_gram158_left := by decide +kernel

private def box19941_4_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram158_run0 0 0 4 11 (62993015669375) true).map Grid.toRows)
private def box19941_4_gram158_right : Option (Grid 12) := box19941_4_gram158_rightRows.map Grid.ofRows
private theorem box19941_4_gram158_right_eq : splitChild? row19941Orientation.signs box19941_4_gram158_run0 0 0 4 11 (62993015669375) true = box19941_4_gram158_right := by decide +kernel

private def box19941_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram158_left.bind (run row19941Orientation.signs 25 0x32a6a276a675637575b4b754a65354bab4a574a575b4b754a5b3a2b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0))).map Grid.toRows)
private def box19941_4_gram159_run0 : Option (Grid 12) := box19941_4_gram159_run0Rows.map Grid.ofRows
private theorem box19941_4_gram159_run0_eq : (box19941_4_gram158_left.bind (run row19941Orientation.signs 25 0x32a6a276a675637575b4b754a65354bab4a574a575b4b754a5b3a2b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0)) = box19941_4_gram159_run0 := by decide +kernel

private theorem box19941_4_gram159_run : box19941_4_gram158_left.bind (run row19941Orientation.signs 25 0x32a6a276a675637575b4b754a65354bab4a574a575b4b754a5b3a2b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0) = box19941_4_gram159_run0 :=
  box19941_4_gram159_run0_eq

def box19941_4_gram159 : Tree 12 := .close 25 0x32a6a276a675637575b4b754a65354bab4a574a575b4b754a5b3a2b37541a341743143b5a2b5a5b4a1b4b35454b354b143b0
private theorem box19941_4_gram159_checked : box19941_4_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram158_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram159_run (by decide +kernel)

private theorem box19941_4_gram160_run : box19941_4_gram158_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram158_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram158_right

private def box19941_4_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram158_right 0 0 3 11 (-48585439837981) false).map Grid.toRows)
private def box19941_4_gram160_left : Option (Grid 12) := box19941_4_gram160_leftRows.map Grid.ofRows
private theorem box19941_4_gram160_left_eq : splitChild? row19941Orientation.signs box19941_4_gram158_right 0 0 3 11 (-48585439837981) false = box19941_4_gram160_left := by decide +kernel

private def box19941_4_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram158_right 0 0 3 11 (-48585439837981) true).map Grid.toRows)
private def box19941_4_gram160_right : Option (Grid 12) := box19941_4_gram160_rightRows.map Grid.ofRows
private theorem box19941_4_gram160_right_eq : splitChild? row19941Orientation.signs box19941_4_gram158_right 0 0 3 11 (-48585439837981) true = box19941_4_gram160_right := by decide +kernel

private def box19941_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram160_left.bind (run row19941Orientation.signs 2 0x74bab721))).map Grid.toRows)
private def box19941_4_gram161_run0 : Option (Grid 12) := box19941_4_gram161_run0Rows.map Grid.ofRows
private theorem box19941_4_gram161_run0_eq : (box19941_4_gram160_left.bind (run row19941Orientation.signs 2 0x74bab721)) = box19941_4_gram161_run0 := by decide +kernel

private theorem box19941_4_gram161_run : box19941_4_gram160_left.bind (run row19941Orientation.signs 2 0x74bab721) = box19941_4_gram161_run0 :=
  box19941_4_gram161_run0_eq

private def box19941_4_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram161_run0 0 0 1 11 (133852244287610) false).map Grid.toRows)
private def box19941_4_gram161_left : Option (Grid 12) := box19941_4_gram161_leftRows.map Grid.ofRows
private theorem box19941_4_gram161_left_eq : splitChild? row19941Orientation.signs box19941_4_gram161_run0 0 0 1 11 (133852244287610) false = box19941_4_gram161_left := by decide +kernel

private def box19941_4_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram161_run0 0 0 1 11 (133852244287610) true).map Grid.toRows)
private def box19941_4_gram161_right : Option (Grid 12) := box19941_4_gram161_rightRows.map Grid.ofRows
private theorem box19941_4_gram161_right_eq : splitChild? row19941Orientation.signs box19941_4_gram161_run0 0 0 1 11 (133852244287610) true = box19941_4_gram161_right := by decide +kernel

private def box19941_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram161_left.bind (run row19941Orientation.signs 32 0x306263526052321065a721b575b475a4a5b3a653b25365325021b73021306320321074ba21b570b4a354a5b3b2534351a34143b0b7302130321021b5a5b4a1b470b454b1b051))).map Grid.toRows)
private def box19941_4_gram162_run0 : Option (Grid 12) := box19941_4_gram162_run0Rows.map Grid.ofRows
private theorem box19941_4_gram162_run0_eq : (box19941_4_gram161_left.bind (run row19941Orientation.signs 32 0x306263526052321065a721b575b475a4a5b3a653b25365325021b73021306320321074ba21b570b4a354a5b3b2534351a34143b0b7302130321021b5a5b4a1b470b454b1b051)) = box19941_4_gram162_run0 := by decide +kernel

private def box19941_4_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram162_run0.bind (run row19941Orientation.signs 3 0x306263526052))).map Grid.toRows)
private def box19941_4_gram162_run32 : Option (Grid 12) := box19941_4_gram162_run32Rows.map Grid.ofRows
private theorem box19941_4_gram162_run32_eq : (box19941_4_gram162_run0.bind (run row19941Orientation.signs 3 0x306263526052)) = box19941_4_gram162_run32 := by decide +kernel

private theorem box19941_4_gram162_run : box19941_4_gram161_left.bind (run row19941Orientation.signs 35 0x306263526052321065a721b575b475a4a5b3a653b25365325021b73021306320321074ba21b570b4a354a5b3b2534351a34143b0b7302130321021b5a5b4a1b470b454b1b051) = box19941_4_gram162_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x306263526052321065a721b575b475a4a5b3a653b25365325021b73021306320321074ba21b570b4a354a5b3b2534351a34143b0b7302130321021b5a5b4a1b470b454b1b051 box19941_4_gram162_run0_eq (box19941_4_gram162_run32_eq)

def box19941_4_gram162 : Tree 12 := .close 35 0x306263526052321065a721b575b475a4a5b3a653b25365325021b73021306320321074ba21b570b4a354a5b3b2534351a34143b0b7302130321021b5a5b4a1b470b454b1b051
private theorem box19941_4_gram162_checked : box19941_4_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram161_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram162_run (by decide +kernel)

private def box19941_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram161_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b4a5b3a65374baa37575b4a5b37541a34143b0b73074baa5b4a1b454b17081b051b73181b0))).map Grid.toRows)
private def box19941_4_gram163_run0 : Option (Grid 12) := box19941_4_gram163_run0Rows.map Grid.ofRows
private theorem box19941_4_gram163_run0_eq : (box19941_4_gram161_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b4a5b3a65374baa37575b4a5b37541a34143b0b73074baa5b4a1b454b17081b051b73181b0)) = box19941_4_gram163_run0 := by decide +kernel

private theorem box19941_4_gram163_run : box19941_4_gram161_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b4a5b3a65374baa37575b4a5b37541a34143b0b73074baa5b4a1b454b17081b051b73181b0) = box19941_4_gram163_run0 :=
  box19941_4_gram163_run0_eq

def box19941_4_gram163 : Tree 12 := .close 23 0x30626352605265a775b4a5b3a65374baa37575b4a5b37541a34143b0b73074baa5b4a1b454b17081b051b73181b0
private theorem box19941_4_gram163_checked : box19941_4_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram163_run (by decide +kernel)

def box19941_4_gram161 : Tree 12 := .split 2 0x74bab721 1 11 (133852244287610) box19941_4_gram162 box19941_4_gram163
private theorem box19941_4_gram161_checked : box19941_4_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram160_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram161_run box19941_4_gram161_left_eq box19941_4_gram161_right_eq box19941_4_gram162_checked box19941_4_gram163_checked

private def box19941_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram160_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253))).map Grid.toRows)
private def box19941_4_gram164_run0 : Option (Grid 12) := box19941_4_gram164_run0Rows.map Grid.ofRows
private theorem box19941_4_gram164_run0_eq : (box19941_4_gram160_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253)) = box19941_4_gram164_run0 := by decide +kernel

private theorem box19941_4_gram164_run : box19941_4_gram160_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253) = box19941_4_gram164_run0 :=
  box19941_4_gram164_run0_eq

def box19941_4_gram164 : Tree 12 := .close 14 0xb06363b260b2b062b6526532603232b06320321021b5b683b083b253
private theorem box19941_4_gram164_checked : box19941_4_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram160_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram164_run (by decide +kernel)

def box19941_4_gram160 : Tree 12 := .split 0 0x0 3 11 (-48585439837981) box19941_4_gram161 box19941_4_gram164
private theorem box19941_4_gram160_checked : box19941_4_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram158_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram160_run box19941_4_gram160_left_eq box19941_4_gram160_right_eq box19941_4_gram161_checked box19941_4_gram164_checked

def box19941_4_gram158 : Tree 12 := .split 1 0xb051 4 11 (62993015669375) box19941_4_gram159 box19941_4_gram160
private theorem box19941_4_gram158_checked : box19941_4_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram157_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram158_run box19941_4_gram158_left_eq box19941_4_gram158_right_eq box19941_4_gram159_checked box19941_4_gram160_checked

private def box19941_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram157_right.bind (run row19941Orientation.signs 18 0xa5b3a35174306320a5b360527081a34143b5a5b4a1b450b481b254b1b451b351b051b041))).map Grid.toRows)
private def box19941_4_gram165_run0 : Option (Grid 12) := box19941_4_gram165_run0Rows.map Grid.ofRows
private theorem box19941_4_gram165_run0_eq : (box19941_4_gram157_right.bind (run row19941Orientation.signs 18 0xa5b3a35174306320a5b360527081a34143b5a5b4a1b450b481b254b1b451b351b051b041)) = box19941_4_gram165_run0 := by decide +kernel

private theorem box19941_4_gram165_run : box19941_4_gram157_right.bind (run row19941Orientation.signs 18 0xa5b3a35174306320a5b360527081a34143b5a5b4a1b450b481b254b1b451b351b051b041) = box19941_4_gram165_run0 :=
  box19941_4_gram165_run0_eq

private def box19941_4_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram165_run0 0 0 3 11 (-46915684886219) false).map Grid.toRows)
private def box19941_4_gram165_left : Option (Grid 12) := box19941_4_gram165_leftRows.map Grid.ofRows
private theorem box19941_4_gram165_left_eq : splitChild? row19941Orientation.signs box19941_4_gram165_run0 0 0 3 11 (-46915684886219) false = box19941_4_gram165_left := by decide +kernel

private def box19941_4_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram165_run0 0 0 3 11 (-46915684886219) true).map Grid.toRows)
private def box19941_4_gram165_right : Option (Grid 12) := box19941_4_gram165_rightRows.map Grid.ofRows
private theorem box19941_4_gram165_right_eq : splitChild? row19941Orientation.signs box19941_4_gram165_run0 0 0 3 11 (-46915684886219) true = box19941_4_gram165_right := by decide +kernel

private def box19941_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram165_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_4_gram166_run0 : Option (Grid 12) := box19941_4_gram166_run0Rows.map Grid.ofRows
private theorem box19941_4_gram166_run0_eq : (box19941_4_gram165_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_4_gram166_run0 := by decide +kernel

private theorem box19941_4_gram166_run : box19941_4_gram165_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_4_gram166_run0 :=
  box19941_4_gram166_run0_eq

def box19941_4_gram166 : Tree 12 := .close 1 0xb031
private theorem box19941_4_gram166_checked : box19941_4_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram166_run (by decide +kernel)

private def box19941_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram165_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351))).map Grid.toRows)
private def box19941_4_gram167_run0 : Option (Grid 12) := box19941_4_gram167_run0Rows.map Grid.ofRows
private theorem box19941_4_gram167_run0_eq : (box19941_4_gram165_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351)) = box19941_4_gram167_run0 := by decide +kernel

private theorem box19941_4_gram167_run : box19941_4_gram165_right.bind (run row19941Orientation.signs 8 0x5362635265a775a4a5b354b3a653a351) = box19941_4_gram167_run0 :=
  box19941_4_gram167_run0_eq

def box19941_4_gram167 : Tree 12 := .close 8 0x5362635265a775a4a5b354b3a653a351
private theorem box19941_4_gram167_checked : box19941_4_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram167_run (by decide +kernel)

def box19941_4_gram165 : Tree 12 := .split 18 0xa5b3a35174306320a5b360527081a34143b5a5b4a1b450b481b254b1b451b351b051b041 3 11 (-46915684886219) box19941_4_gram166 box19941_4_gram167
private theorem box19941_4_gram165_checked : box19941_4_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram157_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram165_run box19941_4_gram165_left_eq box19941_4_gram165_right_eq box19941_4_gram166_checked box19941_4_gram167_checked

def box19941_4_gram157 : Tree 12 := .split 2 0xb083b253 1 11 (157471987160355) box19941_4_gram158 box19941_4_gram165
private theorem box19941_4_gram157_checked : box19941_4_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram157_run box19941_4_gram157_left_eq box19941_4_gram157_right_eq box19941_4_gram158_checked box19941_4_gram165_checked

def box19941_4_gram143 : Tree 12 := .split 0 0x0 3 11 (-81417349752075) box19941_4_gram144 box19941_4_gram157
private theorem box19941_4_gram143_checked : box19941_4_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram143_run box19941_4_gram143_left_eq box19941_4_gram143_right_eq box19941_4_gram144_checked box19941_4_gram157_checked

private theorem box19941_4_gram168_run : box19941_4_gram142_right.bind (run row19941Orientation.signs 0 0x0) = box19941_4_gram142_right :=
  run_from_zero row19941Orientation.signs 0 box19941_4_gram142_right

private def box19941_4_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram142_right 0 0 3 11 (-81417349752075) false).map Grid.toRows)
private def box19941_4_gram168_left : Option (Grid 12) := box19941_4_gram168_leftRows.map Grid.ofRows
private theorem box19941_4_gram168_left_eq : splitChild? row19941Orientation.signs box19941_4_gram142_right 0 0 3 11 (-81417349752075) false = box19941_4_gram168_left := by decide +kernel

private def box19941_4_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram142_right 0 0 3 11 (-81417349752075) true).map Grid.toRows)
private def box19941_4_gram168_right : Option (Grid 12) := box19941_4_gram168_rightRows.map Grid.ofRows
private theorem box19941_4_gram168_right_eq : splitChild? row19941Orientation.signs box19941_4_gram142_right 0 0 3 11 (-81417349752075) true = box19941_4_gram168_right := by decide +kernel

private def box19941_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram168_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731))).map Grid.toRows)
private def box19941_4_gram169_run0 : Option (Grid 12) := box19941_4_gram169_run0Rows.map Grid.ofRows
private theorem box19941_4_gram169_run0_eq : (box19941_4_gram168_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731)) = box19941_4_gram169_run0 := by decide +kernel

private theorem box19941_4_gram169_run : box19941_4_gram168_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731) = box19941_4_gram169_run0 :=
  box19941_4_gram169_run0_eq

private def box19941_4_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram169_run0 0 0 4 11 (157471987160355) false).map Grid.toRows)
private def box19941_4_gram169_left : Option (Grid 12) := box19941_4_gram169_leftRows.map Grid.ofRows
private theorem box19941_4_gram169_left_eq : splitChild? row19941Orientation.signs box19941_4_gram169_run0 0 0 4 11 (157471987160355) false = box19941_4_gram169_left := by decide +kernel

private def box19941_4_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram169_run0 0 0 4 11 (157471987160355) true).map Grid.toRows)
private def box19941_4_gram169_right : Option (Grid 12) := box19941_4_gram169_rightRows.map Grid.ofRows
private theorem box19941_4_gram169_right_eq : splitChild? row19941Orientation.signs box19941_4_gram169_run0 0 0 4 11 (157471987160355) true = box19941_4_gram169_right := by decide +kernel

private def box19941_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram169_left.bind (run row19941Orientation.signs 3 0x425174ba54b1))).map Grid.toRows)
private def box19941_4_gram170_run0 : Option (Grid 12) := box19941_4_gram170_run0Rows.map Grid.ofRows
private theorem box19941_4_gram170_run0_eq : (box19941_4_gram169_left.bind (run row19941Orientation.signs 3 0x425174ba54b1)) = box19941_4_gram170_run0 := by decide +kernel

private theorem box19941_4_gram170_run : box19941_4_gram169_left.bind (run row19941Orientation.signs 3 0x425174ba54b1) = box19941_4_gram170_run0 :=
  box19941_4_gram170_run0_eq

private def box19941_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram170_run0 0 0 1 11 (146449154245527) false).map Grid.toRows)
private def box19941_4_gram170_left : Option (Grid 12) := box19941_4_gram170_leftRows.map Grid.ofRows
private theorem box19941_4_gram170_left_eq : splitChild? row19941Orientation.signs box19941_4_gram170_run0 0 0 1 11 (146449154245527) false = box19941_4_gram170_left := by decide +kernel

private def box19941_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram170_run0 0 0 1 11 (146449154245527) true).map Grid.toRows)
private def box19941_4_gram170_right : Option (Grid 12) := box19941_4_gram170_rightRows.map Grid.ofRows
private theorem box19941_4_gram170_right_eq : splitChild? row19941Orientation.signs box19941_4_gram170_run0 0 0 1 11 (146449154245527) true = box19941_4_gram170_right := by decide +kernel

private def box19941_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram170_left.bind (run row19941Orientation.signs 32 0x972197407240723032104296219661b4709491749074906264b1b691927142719761904174bab6a764a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab741))).map Grid.toRows)
private def box19941_4_gram171_run0 : Option (Grid 12) := box19941_4_gram171_run0Rows.map Grid.ofRows
private theorem box19941_4_gram171_run0_eq : (box19941_4_gram170_left.bind (run row19941Orientation.signs 32 0x972197407240723032104296219661b4709491749074906264b1b691927142719761904174bab6a764a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab741)) = box19941_4_gram171_run0 := by decide +kernel

private def box19941_4_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram171_run0.bind (run row19941Orientation.signs 4 0x9721974072407230))).map Grid.toRows)
private def box19941_4_gram171_run32 : Option (Grid 12) := box19941_4_gram171_run32Rows.map Grid.ofRows
private theorem box19941_4_gram171_run32_eq : (box19941_4_gram171_run0.bind (run row19941Orientation.signs 4 0x9721974072407230)) = box19941_4_gram171_run32 := by decide +kernel

private theorem box19941_4_gram171_run : box19941_4_gram170_left.bind (run row19941Orientation.signs 36 0x972197407240723032104296219661b4709491749074906264b1b691927142719761904174bab6a764a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab741) = box19941_4_gram171_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x972197407240723032104296219661b4709491749074906264b1b691927142719761904174bab6a764a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab741 box19941_4_gram171_run0_eq (box19941_4_gram171_run32_eq)

def box19941_4_gram171 : Tree 12 := .close 36 0x972197407240723032104296219661b4709491749074906264b1b691927142719761904174bab6a764a7b7a46194b974a674917474ba64a797b4b7a491a4a974a174b74174bab741
private theorem box19941_4_gram171_checked : box19941_4_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram170_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram171_run (by decide +kernel)

private def box19941_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram170_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_4_gram172_run0 : Option (Grid 12) := box19941_4_gram172_run0Rows.map Grid.ofRows
private theorem box19941_4_gram172_run0_eq : (box19941_4_gram170_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_4_gram172_run0 := by decide +kernel

private theorem box19941_4_gram172_run : box19941_4_gram170_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_4_gram172_run0 :=
  box19941_4_gram172_run0_eq

def box19941_4_gram172 : Tree 12 := .close 1 0xb031
private theorem box19941_4_gram172_checked : box19941_4_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram170_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram172_run (by decide +kernel)

def box19941_4_gram170 : Tree 12 := .split 3 0x425174ba54b1 1 11 (146449154245527) box19941_4_gram171 box19941_4_gram172
private theorem box19941_4_gram170_checked : box19941_4_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram170_run box19941_4_gram170_left_eq box19941_4_gram170_right_eq box19941_4_gram171_checked box19941_4_gram172_checked

private def box19941_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram169_right.bind (run row19941Orientation.signs 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0))).map Grid.toRows)
private def box19941_4_gram173_run0 : Option (Grid 12) := box19941_4_gram173_run0Rows.map Grid.ofRows
private theorem box19941_4_gram173_run0_eq : (box19941_4_gram169_right.bind (run row19941Orientation.signs 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0)) = box19941_4_gram173_run0 := by decide +kernel

private theorem box19941_4_gram173_run : box19941_4_gram169_right.bind (run row19941Orientation.signs 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0) = box19941_4_gram173_run0 :=
  box19941_4_gram173_run0_eq

def box19941_4_gram173 : Tree 12 := .close 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0
private theorem box19941_4_gram173_checked : box19941_4_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram173_run (by decide +kernel)

def box19941_4_gram169 : Tree 12 := .split 5 0xb05174ba81b3b153b731 4 11 (157471987160355) box19941_4_gram170 box19941_4_gram173
private theorem box19941_4_gram169_checked : box19941_4_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram168_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram169_run box19941_4_gram169_left_eq box19941_4_gram169_right_eq box19941_4_gram170_checked box19941_4_gram173_checked

private def box19941_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram168_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_4_gram174_run0 : Option (Grid 12) := box19941_4_gram174_run0Rows.map Grid.ofRows
private theorem box19941_4_gram174_run0_eq : (box19941_4_gram168_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_4_gram174_run0 := by decide +kernel

private theorem box19941_4_gram174_run : box19941_4_gram168_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_4_gram174_run0 :=
  box19941_4_gram174_run0_eq

private def box19941_4_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram174_run0 0 0 1 11 (157471987160355) false).map Grid.toRows)
private def box19941_4_gram174_left : Option (Grid 12) := box19941_4_gram174_leftRows.map Grid.ofRows
private theorem box19941_4_gram174_left_eq : splitChild? row19941Orientation.signs box19941_4_gram174_run0 0 0 1 11 (157471987160355) false = box19941_4_gram174_left := by decide +kernel

private def box19941_4_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram174_run0 0 0 1 11 (157471987160355) true).map Grid.toRows)
private def box19941_4_gram174_right : Option (Grid 12) := box19941_4_gram174_rightRows.map Grid.ofRows
private theorem box19941_4_gram174_right_eq : splitChild? row19941Orientation.signs box19941_4_gram174_run0 0 0 1 11 (157471987160355) true = box19941_4_gram174_right := by decide +kernel

private def box19941_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram174_left.bind (run row19941Orientation.signs 10 0x74bab74174bab74174bab74181b074bab051b721))).map Grid.toRows)
private def box19941_4_gram175_run0 : Option (Grid 12) := box19941_4_gram175_run0Rows.map Grid.ofRows
private theorem box19941_4_gram175_run0_eq : (box19941_4_gram174_left.bind (run row19941Orientation.signs 10 0x74bab74174bab74174bab74181b074bab051b721)) = box19941_4_gram175_run0 := by decide +kernel

private theorem box19941_4_gram175_run : box19941_4_gram174_left.bind (run row19941Orientation.signs 10 0x74bab74174bab74174bab74181b074bab051b721) = box19941_4_gram175_run0 :=
  box19941_4_gram175_run0_eq

private def box19941_4_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram175_run0 0 0 4 11 (157471987160355) false).map Grid.toRows)
private def box19941_4_gram175_left : Option (Grid 12) := box19941_4_gram175_leftRows.map Grid.ofRows
private theorem box19941_4_gram175_left_eq : splitChild? row19941Orientation.signs box19941_4_gram175_run0 0 0 4 11 (157471987160355) false = box19941_4_gram175_left := by decide +kernel

private def box19941_4_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram175_run0 0 0 4 11 (157471987160355) true).map Grid.toRows)
private def box19941_4_gram175_right : Option (Grid 12) := box19941_4_gram175_rightRows.map Grid.ofRows
private theorem box19941_4_gram175_right_eq : splitChild? row19941Orientation.signs box19941_4_gram175_run0 0 0 4 11 (157471987160355) true = box19941_4_gram175_right := by decide +kernel

private def box19941_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram175_left.bind (run row19941Orientation.signs 27 0x706363b260b2b362b632639170919081b671b7419041b6a7b7a4a6749174978393b2906274bab97487b392b3b74174ba70b4b974b741))).map Grid.toRows)
private def box19941_4_gram176_run0 : Option (Grid 12) := box19941_4_gram176_run0Rows.map Grid.ofRows
private theorem box19941_4_gram176_run0_eq : (box19941_4_gram175_left.bind (run row19941Orientation.signs 27 0x706363b260b2b362b632639170919081b671b7419041b6a7b7a4a6749174978393b2906274bab97487b392b3b74174ba70b4b974b741)) = box19941_4_gram176_run0 := by decide +kernel

private theorem box19941_4_gram176_run : box19941_4_gram175_left.bind (run row19941Orientation.signs 27 0x706363b260b2b362b632639170919081b671b7419041b6a7b7a4a6749174978393b2906274bab97487b392b3b74174ba70b4b974b741) = box19941_4_gram176_run0 :=
  box19941_4_gram176_run0_eq

def box19941_4_gram176 : Tree 12 := .close 27 0x706363b260b2b362b632639170919081b671b7419041b6a7b7a4a6749174978393b2906274bab97487b392b3b74174ba70b4b974b741
private theorem box19941_4_gram176_checked : box19941_4_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram176_run (by decide +kernel)

private def box19941_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram175_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0))).map Grid.toRows)
private def box19941_4_gram177_run0 : Option (Grid 12) := box19941_4_gram177_run0Rows.map Grid.ofRows
private theorem box19941_4_gram177_run0_eq : (box19941_4_gram175_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0)) = box19941_4_gram177_run0 := by decide +kernel

private theorem box19941_4_gram177_run : box19941_4_gram175_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0) = box19941_4_gram177_run0 :=
  box19941_4_gram177_run0_eq

def box19941_4_gram177 : Tree 12 := .close 10 0x81949174978393b2874174bab7a4b974b74184b0
private theorem box19941_4_gram177_checked : box19941_4_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram177_run (by decide +kernel)

def box19941_4_gram175 : Tree 12 := .split 10 0x74bab74174bab74174bab74181b074bab051b721 4 11 (157471987160355) box19941_4_gram176 box19941_4_gram177
private theorem box19941_4_gram175_checked : box19941_4_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram175_run box19941_4_gram175_left_eq box19941_4_gram175_right_eq box19941_4_gram176_checked box19941_4_gram177_checked

private def box19941_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram174_right.bind (run row19941Orientation.signs 14 0x74bab73081b2b0817081821081b2821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_4_gram178_run0 : Option (Grid 12) := box19941_4_gram178_run0Rows.map Grid.ofRows
private theorem box19941_4_gram178_run0_eq : (box19941_4_gram174_right.bind (run row19941Orientation.signs 14 0x74bab73081b2b0817081821081b2821082b381b3b253b351b051b731)) = box19941_4_gram178_run0 := by decide +kernel

private theorem box19941_4_gram178_run : box19941_4_gram174_right.bind (run row19941Orientation.signs 14 0x74bab73081b2b0817081821081b2821082b381b3b253b351b051b731) = box19941_4_gram178_run0 :=
  box19941_4_gram178_run0_eq

private def box19941_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram178_run0 0 0 4 11 (157471987160355) false).map Grid.toRows)
private def box19941_4_gram178_left : Option (Grid 12) := box19941_4_gram178_leftRows.map Grid.ofRows
private theorem box19941_4_gram178_left_eq : splitChild? row19941Orientation.signs box19941_4_gram178_run0 0 0 4 11 (157471987160355) false = box19941_4_gram178_left := by decide +kernel

private def box19941_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram178_run0 0 0 4 11 (157471987160355) true).map Grid.toRows)
private def box19941_4_gram178_right : Option (Grid 12) := box19941_4_gram178_rightRows.map Grid.ofRows
private theorem box19941_4_gram178_right_eq : splitChild? row19941Orientation.signs box19941_4_gram178_run0 0 0 4 11 (157471987160355) true = box19941_4_gram178_right := by decide +kernel

private def box19941_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram178_left.bind (run row19941Orientation.signs 5 0xa3b7b3414351a5b454b1))).map Grid.toRows)
private def box19941_4_gram179_run0 : Option (Grid 12) := box19941_4_gram179_run0Rows.map Grid.ofRows
private theorem box19941_4_gram179_run0_eq : (box19941_4_gram178_left.bind (run row19941Orientation.signs 5 0xa3b7b3414351a5b454b1)) = box19941_4_gram179_run0 := by decide +kernel

private theorem box19941_4_gram179_run : box19941_4_gram178_left.bind (run row19941Orientation.signs 5 0xa3b7b3414351a5b454b1) = box19941_4_gram179_run0 :=
  box19941_4_gram179_run0_eq

private def box19941_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram179_run0 0 0 3 11 (-42258294542581) false).map Grid.toRows)
private def box19941_4_gram179_left : Option (Grid 12) := box19941_4_gram179_leftRows.map Grid.ofRows
private theorem box19941_4_gram179_left_eq : splitChild? row19941Orientation.signs box19941_4_gram179_run0 0 0 3 11 (-42258294542581) false = box19941_4_gram179_left := by decide +kernel

private def box19941_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_4_gram179_run0 0 0 3 11 (-42258294542581) true).map Grid.toRows)
private def box19941_4_gram179_right : Option (Grid 12) := box19941_4_gram179_rightRows.map Grid.ofRows
private theorem box19941_4_gram179_right_eq : splitChild? row19941Orientation.signs box19941_4_gram179_run0 0 0 3 11 (-42258294542581) true = box19941_4_gram179_right := by decide +kernel

private def box19941_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram179_left.bind (run row19941Orientation.signs 13 0x5362635265a775a4a5b3a6536532638174baa3b7a5b381b3b731))).map Grid.toRows)
private def box19941_4_gram180_run0 : Option (Grid 12) := box19941_4_gram180_run0Rows.map Grid.ofRows
private theorem box19941_4_gram180_run0_eq : (box19941_4_gram179_left.bind (run row19941Orientation.signs 13 0x5362635265a775a4a5b3a6536532638174baa3b7a5b381b3b731)) = box19941_4_gram180_run0 := by decide +kernel

private theorem box19941_4_gram180_run : box19941_4_gram179_left.bind (run row19941Orientation.signs 13 0x5362635265a775a4a5b3a6536532638174baa3b7a5b381b3b731) = box19941_4_gram180_run0 :=
  box19941_4_gram180_run0_eq

def box19941_4_gram180 : Tree 12 := .close 13 0x5362635265a775a4a5b3a6536532638174baa3b7a5b381b3b731
private theorem box19941_4_gram180_checked : box19941_4_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_4_gram180_run (by decide +kernel)

private def box19941_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram179_right.bind (run row19941Orientation.signs 11 0x206363b260b2b682867187b382b3b683b083b253b730))).map Grid.toRows)
private def box19941_4_gram181_run0 : Option (Grid 12) := box19941_4_gram181_run0Rows.map Grid.ofRows
private theorem box19941_4_gram181_run0_eq : (box19941_4_gram179_right.bind (run row19941Orientation.signs 11 0x206363b260b2b682867187b382b3b683b083b253b730)) = box19941_4_gram181_run0 := by decide +kernel

private theorem box19941_4_gram181_run : box19941_4_gram179_right.bind (run row19941Orientation.signs 11 0x206363b260b2b682867187b382b3b683b083b253b730) = box19941_4_gram181_run0 :=
  box19941_4_gram181_run0_eq

def box19941_4_gram181 : Tree 12 := .close 11 0x206363b260b2b682867187b382b3b683b083b253b730
private theorem box19941_4_gram181_checked : box19941_4_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram179_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram181_run (by decide +kernel)

def box19941_4_gram179 : Tree 12 := .split 5 0xa3b7b3414351a5b454b1 3 11 (-42258294542581) box19941_4_gram180 box19941_4_gram181
private theorem box19941_4_gram179_checked : box19941_4_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_4_gram179_run box19941_4_gram179_left_eq box19941_4_gram179_right_eq box19941_4_gram180_checked box19941_4_gram181_checked

private def box19941_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_4_gram178_right.bind (run row19941Orientation.signs 20 0xb798b7a4b9747481b741874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0))).map Grid.toRows)
private def box19941_4_gram182_run0 : Option (Grid 12) := box19941_4_gram182_run0Rows.map Grid.ofRows
private theorem box19941_4_gram182_run0_eq : (box19941_4_gram178_right.bind (run row19941Orientation.signs 20 0xb798b7a4b9747481b741874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0)) = box19941_4_gram182_run0 := by decide +kernel

private theorem box19941_4_gram182_run : box19941_4_gram178_right.bind (run row19941Orientation.signs 20 0xb798b7a4b9747481b741874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0) = box19941_4_gram182_run0 :=
  box19941_4_gram182_run0_eq

def box19941_4_gram182 : Tree 12 := .close 20 0xb798b7a4b9747481b741874184b074bab7a4817474814081874184b0b73074bab7a47084408184b0
private theorem box19941_4_gram182_checked : box19941_4_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_4_gram182_run (by decide +kernel)

def box19941_4_gram178 : Tree 12 := .split 14 0x74bab73081b2b0817081821081b2821082b381b3b253b351b051b731 4 11 (157471987160355) box19941_4_gram179 box19941_4_gram182
private theorem box19941_4_gram178_checked : box19941_4_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram178_run box19941_4_gram178_left_eq box19941_4_gram178_right_eq box19941_4_gram179_checked box19941_4_gram182_checked

def box19941_4_gram174 : Tree 12 := .split 2 0xb083b253 1 11 (157471987160355) box19941_4_gram175 box19941_4_gram178
private theorem box19941_4_gram174_checked : box19941_4_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram168_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram174_run box19941_4_gram174_left_eq box19941_4_gram174_right_eq box19941_4_gram175_checked box19941_4_gram178_checked

def box19941_4_gram168 : Tree 12 := .split 0 0x0 3 11 (-81417349752075) box19941_4_gram169 box19941_4_gram174
private theorem box19941_4_gram168_checked : box19941_4_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram168_run box19941_4_gram168_left_eq box19941_4_gram168_right_eq box19941_4_gram169_checked box19941_4_gram174_checked

def box19941_4_gram142 : Tree 12 := .split 19 0x6120653260328230632032107253605250212130321021533210213032102153b35121303210 4 11 (110232501414865) box19941_4_gram143 box19941_4_gram168
theorem box19941_4_gram142_checked : box19941_4_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_4_gram142_run box19941_4_gram142_left_eq box19941_4_gram142_right_eq box19941_4_gram143_checked box19941_4_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
