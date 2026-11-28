module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram82_right.bind (run row8141Orientation.signs 4 0xb062607176b1b197))).map Grid.toRows)
private def box8141_13_gram114_run0 : Option (Grid 12) := box8141_13_gram114_run0Rows.map Grid.ofRows
private theorem box8141_13_gram114_run0_eq : (box8141_13_gram82_right.bind (run row8141Orientation.signs 4 0xb062607176b1b197)) = box8141_13_gram114_run0 := by decide +kernel

private theorem box8141_13_gram114_run : box8141_13_gram82_right.bind (run row8141Orientation.signs 4 0xb062607176b1b197) = box8141_13_gram114_run0 :=
  box8141_13_gram114_run0_eq

private def box8141_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram114_run0 0 0 1 7 (63542592969330) false).map Grid.toRows)
private def box8141_13_gram114_left : Option (Grid 12) := box8141_13_gram114_leftRows.map Grid.ofRows
private theorem box8141_13_gram114_left_eq : splitChild? row8141Orientation.signs box8141_13_gram114_run0 0 0 1 7 (63542592969330) false = box8141_13_gram114_left := by decide +kernel

private def box8141_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram114_run0 0 0 1 7 (63542592969330) true).map Grid.toRows)
private def box8141_13_gram114_right : Option (Grid 12) := box8141_13_gram114_rightRows.map Grid.ofRows
private theorem box8141_13_gram114_right_eq : splitChild? row8141Orientation.signs box8141_13_gram114_run0 0 0 1 7 (63542592969330) true = box8141_13_gram114_right := by decide +kernel

private def box8141_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram114_left.bind (run row8141Orientation.signs 7 0xb194b47051b8b197b07140717031))).map Grid.toRows)
private def box8141_13_gram115_run0 : Option (Grid 12) := box8141_13_gram115_run0Rows.map Grid.ofRows
private theorem box8141_13_gram115_run0_eq : (box8141_13_gram114_left.bind (run row8141Orientation.signs 7 0xb194b47051b8b197b07140717031)) = box8141_13_gram115_run0 := by decide +kernel

private theorem box8141_13_gram115_run : box8141_13_gram114_left.bind (run row8141Orientation.signs 7 0xb194b47051b8b197b07140717031) = box8141_13_gram115_run0 :=
  box8141_13_gram115_run0_eq

private def box8141_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram115_run0 0 0 1 9 (153241419878423) false).map Grid.toRows)
private def box8141_13_gram115_left : Option (Grid 12) := box8141_13_gram115_leftRows.map Grid.ofRows
private theorem box8141_13_gram115_left_eq : splitChild? row8141Orientation.signs box8141_13_gram115_run0 0 0 1 9 (153241419878423) false = box8141_13_gram115_left := by decide +kernel

private def box8141_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram115_run0 0 0 1 9 (153241419878423) true).map Grid.toRows)
private def box8141_13_gram115_right : Option (Grid 12) := box8141_13_gram115_rightRows.map Grid.ofRows
private theorem box8141_13_gram115_right_eq : splitChild? row8141Orientation.signs box8141_13_gram115_run0 0 0 1 9 (153241419878423) true = box8141_13_gram115_right := by decide +kernel

private def box8141_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram115_left.bind (run row8141Orientation.signs 23 0x92a5a285619496b782b6b276806276b16071a9b861949864724081b996b776b1b19496748764b491749150919071))).map Grid.toRows)
private def box8141_13_gram116_run0 : Option (Grid 12) := box8141_13_gram116_run0Rows.map Grid.ofRows
private theorem box8141_13_gram116_run0_eq : (box8141_13_gram115_left.bind (run row8141Orientation.signs 23 0x92a5a285619496b782b6b276806276b16071a9b861949864724081b996b776b1b19496748764b491749150919071)) = box8141_13_gram116_run0 := by decide +kernel

private theorem box8141_13_gram116_run : box8141_13_gram115_left.bind (run row8141Orientation.signs 23 0x92a5a285619496b782b6b276806276b16071a9b861949864724081b996b776b1b19496748764b491749150919071) = box8141_13_gram116_run0 :=
  box8141_13_gram116_run0_eq

private def box8141_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram116_run0 0 0 1 7 (57565876158163) false).map Grid.toRows)
private def box8141_13_gram116_left : Option (Grid 12) := box8141_13_gram116_leftRows.map Grid.ofRows
private theorem box8141_13_gram116_left_eq : splitChild? row8141Orientation.signs box8141_13_gram116_run0 0 0 1 7 (57565876158163) false = box8141_13_gram116_left := by decide +kernel

private def box8141_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram116_run0 0 0 1 7 (57565876158163) true).map Grid.toRows)
private def box8141_13_gram116_right : Option (Grid 12) := box8141_13_gram116_rightRows.map Grid.ofRows
private theorem box8141_13_gram116_right_eq : splitChild? row8141Orientation.signs box8141_13_gram116_run0 0 0 1 7 (57565876158163) true = box8141_13_gram116_right := by decide +kernel

private def box8141_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram116_left.bind (run row8141Orientation.signs 32 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a2856194967461749864876476b175b1407151909240724051b874a8509896b790b7b19782b6b2769674617487648062506276b17491b07190718071607140717031))).map Grid.toRows)
private def box8141_13_gram117_run0 : Option (Grid 12) := box8141_13_gram117_run0Rows.map Grid.ofRows
private theorem box8141_13_gram117_run0_eq : (box8141_13_gram116_left.bind (run row8141Orientation.signs 32 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a2856194967461749864876476b175b1407151909240724051b874a8509896b790b7b19782b6b2769674617487648062506276b17491b07190718071607140717031)) = box8141_13_gram117_run0 := by decide +kernel

private def box8141_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram117_run0.bind (run row8141Orientation.signs 32 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a285))).map Grid.toRows)
private def box8141_13_gram117_run32 : Option (Grid 12) := box8141_13_gram117_run32Rows.map Grid.ofRows
private theorem box8141_13_gram117_run32_eq : (box8141_13_gram117_run0.bind (run row8141Orientation.signs 32 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a285)) = box8141_13_gram117_run32 := by decide +kernel

private def box8141_13_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram117_run32.bind (run row8141Orientation.signs 6 0x905250919241902151902170))).map Grid.toRows)
private def box8141_13_gram117_run64 : Option (Grid 12) := box8141_13_gram117_run64Rows.map Grid.ofRows
private theorem box8141_13_gram117_run64_eq : (box8141_13_gram117_run32.bind (run row8141Orientation.signs 6 0x905250919241902151902170)) = box8141_13_gram117_run64 := by decide +kernel

private theorem box8141_13_gram117_run : box8141_13_gram116_left.bind (run row8141Orientation.signs 70 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a2856194967461749864876476b175b1407151909240724051b874a8509896b790b7b19782b6b2769674617487648062506276b17491b07190718071607140717031) = box8141_13_gram117_run64 :=
  run_from_eq row8141Orientation.signs 32 38 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a2856194967461749864876476b175b1407151909240724051b874a8509896b790b7b19782b6b2769674617487648062506276b17491b07190718071607140717031 box8141_13_gram117_run0_eq (run_from_eq row8141Orientation.signs 32 6 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a285 box8141_13_gram117_run32_eq (box8141_13_gram117_run64_eq))

def box8141_13_gram117 : Tree 12 := .close 70 0x9052509192419021519021707210509872b642b621b6b2a592a5a29580956174986451b28062506276b15091b471a27180716071b261217092407240a9b874a896b78276a1b5b2a57295a2856194967461749864876476b175b1407151909240724051b874a8509896b790b7b19782b6b2769674617487648062506276b17491b07190718071607140717031
private theorem box8141_13_gram117_checked : box8141_13_gram117.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram117_run (by decide +kernel)

private def box8141_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram116_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram118_run0 : Option (Grid 12) := box8141_13_gram118_run0Rows.map Grid.ofRows
private theorem box8141_13_gram118_run0_eq : (box8141_13_gram116_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram118_run0 := by decide +kernel

private theorem box8141_13_gram118_run : box8141_13_gram116_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram118_run0 :=
  box8141_13_gram118_run0_eq

def box8141_13_gram118 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram118_checked : box8141_13_gram118.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram118_run (by decide +kernel)

def box8141_13_gram116 : Tree 12 := .split 23 0x92a5a285619496b782b6b276806276b16071a9b861949864724081b996b776b1b19496748764b491749150919071 1 7 (57565876158163) box8141_13_gram117 box8141_13_gram118
private theorem box8141_13_gram116_checked : box8141_13_gram116.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram116_run box8141_13_gram116_left_eq box8141_13_gram116_right_eq box8141_13_gram117_checked box8141_13_gram118_checked

private def box8141_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram115_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram119_run0 : Option (Grid 12) := box8141_13_gram119_run0Rows.map Grid.ofRows
private theorem box8141_13_gram119_run0_eq : (box8141_13_gram115_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram119_run0 := by decide +kernel

private theorem box8141_13_gram119_run : box8141_13_gram115_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram119_run0 :=
  box8141_13_gram119_run0_eq

def box8141_13_gram119 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram119_checked : box8141_13_gram119.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram119_run (by decide +kernel)

def box8141_13_gram115 : Tree 12 := .split 7 0xb194b47051b8b197b07140717031 1 9 (153241419878423) box8141_13_gram116 box8141_13_gram119
private theorem box8141_13_gram115_checked : box8141_13_gram115.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram114_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram115_run box8141_13_gram115_left_eq box8141_13_gram115_right_eq box8141_13_gram116_checked box8141_13_gram119_checked

private def box8141_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram114_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_13_gram120_run0 : Option (Grid 12) := box8141_13_gram120_run0Rows.map Grid.ofRows
private theorem box8141_13_gram120_run0_eq : (box8141_13_gram114_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_13_gram120_run0 := by decide +kernel

private theorem box8141_13_gram120_run : box8141_13_gram114_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_13_gram120_run0 :=
  box8141_13_gram120_run0_eq

def box8141_13_gram120 : Tree 12 := .close 1 0x9071
private theorem box8141_13_gram120_checked : box8141_13_gram120.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram114_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram120_run (by decide +kernel)

def box8141_13_gram114 : Tree 12 := .split 4 0xb062607176b1b197 1 7 (63542592969330) box8141_13_gram115 box8141_13_gram120
theorem box8141_13_gram114_checked : box8141_13_gram114.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram114_run box8141_13_gram114_left_eq box8141_13_gram114_right_eq box8141_13_gram115_checked box8141_13_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
