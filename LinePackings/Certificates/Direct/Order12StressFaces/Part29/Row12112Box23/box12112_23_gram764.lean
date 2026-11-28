module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram763_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_23_gram764_run0 : Option (Grid 12) := box12112_23_gram764_run0Rows.map Grid.ofRows
private theorem box12112_23_gram764_run0_eq : (box12112_23_gram763_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_23_gram764_run0 := by decide +kernel

private theorem box12112_23_gram764_run : box12112_23_gram763_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_23_gram764_run0 :=
  box12112_23_gram764_run0_eq

private def box12112_23_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram764_run0 0 0 3 6 (89859350602758) false).map Grid.toRows)
private def box12112_23_gram764_left : Option (Grid 12) := box12112_23_gram764_leftRows.map Grid.ofRows
private theorem box12112_23_gram764_left_eq : splitChild? row12112Orientation.signs box12112_23_gram764_run0 0 0 3 6 (89859350602758) false = box12112_23_gram764_left := by decide +kernel

private def box12112_23_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram764_run0 0 0 3 6 (89859350602758) true).map Grid.toRows)
private def box12112_23_gram764_right : Option (Grid 12) := box12112_23_gram764_rightRows.map Grid.ofRows
private theorem box12112_23_gram764_right_eq : splitChild? row12112Orientation.signs box12112_23_gram764_run0 0 0 3 6 (89859350602758) true = box12112_23_gram764_right := by decide +kernel

private def box12112_23_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram764_left.bind (run row12112Orientation.signs 9 0xb263b173b37272857563b263726376836532))).map Grid.toRows)
private def box12112_23_gram765_run0 : Option (Grid 12) := box12112_23_gram765_run0Rows.map Grid.ofRows
private theorem box12112_23_gram765_run0_eq : (box12112_23_gram764_left.bind (run row12112Orientation.signs 9 0xb263b173b37272857563b263726376836532)) = box12112_23_gram765_run0 := by decide +kernel

private theorem box12112_23_gram765_run : box12112_23_gram764_left.bind (run row12112Orientation.signs 9 0xb263b173b37272857563b263726376836532) = box12112_23_gram765_run0 :=
  box12112_23_gram765_run0_eq

private def box12112_23_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram765_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram765_left : Option (Grid 12) := box12112_23_gram765_leftRows.map Grid.ofRows
private theorem box12112_23_gram765_left_eq : splitChild? row12112Orientation.signs box12112_23_gram765_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram765_left := by decide +kernel

private def box12112_23_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram765_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram765_right : Option (Grid 12) := box12112_23_gram765_rightRows.map Grid.ofRows
private theorem box12112_23_gram765_right_eq : splitChild? row12112Orientation.signs box12112_23_gram765_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram765_right := by decide +kernel

private def box12112_23_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram765_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b37272857283))).map Grid.toRows)
private def box12112_23_gram766_run0 : Option (Grid 12) := box12112_23_gram766_run0Rows.map Grid.ofRows
private theorem box12112_23_gram766_run0_eq : (box12112_23_gram765_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b37272857283)) = box12112_23_gram766_run0 := by decide +kernel

private theorem box12112_23_gram766_run : box12112_23_gram765_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b362b263b37272857283) = box12112_23_gram766_run0 :=
  box12112_23_gram766_run0_eq

private def box12112_23_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram766_run0 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram766_left : Option (Grid 12) := box12112_23_gram766_leftRows.map Grid.ofRows
private theorem box12112_23_gram766_left_eq : splitChild? row12112Orientation.signs box12112_23_gram766_run0 0 0 2 3 (38978760866757) false = box12112_23_gram766_left := by decide +kernel

private def box12112_23_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram766_run0 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram766_right : Option (Grid 12) := box12112_23_gram766_rightRows.map Grid.ofRows
private theorem box12112_23_gram766_right_eq : splitChild? row12112Orientation.signs box12112_23_gram766_run0 0 0 2 3 (38978760866757) true = box12112_23_gram766_right := by decide +kernel

private def box12112_23_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram766_left.bind (run row12112Orientation.signs 32 0x51baa165b583b873b372b362b532b132a13251322130a6b853b832b6a6b386b3b873b263b372b362a352a632a3b8a2b8a3b7a8b5a2857285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130))).map Grid.toRows)
private def box12112_23_gram767_run0 : Option (Grid 12) := box12112_23_gram767_run0Rows.map Grid.ofRows
private theorem box12112_23_gram767_run0_eq : (box12112_23_gram766_left.bind (run row12112Orientation.signs 32 0x51baa165b583b873b372b362b532b132a13251322130a6b853b832b6a6b386b3b873b263b372b362a352a632a3b8a2b8a3b7a8b5a2857285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130)) = box12112_23_gram767_run0 := by decide +kernel

private def box12112_23_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram767_run0.bind (run row12112Orientation.signs 18 0x51baa165b583b873b372b362b532b132a13251322130a6b853b832b6a6b386b3b873b263))).map Grid.toRows)
private def box12112_23_gram767_run32 : Option (Grid 12) := box12112_23_gram767_run32Rows.map Grid.ofRows
private theorem box12112_23_gram767_run32_eq : (box12112_23_gram767_run0.bind (run row12112Orientation.signs 18 0x51baa165b583b873b372b362b532b132a13251322130a6b853b832b6a6b386b3b873b263)) = box12112_23_gram767_run32 := by decide +kernel

private theorem box12112_23_gram767_run : box12112_23_gram766_left.bind (run row12112Orientation.signs 50 0x51baa165b583b873b372b362b532b132a13251322130a6b853b832b6a6b386b3b873b263b372b362a352a632a3b8a2b8a3b7a8b5a2857285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130) = box12112_23_gram767_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x51baa165b583b873b372b362b532b132a13251322130a6b853b832b6a6b386b3b873b263b372b362a352a632a3b8a2b8a3b7a8b5a2857285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130 box12112_23_gram767_run0_eq (box12112_23_gram767_run32_eq)

def box12112_23_gram767 : Tree 12 := .close 50 0x51baa165b583b873b372b362b532b132a13251322130a6b853b832b6a6b386b3b873b263b372b362a352a632a3b8a2b8a3b7a8b5a2857285b873b5637563b26376b2b372b362a7b8a8b5728572b3b873b5637563b2635163b372b3625162653261322130
private theorem box12112_23_gram767_checked : box12112_23_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram766_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram767_run (by decide +kernel)

private def box12112_23_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram766_right.bind (run row12112Orientation.signs 26 0x728572b3b263b372b362753272b3b263b3727285b263b372b36275327285b263b372b362753251327283b263b372516261322130))).map Grid.toRows)
private def box12112_23_gram768_run0 : Option (Grid 12) := box12112_23_gram768_run0Rows.map Grid.ofRows
private theorem box12112_23_gram768_run0_eq : (box12112_23_gram766_right.bind (run row12112Orientation.signs 26 0x728572b3b263b372b362753272b3b263b3727285b263b372b36275327285b263b372b362753251327283b263b372516261322130)) = box12112_23_gram768_run0 := by decide +kernel

private theorem box12112_23_gram768_run : box12112_23_gram766_right.bind (run row12112Orientation.signs 26 0x728572b3b263b372b362753272b3b263b3727285b263b372b36275327285b263b372b362753251327283b263b372516261322130) = box12112_23_gram768_run0 :=
  box12112_23_gram768_run0_eq

private def box12112_23_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram768_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram768_left : Option (Grid 12) := box12112_23_gram768_leftRows.map Grid.ofRows
private theorem box12112_23_gram768_left_eq : splitChild? row12112Orientation.signs box12112_23_gram768_run0 0 0 3 6 (78023174260863) false = box12112_23_gram768_left := by decide +kernel

private def box12112_23_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram768_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram768_right : Option (Grid 12) := box12112_23_gram768_rightRows.map Grid.ofRows
private theorem box12112_23_gram768_right_eq : splitChild? row12112Orientation.signs box12112_23_gram768_run0 0 0 3 6 (78023174260863) true = box12112_23_gram768_right := by decide +kernel

private def box12112_23_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram768_left.bind (run row12112Orientation.signs 32 0xa19491838153a1b293629271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a1528152b132713251baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_23_gram769_run0 : Option (Grid 12) := box12112_23_gram769_run0Rows.map Grid.ofRows
private theorem box12112_23_gram769_run0_eq : (box12112_23_gram768_left.bind (run row12112Orientation.signs 32 0xa19491838153a1b293629271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a1528152b132713251baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532)) = box12112_23_gram769_run0 := by decide +kernel

private def box12112_23_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram769_run0.bind (run row12112Orientation.signs 23 0xa19491838153a1b293629271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a152))).map Grid.toRows)
private def box12112_23_gram769_run32 : Option (Grid 12) := box12112_23_gram769_run32Rows.map Grid.ofRows
private theorem box12112_23_gram769_run32_eq : (box12112_23_gram769_run0.bind (run row12112Orientation.signs 23 0xa19491838153a1b293629271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a152)) = box12112_23_gram769_run32 := by decide +kernel

private theorem box12112_23_gram769_run : box12112_23_gram768_left.bind (run row12112Orientation.signs 55 0xa19491838153a1b293629271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a1528152b132713251baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532) = box12112_23_gram769_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xa19491838153a1b293629271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a1528152b132713251baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532 box12112_23_gram769_run0_eq (box12112_23_gram769_run32_eq)

def box12112_23_gram769 : Tree 12 := .close 55 0xa19491838153a1b293629271a2513251a941532151baa2b8b1a591a4a19472b3b873b563b263b3729172b362a1528152b132713251baa2b8a8b57285a19472b3b873b5637563b26376b2b3729172b362a152b1327132a2b8a8b5728572b3b873b5637563b26376b2b372b3626532
private theorem box12112_23_gram769_checked : box12112_23_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram768_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram769_run (by decide +kernel)

private def box12112_23_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram768_right.bind (run row12112Orientation.signs 17 0x51baa194b5839172a152b532b1327132513253b8a2b8a8b572b3b873b372b362b532))).map Grid.toRows)
private def box12112_23_gram770_run0 : Option (Grid 12) := box12112_23_gram770_run0Rows.map Grid.ofRows
private theorem box12112_23_gram770_run0_eq : (box12112_23_gram768_right.bind (run row12112Orientation.signs 17 0x51baa194b5839172a152b532b1327132513253b8a2b8a8b572b3b873b372b362b532)) = box12112_23_gram770_run0 := by decide +kernel

private theorem box12112_23_gram770_run : box12112_23_gram768_right.bind (run row12112Orientation.signs 17 0x51baa194b5839172a152b532b1327132513253b8a2b8a8b572b3b873b372b362b532) = box12112_23_gram770_run0 :=
  box12112_23_gram770_run0_eq

def box12112_23_gram770 : Tree 12 := .close 17 0x51baa194b5839172a152b532b1327132513253b8a2b8a8b572b3b873b372b362b532
private theorem box12112_23_gram770_checked : box12112_23_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram768_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram770_run (by decide +kernel)

def box12112_23_gram768 : Tree 12 := .split 26 0x728572b3b263b372b362753272b3b263b3727285b263b372b36275327285b263b372b362753251327283b263b372516261322130 3 6 (78023174260863) box12112_23_gram769 box12112_23_gram770
private theorem box12112_23_gram768_checked : box12112_23_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram766_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram768_run box12112_23_gram768_left_eq box12112_23_gram768_right_eq box12112_23_gram769_checked box12112_23_gram770_checked

def box12112_23_gram766 : Tree 12 := .split 9 0xb263b372b263b372b362b263b37272857283 2 3 (38978760866757) box12112_23_gram767 box12112_23_gram768
private theorem box12112_23_gram766_checked : box12112_23_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram765_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram766_run box12112_23_gram766_left_eq box12112_23_gram766_right_eq box12112_23_gram767_checked box12112_23_gram768_checked

private def box12112_23_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram765_right.bind (run row12112Orientation.signs 18 0xb283b873b263b372b36232b872b3b873b263b372b362b832b263b372b3627283b263b372))).map Grid.toRows)
private def box12112_23_gram771_run0 : Option (Grid 12) := box12112_23_gram771_run0Rows.map Grid.ofRows
private theorem box12112_23_gram771_run0_eq : (box12112_23_gram765_right.bind (run row12112Orientation.signs 18 0xb283b873b263b372b36232b872b3b873b263b372b362b832b263b372b3627283b263b372)) = box12112_23_gram771_run0 := by decide +kernel

private theorem box12112_23_gram771_run : box12112_23_gram765_right.bind (run row12112Orientation.signs 18 0xb283b873b263b372b36232b872b3b873b263b372b362b832b263b372b3627283b263b372) = box12112_23_gram771_run0 :=
  box12112_23_gram771_run0_eq

def box12112_23_gram771 : Tree 12 := .close 18 0xb283b873b263b372b36232b872b3b873b263b372b362b832b263b372b3627283b263b372
private theorem box12112_23_gram771_checked : box12112_23_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram765_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram771_run (by decide +kernel)

def box12112_23_gram765 : Tree 12 := .split 9 0xb263b173b37272857563b263726376836532 2 8 (-139903880076991) box12112_23_gram766 box12112_23_gram771
private theorem box12112_23_gram765_checked : box12112_23_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram764_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram765_run box12112_23_gram765_left_eq box12112_23_gram765_right_eq box12112_23_gram766_checked box12112_23_gram771_checked

private def box12112_23_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram764_right.bind (run row12112Orientation.signs 32 0x32b6b273b36232b6728575b382b3b583b873b563b263b372b36232b672857563b263b37276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_23_gram772_run0 : Option (Grid 12) := box12112_23_gram772_run0Rows.map Grid.ofRows
private theorem box12112_23_gram772_run0_eq : (box12112_23_gram764_right.bind (run row12112Orientation.signs 32 0x32b6b273b36232b6728575b382b3b583b873b563b263b372b36232b672857563b263b37276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532)) = box12112_23_gram772_run0 := by decide +kernel

private def box12112_23_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram772_run0.bind (run row12112Orientation.signs 1 0x32b6))).map Grid.toRows)
private def box12112_23_gram772_run32 : Option (Grid 12) := box12112_23_gram772_run32Rows.map Grid.ofRows
private theorem box12112_23_gram772_run32_eq : (box12112_23_gram772_run0.bind (run row12112Orientation.signs 1 0x32b6)) = box12112_23_gram772_run32 := by decide +kernel

private theorem box12112_23_gram772_run : box12112_23_gram764_right.bind (run row12112Orientation.signs 33 0x32b6b273b36232b6728575b382b3b583b873b563b263b372b36232b672857563b263b37276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532) = box12112_23_gram772_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x32b6b273b36232b6728575b382b3b583b873b563b263b372b36232b672857563b263b37276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532 box12112_23_gram772_run0_eq (box12112_23_gram772_run32_eq)

def box12112_23_gram772 : Tree 12 := .close 33 0x32b6b273b36232b6728575b382b3b583b873b563b263b372b36232b672857563b263b37276b3b263b372b36272857563b2637263b362b3877683b873b263b3626532
private theorem box12112_23_gram772_checked : box12112_23_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram772_run (by decide +kernel)

def box12112_23_gram764 : Tree 12 := .split 1 0xb263 3 6 (89859350602758) box12112_23_gram765 box12112_23_gram772
theorem box12112_23_gram764_checked : box12112_23_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram763_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram764_run box12112_23_gram764_left_eq box12112_23_gram764_right_eq box12112_23_gram765_checked box12112_23_gram772_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
