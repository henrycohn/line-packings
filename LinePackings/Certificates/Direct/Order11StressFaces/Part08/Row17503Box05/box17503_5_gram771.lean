module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram771_run : box17503_5_gram770_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram770_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram770_left

private def box17503_5_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram770_left 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram771_left : Option (Grid 11) := box17503_5_gram771_leftRows.map Grid.ofRows
private theorem box17503_5_gram771_left_eq : splitChild? row17503Orientation.signs box17503_5_gram770_left 0 0 1 10 (120189499548353) false = box17503_5_gram771_left := by decide +kernel

private def box17503_5_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram770_left 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram771_right : Option (Grid 11) := box17503_5_gram771_rightRows.map Grid.ofRows
private theorem box17503_5_gram771_right_eq : splitChild? row17503Orientation.signs box17503_5_gram770_left 0 0 1 10 (120189499548353) true = box17503_5_gram771_right := by decide +kernel

private def box17503_5_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram771_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_5_gram772_run0 : Option (Grid 11) := box17503_5_gram772_run0Rows.map Grid.ofRows
private theorem box17503_5_gram772_run0_eq : (box17503_5_gram771_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_5_gram772_run0 := by decide +kernel

private theorem box17503_5_gram772_run : box17503_5_gram771_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_5_gram772_run0 :=
  box17503_5_gram772_run0_eq

private def box17503_5_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram772_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram772_left : Option (Grid 11) := box17503_5_gram772_leftRows.map Grid.ofRows
private theorem box17503_5_gram772_left_eq : splitChild? row17503Orientation.signs box17503_5_gram772_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram772_left := by decide +kernel

private def box17503_5_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram772_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram772_right : Option (Grid 11) := box17503_5_gram772_rightRows.map Grid.ofRows
private theorem box17503_5_gram772_right_eq : splitChild? row17503Orientation.signs box17503_5_gram772_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram772_right := by decide +kernel

private theorem box17503_5_gram773_run : box17503_5_gram772_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram772_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram772_left

private def box17503_5_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram772_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram773_left : Option (Grid 11) := box17503_5_gram773_leftRows.map Grid.ofRows
private theorem box17503_5_gram773_left_eq : splitChild? row17503Orientation.signs box17503_5_gram772_left 0 0 1 8 (122614586246532) false = box17503_5_gram773_left := by decide +kernel

private def box17503_5_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram772_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram773_right : Option (Grid 11) := box17503_5_gram773_rightRows.map Grid.ofRows
private theorem box17503_5_gram773_right_eq : splitChild? row17503Orientation.signs box17503_5_gram772_left 0 0 1 8 (122614586246532) true = box17503_5_gram773_right := by decide +kernel

private def box17503_5_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram773_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a075a887a384a1a381a081408187318031))).map Grid.toRows)
private def box17503_5_gram774_run0 : Option (Grid 11) := box17503_5_gram774_run0Rows.map Grid.ofRows
private theorem box17503_5_gram774_run0_eq : (box17503_5_gram773_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a075a887a384a1a381a081408187318031)) = box17503_5_gram774_run0 := by decide +kernel

private def box17503_5_gram774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram774_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a0))).map Grid.toRows)
private def box17503_5_gram774_run8 : Option (Grid 11) := box17503_5_gram774_run8Rows.map Grid.ofRows
private theorem box17503_5_gram774_run8_eq : (box17503_5_gram774_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a0)) = box17503_5_gram774_run8 := by decide +kernel

private def box17503_5_gram774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram774_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187))).map Grid.toRows)
private def box17503_5_gram774_run16 : Option (Grid 11) := box17503_5_gram774_run16Rows.map Grid.ofRows
private theorem box17503_5_gram774_run16_eq : (box17503_5_gram774_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187)) = box17503_5_gram774_run16 := by decide +kernel

private def box17503_5_gram774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram774_run16.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a8718731))).map Grid.toRows)
private def box17503_5_gram774_run24 : Option (Grid 11) := box17503_5_gram774_run24Rows.map Grid.ofRows
private theorem box17503_5_gram774_run24_eq : (box17503_5_gram774_run16.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a197817481a8718731)) = box17503_5_gram774_run24 := by decide +kernel

private def box17503_5_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram774_run24.bind (run row17503Orientation.signs 3 0x21a99276a285))).map Grid.toRows)
private def box17503_5_gram774_run32 : Option (Grid 11) := box17503_5_gram774_run32Rows.map Grid.ofRows
private theorem box17503_5_gram774_run32_eq : (box17503_5_gram774_run24.bind (run row17503Orientation.signs 3 0x21a99276a285)) = box17503_5_gram774_run32 := by decide +kernel

private theorem box17503_5_gram774_run : box17503_5_gram773_left.bind (run row17503Orientation.signs 35 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a075a887a384a1a381a081408187318031) = box17503_5_gram774_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a075a887a384a1a381a081408187318031 box17503_5_gram774_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a0 box17503_5_gram774_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187 box17503_5_gram774_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a99276a28572859184a97474a197817481a8718731 box17503_5_gram774_run24_eq (box17503_5_gram774_run32_eq))))

def box17503_5_gram774 : Tree 11 := .close 35 0x21a99276a28572859184a97474a197817481a871873184a082a0a250215075a851a850a85187a087918471837083817387a1408184a075a887a384a1a381a081408187318031
private theorem box17503_5_gram774_checked : box17503_5_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram773_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram774_run (by decide +kernel)

private def box17503_5_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram773_right.bind (run row17503Orientation.signs 8 0x408184a05183a081408153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_5_gram775_run0 : Option (Grid 11) := box17503_5_gram775_run0Rows.map Grid.ofRows
private theorem box17503_5_gram775_run0_eq : (box17503_5_gram773_right.bind (run row17503Orientation.signs 8 0x408184a05183a081408153a8a08384a1a3818031)) = box17503_5_gram775_run0 := by decide +kernel

private def box17503_5_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram775_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_5_gram775_run8 : Option (Grid 11) := box17503_5_gram775_run8Rows.map Grid.ofRows
private theorem box17503_5_gram775_run8_eq : (box17503_5_gram775_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_5_gram775_run8 := by decide +kernel

private theorem box17503_5_gram775_run : box17503_5_gram773_right.bind (run row17503Orientation.signs 10 0x408184a05183a081408153a8a08384a1a3818031) = box17503_5_gram775_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a05183a081408153a8a08384a1a3818031 box17503_5_gram775_run0_eq (box17503_5_gram775_run8_eq)

private def box17503_5_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram775_run8 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram775_left : Option (Grid 11) := box17503_5_gram775_leftRows.map Grid.ofRows
private theorem box17503_5_gram775_left_eq : splitChild? row17503Orientation.signs box17503_5_gram775_run8 0 0 1 10 (107421595418691) false = box17503_5_gram775_left := by decide +kernel

private def box17503_5_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram775_run8 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram775_right : Option (Grid 11) := box17503_5_gram775_rightRows.map Grid.ofRows
private theorem box17503_5_gram775_right_eq : splitChild? row17503Orientation.signs box17503_5_gram775_run8 0 0 1 10 (107421595418691) true = box17503_5_gram775_right := by decide +kernel

private def box17503_5_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram775_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a25175a853a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_5_gram776_run0 : Option (Grid 11) := box17503_5_gram776_run0Rows.map Grid.ofRows
private theorem box17503_5_gram776_run0_eq : (box17503_5_gram775_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a25175a853a851a887a384a1a381a081a371)) = box17503_5_gram776_run0 := by decide +kernel

private def box17503_5_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram776_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a251))).map Grid.toRows)
private def box17503_5_gram776_run8 : Option (Grid 11) := box17503_5_gram776_run8Rows.map Grid.ofRows
private theorem box17503_5_gram776_run8_eq : (box17503_5_gram776_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a251)) = box17503_5_gram776_run8 := by decide +kernel

private def box17503_5_gram776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram776_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a0))).map Grid.toRows)
private def box17503_5_gram776_run16 : Option (Grid 11) := box17503_5_gram776_run16Rows.map Grid.ofRows
private theorem box17503_5_gram776_run16_eq : (box17503_5_gram776_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859184954354a197819381438184a082a0)) = box17503_5_gram776_run16 := by decide +kernel

private def box17503_5_gram776_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram776_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592857285))).map Grid.toRows)
private def box17503_5_gram776_run24 : Option (Grid 11) := box17503_5_gram776_run24Rows.map Grid.ofRows
private theorem box17503_5_gram776_run24_eq : (box17503_5_gram776_run16.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592857285)) = box17503_5_gram776_run24 := by decide +kernel

private theorem box17503_5_gram776_run : box17503_5_gram775_left.bind (run row17503Orientation.signs 31 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a25175a853a851a887a384a1a381a081a371) = box17503_5_gram776_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a25175a853a851a887a384a1a381a081a371 box17503_5_gram776_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a251 box17503_5_gram776_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a285928572859184954354a197819381438184a082a0 box17503_5_gram776_run16_eq (box17503_5_gram776_run24_eq)))

def box17503_5_gram776 : Tree 11 := .close 31 0x21a7219772969276a285928572859184954354a197819381438184a082a05187a0879184718387a175a14081a25175a853a851a887a384a1a381a081a371
private theorem box17503_5_gram776_checked : box17503_5_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram775_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram776_run (by decide +kernel)

private def box17503_5_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram775_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081a251904175a851a8918487a384a1a371))).map Grid.toRows)
private def box17503_5_gram777_run0 : Option (Grid 11) := box17503_5_gram777_run0Rows.map Grid.ofRows
private theorem box17503_5_gram777_run0_eq : (box17503_5_gram775_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081a251904175a851a8918487a384a1a371)) = box17503_5_gram777_run0 := by decide +kernel

private def box17503_5_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram777_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081))).map Grid.toRows)
private def box17503_5_gram777_run8 : Option (Grid 11) := box17503_5_gram777_run8Rows.map Grid.ofRows
private theorem box17503_5_gram777_run8_eq : (box17503_5_gram777_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081)) = box17503_5_gram777_run8 := by decide +kernel

private def box17503_5_gram777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram777_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a1))).map Grid.toRows)
private def box17503_5_gram777_run16 : Option (Grid 11) := box17503_5_gram777_run16Rows.map Grid.ofRows
private theorem box17503_5_gram777_run16_eq : (box17503_5_gram777_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a1)) = box17503_5_gram777_run16 := by decide +kernel

private def box17503_5_gram777_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram777_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a9))).map Grid.toRows)
private def box17503_5_gram777_run24 : Option (Grid 11) := box17503_5_gram777_run24Rows.map Grid.ofRows
private theorem box17503_5_gram777_run24_eq : (box17503_5_gram777_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92150212130321021a9)) = box17503_5_gram777_run24 := by decide +kernel

private theorem box17503_5_gram777_run : box17503_5_gram775_right.bind (run row17503Orientation.signs 32 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081a251904175a851a8918487a384a1a371) = box17503_5_gram777_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081a251904175a851a8918487a384a1a371 box17503_5_gram777_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081 box17503_5_gram777_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a1 box17503_5_gram777_run16_eq (box17503_5_gram777_run24_eq)))

def box17503_5_gram777 : Tree 11 := .close 32 0x905295a192a1a92150212130321021a951879276a28572859084a97475a174a19781748184a082a050a8a08787a14081a251904175a851a8918487a384a1a371
private theorem box17503_5_gram777_checked : box17503_5_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram775_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram777_run (by decide +kernel)

def box17503_5_gram775 : Tree 11 := .split 10 0x408184a05183a081408153a8a08384a1a3818031 1 10 (107421595418691) box17503_5_gram776 box17503_5_gram777
private theorem box17503_5_gram775_checked : box17503_5_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram773_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram775_run box17503_5_gram775_left_eq box17503_5_gram775_right_eq box17503_5_gram776_checked box17503_5_gram777_checked

def box17503_5_gram773 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram774 box17503_5_gram775
private theorem box17503_5_gram773_checked : box17503_5_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram772_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram773_run box17503_5_gram773_left_eq box17503_5_gram773_right_eq box17503_5_gram774_checked box17503_5_gram775_checked

private def box17503_5_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram772_right.bind (run row17503Orientation.signs 4 0x40a153a8a083a381))).map Grid.toRows)
private def box17503_5_gram778_run0 : Option (Grid 11) := box17503_5_gram778_run0Rows.map Grid.ofRows
private theorem box17503_5_gram778_run0_eq : (box17503_5_gram772_right.bind (run row17503Orientation.signs 4 0x40a153a8a083a381)) = box17503_5_gram778_run0 := by decide +kernel

private theorem box17503_5_gram778_run : box17503_5_gram772_right.bind (run row17503Orientation.signs 4 0x40a153a8a083a381) = box17503_5_gram778_run0 :=
  box17503_5_gram778_run0_eq

private def box17503_5_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram778_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram778_left : Option (Grid 11) := box17503_5_gram778_leftRows.map Grid.ofRows
private theorem box17503_5_gram778_left_eq : splitChild? row17503Orientation.signs box17503_5_gram778_run0 0 0 1 8 (122614586246532) false = box17503_5_gram778_left := by decide +kernel

private def box17503_5_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram778_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram778_right : Option (Grid 11) := box17503_5_gram778_rightRows.map Grid.ofRows
private theorem box17503_5_gram778_right_eq : splitChild? row17503Orientation.signs box17503_5_gram778_run0 0 0 1 8 (122614586246532) true = box17503_5_gram778_right := by decide +kernel

private def box17503_5_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram778_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731))).map Grid.toRows)
private def box17503_5_gram779_run0 : Option (Grid 11) := box17503_5_gram779_run0Rows.map Grid.ofRows
private theorem box17503_5_gram779_run0_eq : (box17503_5_gram778_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731)) = box17503_5_gram779_run0 := by decide +kernel

private theorem box17503_5_gram779_run : box17503_5_gram778_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731) = box17503_5_gram779_run0 :=
  box17503_5_gram779_run0_eq

def box17503_5_gram779 : Tree 11 := .close 6 0x87a1873171a887a3a3818731
private theorem box17503_5_gram779_checked : box17503_5_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram778_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram779_run (by decide +kernel)

private def box17503_5_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram778_right.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a193814081a25151a89184518384a1a0818031))).map Grid.toRows)
private def box17503_5_gram780_run0 : Option (Grid 11) := box17503_5_gram780_run0Rows.map Grid.ofRows
private theorem box17503_5_gram780_run0_eq : (box17503_5_gram778_right.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a193814081a25151a89184518384a1a0818031)) = box17503_5_gram780_run0 := by decide +kernel

private def box17503_5_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram780_run0.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a19381))).map Grid.toRows)
private def box17503_5_gram780_run8 : Option (Grid 11) := box17503_5_gram780_run8Rows.map Grid.ofRows
private theorem box17503_5_gram780_run8_eq : (box17503_5_gram780_run0.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a19381)) = box17503_5_gram780_run8 := by decide +kernel

private def box17503_5_gram780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram780_run8.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a0))).map Grid.toRows)
private def box17503_5_gram780_run16 : Option (Grid 11) := box17503_5_gram780_run16Rows.map Grid.ofRows
private theorem box17503_5_gram780_run16_eq : (box17503_5_gram780_run8.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a0)) = box17503_5_gram780_run16 := by decide +kernel

private def box17503_5_gram780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram780_run16.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_5_gram780_run24 : Option (Grid 11) := box17503_5_gram780_run24Rows.map Grid.ofRows
private theorem box17503_5_gram780_run24_eq : (box17503_5_gram780_run16.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285)) = box17503_5_gram780_run24 := by decide +kernel

private def box17503_5_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram780_run24.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130))).map Grid.toRows)
private def box17503_5_gram780_run32 : Option (Grid 11) := box17503_5_gram780_run32Rows.map Grid.ofRows
private theorem box17503_5_gram780_run32_eq : (box17503_5_gram780_run24.bind (run row17503Orientation.signs 8 0x4298a08787a575a192a175a272a12130)) = box17503_5_gram780_run32 := by decide +kernel

private theorem box17503_5_gram780_run : box17503_5_gram778_right.bind (run row17503Orientation.signs 40 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a193814081a25151a89184518384a1a0818031) = box17503_5_gram780_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a193814081a25151a89184518384a1a0818031 box17503_5_gram780_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a19381 box17503_5_gram780_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a0 box17503_5_gram780_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285 box17503_5_gram780_run24_eq (box17503_5_gram780_run32_eq))))

private def box17503_5_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram780_run32 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram780_left : Option (Grid 11) := box17503_5_gram780_leftRows.map Grid.ofRows
private theorem box17503_5_gram780_left_eq : splitChild? row17503Orientation.signs box17503_5_gram780_run32 0 0 8 10 (-56349978900045) false = box17503_5_gram780_left := by decide +kernel

private def box17503_5_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram780_run32 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram780_right : Option (Grid 11) := box17503_5_gram780_rightRows.map Grid.ofRows
private theorem box17503_5_gram780_right_eq : splitChild? row17503Orientation.signs box17503_5_gram780_run32 0 0 8 10 (-56349978900045) true = box17503_5_gram780_right := by decide +kernel

private def box17503_5_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram780_left.bind (run row17503Orientation.signs 8 0x9276728597a49243a98287a174a192a142a1a9814381745182a042a021a0))).map Grid.toRows)
private def box17503_5_gram781_run0 : Option (Grid 11) := box17503_5_gram781_run0Rows.map Grid.ofRows
private theorem box17503_5_gram781_run0_eq : (box17503_5_gram780_left.bind (run row17503Orientation.signs 8 0x9276728597a49243a98287a174a192a142a1a9814381745182a042a021a0)) = box17503_5_gram781_run0 := by decide +kernel

private def box17503_5_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram781_run0.bind (run row17503Orientation.signs 7 0x9276728597a49243a98287a174a1))).map Grid.toRows)
private def box17503_5_gram781_run8 : Option (Grid 11) := box17503_5_gram781_run8Rows.map Grid.ofRows
private theorem box17503_5_gram781_run8_eq : (box17503_5_gram781_run0.bind (run row17503Orientation.signs 7 0x9276728597a49243a98287a174a1)) = box17503_5_gram781_run8 := by decide +kernel

private theorem box17503_5_gram781_run : box17503_5_gram780_left.bind (run row17503Orientation.signs 15 0x9276728597a49243a98287a174a192a142a1a9814381745182a042a021a0) = box17503_5_gram781_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9276728597a49243a98287a174a192a142a1a9814381745182a042a021a0 box17503_5_gram781_run0_eq (box17503_5_gram781_run8_eq)

def box17503_5_gram781 : Tree 11 := .close 15 0x9276728597a49243a98287a174a192a142a1a9814381745182a042a021a0
private theorem box17503_5_gram781_checked : box17503_5_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram780_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram781_run (by decide +kernel)

private def box17503_5_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram780_right.bind (run row17503Orientation.signs 8 0x927697a49243a98274a192a1a9814381745184a042a021a0))).map Grid.toRows)
private def box17503_5_gram782_run0 : Option (Grid 11) := box17503_5_gram782_run0Rows.map Grid.ofRows
private theorem box17503_5_gram782_run0_eq : (box17503_5_gram780_right.bind (run row17503Orientation.signs 8 0x927697a49243a98274a192a1a9814381745184a042a021a0)) = box17503_5_gram782_run0 := by decide +kernel

private def box17503_5_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram782_run0.bind (run row17503Orientation.signs 4 0x927697a49243a982))).map Grid.toRows)
private def box17503_5_gram782_run8 : Option (Grid 11) := box17503_5_gram782_run8Rows.map Grid.ofRows
private theorem box17503_5_gram782_run8_eq : (box17503_5_gram782_run0.bind (run row17503Orientation.signs 4 0x927697a49243a982)) = box17503_5_gram782_run8 := by decide +kernel

private theorem box17503_5_gram782_run : box17503_5_gram780_right.bind (run row17503Orientation.signs 12 0x927697a49243a98274a192a1a9814381745184a042a021a0) = box17503_5_gram782_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a49243a98274a192a1a9814381745184a042a021a0 box17503_5_gram782_run0_eq (box17503_5_gram782_run8_eq)

def box17503_5_gram782 : Tree 11 := .close 12 0x927697a49243a98274a192a1a9814381745184a042a021a0
private theorem box17503_5_gram782_checked : box17503_5_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram780_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram782_run (by decide +kernel)

def box17503_5_gram780 : Tree 11 := .split 40 0x4298a08787a575a192a175a272a12130a28582a03280a28582a0a28582a0a285918484a082a0a28582a0a285408184a082a0a28582a0a28582a054a182a193814081a25151a89184518384a1a0818031 8 10 (-56349978900045) box17503_5_gram781 box17503_5_gram782
private theorem box17503_5_gram780_checked : box17503_5_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram778_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram780_run box17503_5_gram780_left_eq box17503_5_gram780_right_eq box17503_5_gram781_checked box17503_5_gram782_checked

def box17503_5_gram778 : Tree 11 := .split 4 0x40a153a8a083a381 1 8 (122614586246532) box17503_5_gram779 box17503_5_gram780
private theorem box17503_5_gram778_checked : box17503_5_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram772_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram778_run box17503_5_gram778_left_eq box17503_5_gram778_right_eq box17503_5_gram779_checked box17503_5_gram780_checked

def box17503_5_gram772 : Tree 11 := .split 1 0xa371 8 10 (-69117883029707) box17503_5_gram773 box17503_5_gram778
private theorem box17503_5_gram772_checked : box17503_5_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram771_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram772_run box17503_5_gram772_left_eq box17503_5_gram772_right_eq box17503_5_gram773_checked box17503_5_gram778_checked

private def box17503_5_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram771_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_5_gram783_run0 : Option (Grid 11) := box17503_5_gram783_run0Rows.map Grid.ofRows
private theorem box17503_5_gram783_run0_eq : (box17503_5_gram771_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_5_gram783_run0 := by decide +kernel

private theorem box17503_5_gram783_run : box17503_5_gram771_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_5_gram783_run0 :=
  box17503_5_gram783_run0_eq

private def box17503_5_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram783_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram783_left : Option (Grid 11) := box17503_5_gram783_leftRows.map Grid.ofRows
private theorem box17503_5_gram783_left_eq : splitChild? row17503Orientation.signs box17503_5_gram783_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram783_left := by decide +kernel

private def box17503_5_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram783_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram783_right : Option (Grid 11) := box17503_5_gram783_rightRows.map Grid.ofRows
private theorem box17503_5_gram783_right_eq : splitChild? row17503Orientation.signs box17503_5_gram783_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram783_right := by decide +kernel

private theorem box17503_5_gram784_run : box17503_5_gram783_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram783_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram783_left

private def box17503_5_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram783_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram784_left : Option (Grid 11) := box17503_5_gram784_leftRows.map Grid.ofRows
private theorem box17503_5_gram784_left_eq : splitChild? row17503Orientation.signs box17503_5_gram783_left 0 0 1 8 (122614586246532) false = box17503_5_gram784_left := by decide +kernel

private def box17503_5_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram783_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram784_right : Option (Grid 11) := box17503_5_gram784_rightRows.map Grid.ofRows
private theorem box17503_5_gram784_right_eq : splitChild? row17503Orientation.signs box17503_5_gram783_left 0 0 1 8 (122614586246532) true = box17503_5_gram784_right := by decide +kernel

private def box17503_5_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram784_left.bind (run row17503Orientation.signs 8 0x40819041918484a0a081408187318031))).map Grid.toRows)
private def box17503_5_gram785_run0 : Option (Grid 11) := box17503_5_gram785_run0Rows.map Grid.ofRows
private theorem box17503_5_gram785_run0_eq : (box17503_5_gram784_left.bind (run row17503Orientation.signs 8 0x40819041918484a0a081408187318031)) = box17503_5_gram785_run0 := by decide +kernel

private theorem box17503_5_gram785_run : box17503_5_gram784_left.bind (run row17503Orientation.signs 8 0x40819041918484a0a081408187318031) = box17503_5_gram785_run0 :=
  box17503_5_gram785_run0_eq

private def box17503_5_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram785_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram785_left : Option (Grid 11) := box17503_5_gram785_leftRows.map Grid.ofRows
private theorem box17503_5_gram785_left_eq : splitChild? row17503Orientation.signs box17503_5_gram785_run0 0 0 1 10 (132957403678015) false = box17503_5_gram785_left := by decide +kernel

private def box17503_5_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram785_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram785_right : Option (Grid 11) := box17503_5_gram785_rightRows.map Grid.ofRows
private theorem box17503_5_gram785_right_eq : splitChild? row17503Orientation.signs box17503_5_gram785_run0 0 0 1 10 (132957403678015) true = box17503_5_gram785_right := by decide +kernel

private def box17503_5_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram785_left.bind (run row17503Orientation.signs 8 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a14081a25184a075a851a887a3a381a081))).map Grid.toRows)
private def box17503_5_gram786_run0 : Option (Grid 11) := box17503_5_gram786_run0Rows.map Grid.ofRows
private theorem box17503_5_gram786_run0_eq : (box17503_5_gram785_left.bind (run row17503Orientation.signs 8 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a14081a25184a075a851a887a3a381a081)) = box17503_5_gram786_run0 := by decide +kernel

private def box17503_5_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram786_run0.bind (run row17503Orientation.signs 8 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a1))).map Grid.toRows)
private def box17503_5_gram786_run8 : Option (Grid 11) := box17503_5_gram786_run8Rows.map Grid.ofRows
private theorem box17503_5_gram786_run8_eq : (box17503_5_gram786_run0.bind (run row17503Orientation.signs 8 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a1)) = box17503_5_gram786_run8 := by decide +kernel

private def box17503_5_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram786_run8.bind (run row17503Orientation.signs 8 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187))).map Grid.toRows)
private def box17503_5_gram786_run16 : Option (Grid 11) := box17503_5_gram786_run16Rows.map Grid.ofRows
private theorem box17503_5_gram786_run16_eq : (box17503_5_gram786_run8.bind (run row17503Orientation.signs 8 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187)) = box17503_5_gram786_run16 := by decide +kernel

private def box17503_5_gram786_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram786_run16.bind (run row17503Orientation.signs 8 0x905292319580324050a8a087429692769184908497819381))).map Grid.toRows)
private def box17503_5_gram786_run24 : Option (Grid 11) := box17503_5_gram786_run24Rows.map Grid.ofRows
private theorem box17503_5_gram786_run24_eq : (box17503_5_gram786_run16.bind (run row17503Orientation.signs 8 0x905292319580324050a8a087429692769184908497819381)) = box17503_5_gram786_run24 := by decide +kernel

private def box17503_5_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram786_run24.bind (run row17503Orientation.signs 4 0x9052923195803240))).map Grid.toRows)
private def box17503_5_gram786_run32 : Option (Grid 11) := box17503_5_gram786_run32Rows.map Grid.ofRows
private theorem box17503_5_gram786_run32_eq : (box17503_5_gram786_run24.bind (run row17503Orientation.signs 4 0x9052923195803240)) = box17503_5_gram786_run32 := by decide +kernel

private theorem box17503_5_gram786_run : box17503_5_gram785_left.bind (run row17503Orientation.signs 36 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a14081a25184a075a851a887a3a381a081) = box17503_5_gram786_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a14081a25184a075a851a887a3a381a081 box17503_5_gram786_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a1 box17503_5_gram786_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187 box17503_5_gram786_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905292319580324050a8a087429692769184908497819381 box17503_5_gram786_run24_eq (box17503_5_gram786_run32_eq))))

def box17503_5_gram786 : Tree 11 := .close 36 0x905292319580324050a8a0874296927691849084978193814381408172514251873184a075a85187a08791847183708350a287a175a154a14081a25184a075a851a887a3a381a081
private theorem box17503_5_gram786_checked : box17503_5_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram785_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram786_run (by decide +kernel)

private def box17503_5_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram785_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram787_run0 : Option (Grid 11) := box17503_5_gram787_run0Rows.map Grid.ofRows
private theorem box17503_5_gram787_run0_eq : (box17503_5_gram785_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram787_run0 := by decide +kernel

private theorem box17503_5_gram787_run : box17503_5_gram785_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram787_run0 :=
  box17503_5_gram787_run0_eq

private def box17503_5_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram787_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram787_left : Option (Grid 11) := box17503_5_gram787_leftRows.map Grid.ofRows
private theorem box17503_5_gram787_left_eq : splitChild? row17503Orientation.signs box17503_5_gram787_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram787_left := by decide +kernel

private def box17503_5_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram787_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram787_right : Option (Grid 11) := box17503_5_gram787_rightRows.map Grid.ofRows
private theorem box17503_5_gram787_right_eq : splitChild? row17503Orientation.signs box17503_5_gram787_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram787_right := by decide +kernel

private def box17503_5_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram787_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928572859543978174819381438182a042a075a8918487a154a1a25184a053a851a887a3a381))).map Grid.toRows)
private def box17503_5_gram788_run0 : Option (Grid 11) := box17503_5_gram788_run0Rows.map Grid.ofRows
private theorem box17503_5_gram788_run0_eq : (box17503_5_gram787_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928572859543978174819381438182a042a075a8918487a154a1a25184a053a851a887a3a381)) = box17503_5_gram788_run0 := by decide +kernel

private def box17503_5_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram788_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928572859543978174819381438182a042a075a89184))).map Grid.toRows)
private def box17503_5_gram788_run8 : Option (Grid 11) := box17503_5_gram788_run8Rows.map Grid.ofRows
private theorem box17503_5_gram788_run8_eq : (box17503_5_gram788_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928572859543978174819381438182a042a075a89184)) = box17503_5_gram788_run8 := by decide +kernel

private def box17503_5_gram788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram788_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928572859543))).map Grid.toRows)
private def box17503_5_gram788_run16 : Option (Grid 11) := box17503_5_gram788_run16Rows.map Grid.ofRows
private theorem box17503_5_gram788_run16_eq : (box17503_5_gram788_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928572859543)) = box17503_5_gram788_run16 := by decide +kernel

private def box17503_5_gram788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram788_run16.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_5_gram788_run24 : Option (Grid 11) := box17503_5_gram788_run24Rows.map Grid.ofRows
private theorem box17503_5_gram788_run24_eq : (box17503_5_gram788_run16.bind (run row17503Orientation.signs 1 0x4298)) = box17503_5_gram788_run24 := by decide +kernel

private theorem box17503_5_gram788_run : box17503_5_gram787_left.bind (run row17503Orientation.signs 25 0x429882a742a772969276a285928572859543978174819381438182a042a075a8918487a154a1a25184a053a851a887a3a381) = box17503_5_gram788_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x429882a742a772969276a285928572859543978174819381438182a042a075a8918487a154a1a25184a053a851a887a3a381 box17503_5_gram788_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a742a772969276a285928572859543978174819381438182a042a075a89184 box17503_5_gram788_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a742a772969276a285928572859543 box17503_5_gram788_run16_eq (box17503_5_gram788_run24_eq)))

def box17503_5_gram788 : Tree 11 := .close 25 0x429882a742a772969276a285928572859543978174819381438182a042a075a8918487a154a1a25184a053a851a887a3a381
private theorem box17503_5_gram788_checked : box17503_5_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram787_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram788_run (by decide +kernel)

private def box17503_5_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram787_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908484a082a09580a25050a89084a081408184a0))).map Grid.toRows)
private def box17503_5_gram789_run0 : Option (Grid 11) := box17503_5_gram789_run0Rows.map Grid.ofRows
private theorem box17503_5_gram789_run0_eq : (box17503_5_gram787_right.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908484a082a09580a25050a89084a081408184a0)) = box17503_5_gram789_run0 := by decide +kernel

private def box17503_5_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram789_run0.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908484a0))).map Grid.toRows)
private def box17503_5_gram789_run8 : Option (Grid 11) := box17503_5_gram789_run8Rows.map Grid.ofRows
private theorem box17503_5_gram789_run8_eq : (box17503_5_gram789_run0.bind (run row17503Orientation.signs 8 0x905292a1a98121a0a2859184908484a0)) = box17503_5_gram789_run8 := by decide +kernel

private theorem box17503_5_gram789_run : box17503_5_gram787_right.bind (run row17503Orientation.signs 16 0x905292a1a98121a0a2859184908484a082a09580a25050a89084a081408184a0) = box17503_5_gram789_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292a1a98121a0a2859184908484a082a09580a25050a89084a081408184a0 box17503_5_gram789_run0_eq (box17503_5_gram789_run8_eq)

def box17503_5_gram789 : Tree 11 := .close 16 0x905292a1a98121a0a2859184908484a082a09580a25050a89084a081408184a0
private theorem box17503_5_gram789_checked : box17503_5_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram787_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram789_run (by decide +kernel)

def box17503_5_gram787 : Tree 11 := .split 1 0xa041 8 10 (-81885787159369) box17503_5_gram788 box17503_5_gram789
private theorem box17503_5_gram787_checked : box17503_5_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram785_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram787_run box17503_5_gram787_left_eq box17503_5_gram787_right_eq box17503_5_gram788_checked box17503_5_gram789_checked

def box17503_5_gram785 : Tree 11 := .split 8 0x40819041918484a0a081408187318031 1 10 (132957403678015) box17503_5_gram786 box17503_5_gram787
private theorem box17503_5_gram785_checked : box17503_5_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram784_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram785_run box17503_5_gram785_left_eq box17503_5_gram785_right_eq box17503_5_gram786_checked box17503_5_gram787_checked

private def box17503_5_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram784_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram790_run0 : Option (Grid 11) := box17503_5_gram790_run0Rows.map Grid.ofRows
private theorem box17503_5_gram790_run0_eq : (box17503_5_gram784_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram790_run0 := by decide +kernel

private theorem box17503_5_gram790_run : box17503_5_gram784_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram790_run0 :=
  box17503_5_gram790_run0_eq

private def box17503_5_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram790_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram790_left : Option (Grid 11) := box17503_5_gram790_leftRows.map Grid.ofRows
private theorem box17503_5_gram790_left_eq : splitChild? row17503Orientation.signs box17503_5_gram790_run0 0 0 1 10 (132957403678015) false = box17503_5_gram790_left := by decide +kernel

private def box17503_5_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram790_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram790_right : Option (Grid 11) := box17503_5_gram790_rightRows.map Grid.ofRows
private theorem box17503_5_gram790_right_eq : splitChild? row17503Orientation.signs box17503_5_gram790_run0 0 0 1 10 (132957403678015) true = box17503_5_gram790_right := by decide +kernel

private def box17503_5_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram790_left.bind (run row17503Orientation.signs 3 0xa25151a8a371))).map Grid.toRows)
private def box17503_5_gram791_run0 : Option (Grid 11) := box17503_5_gram791_run0Rows.map Grid.ofRows
private theorem box17503_5_gram791_run0_eq : (box17503_5_gram790_left.bind (run row17503Orientation.signs 3 0xa25151a8a371)) = box17503_5_gram791_run0 := by decide +kernel

private theorem box17503_5_gram791_run : box17503_5_gram790_left.bind (run row17503Orientation.signs 3 0xa25151a8a371) = box17503_5_gram791_run0 :=
  box17503_5_gram791_run0_eq

private def box17503_5_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram791_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram791_left : Option (Grid 11) := box17503_5_gram791_leftRows.map Grid.ofRows
private theorem box17503_5_gram791_left_eq : splitChild? row17503Orientation.signs box17503_5_gram791_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram791_left := by decide +kernel

private def box17503_5_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram791_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram791_right : Option (Grid 11) := box17503_5_gram791_rightRows.map Grid.ofRows
private theorem box17503_5_gram791_right_eq : splitChild? row17503Orientation.signs box17503_5_gram791_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram791_right := by decide +kernel

private def box17503_5_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram791_left.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a14081a25151a882a587a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram792_run0 : Option (Grid 11) := box17503_5_gram792_run0Rows.map Grid.ofRows
private theorem box17503_5_gram792_run0_eq : (box17503_5_gram791_left.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a14081a25151a882a587a384a1a381a081)) = box17503_5_gram792_run0 := by decide +kernel

private def box17503_5_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram792_run0.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a1))).map Grid.toRows)
private def box17503_5_gram792_run8 : Option (Grid 11) := box17503_5_gram792_run8Rows.map Grid.ofRows
private theorem box17503_5_gram792_run8_eq : (box17503_5_gram792_run0.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a1)) = box17503_5_gram792_run8 := by decide +kernel

private def box17503_5_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram792_run8.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0))).map Grid.toRows)
private def box17503_5_gram792_run16 : Option (Grid 11) := box17503_5_gram792_run16Rows.map Grid.ofRows
private theorem box17503_5_gram792_run16_eq : (box17503_5_gram792_run8.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0)) = box17503_5_gram792_run16 := by decide +kernel

private def box17503_5_gram792_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram792_run16.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a1))).map Grid.toRows)
private def box17503_5_gram792_run24 : Option (Grid 11) := box17503_5_gram792_run24Rows.map Grid.ofRows
private theorem box17503_5_gram792_run24_eq : (box17503_5_gram792_run16.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a1)) = box17503_5_gram792_run24 := by decide +kernel

private def box17503_5_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram792_run24.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a03210))).map Grid.toRows)
private def box17503_5_gram792_run32 : Option (Grid 11) := box17503_5_gram792_run32Rows.map Grid.ofRows
private theorem box17503_5_gram792_run32_eq : (box17503_5_gram792_run24.bind (run row17503Orientation.signs 8 0xa942a93292a142a19381a941a32121a03210)) = box17503_5_gram792_run32 := by decide +kernel

private def box17503_5_gram792_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram792_run32.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_5_gram792_run40 : Option (Grid 11) := box17503_5_gram792_run40Rows.map Grid.ofRows
private theorem box17503_5_gram792_run40_eq : (box17503_5_gram792_run32.bind (run row17503Orientation.signs 1 0xa942)) = box17503_5_gram792_run40 := by decide +kernel

private theorem box17503_5_gram792_run : box17503_5_gram791_left.bind (run row17503Orientation.signs 41 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a14081a25151a882a587a384a1a381a081) = box17503_5_gram792_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a14081a25151a882a587a384a1a381a081 box17503_5_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a1 box17503_5_gram792_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0 box17503_5_gram792_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a1 box17503_5_gram792_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa942a93292a142a19381a941a32121a03210 box17503_5_gram792_run32_eq (box17503_5_gram792_run40_eq)))))

def box17503_5_gram792 : Tree 11 := .close 41 0xa942a93292a142a19381a941a32121a032104298a28521a4829491a24298927692a172a142a1a981978121a0a28582a042a0a28571a4918474a1748184a082a087a14081a25151a882a587a384a1a381a081
private theorem box17503_5_gram792_checked : box17503_5_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram791_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram792_run (by decide +kernel)

private def box17503_5_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram791_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram793_run0 : Option (Grid 11) := box17503_5_gram793_run0Rows.map Grid.ofRows
private theorem box17503_5_gram793_run0_eq : (box17503_5_gram791_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081)) = box17503_5_gram793_run0 := by decide +kernel

private def box17503_5_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram793_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a0))).map Grid.toRows)
private def box17503_5_gram793_run8 : Option (Grid 11) := box17503_5_gram793_run8Rows.map Grid.ofRows
private theorem box17503_5_gram793_run8_eq : (box17503_5_gram793_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a0)) = box17503_5_gram793_run8 := by decide +kernel

private def box17503_5_gram793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram793_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a1978174819381438184a0))).map Grid.toRows)
private def box17503_5_gram793_run16 : Option (Grid 11) := box17503_5_gram793_run16Rows.map Grid.ofRows
private theorem box17503_5_gram793_run16_eq : (box17503_5_gram793_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28592857285954374a1978174819381438184a0)) = box17503_5_gram793_run16 := by decide +kernel

private def box17503_5_gram793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram793_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_5_gram793_run24 : Option (Grid 11) := box17503_5_gram793_run24Rows.map Grid.ofRows
private theorem box17503_5_gram793_run24_eq : (box17503_5_gram793_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_5_gram793_run24 := by decide +kernel

private theorem box17503_5_gram793_run : box17503_5_gram791_right.bind (run row17503Orientation.signs 31 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081) = box17503_5_gram793_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081 box17503_5_gram793_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a0 box17503_5_gram793_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a28592857285954374a1978174819381438184a0 box17503_5_gram793_run16_eq (box17503_5_gram793_run24_eq)))

def box17503_5_gram793 : Tree 11 := .close 31 0x429882a742a772969276a28592857285954374a1978174819381438184a082a042a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081
private theorem box17503_5_gram793_checked : box17503_5_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram791_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram793_run (by decide +kernel)

def box17503_5_gram791 : Tree 11 := .split 3 0xa25151a8a371 8 10 (-81885787159369) box17503_5_gram792 box17503_5_gram793
private theorem box17503_5_gram791_checked : box17503_5_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram790_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram791_run box17503_5_gram791_left_eq box17503_5_gram791_right_eq box17503_5_gram792_checked box17503_5_gram793_checked

private def box17503_5_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram790_right.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_5_gram794_run0 : Option (Grid 11) := box17503_5_gram794_run0Rows.map Grid.ofRows
private theorem box17503_5_gram794_run0_eq : (box17503_5_gram790_right.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_5_gram794_run0 := by decide +kernel

private theorem box17503_5_gram794_run : box17503_5_gram790_right.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_5_gram794_run0 :=
  box17503_5_gram794_run0_eq

private def box17503_5_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram794_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram794_left : Option (Grid 11) := box17503_5_gram794_leftRows.map Grid.ofRows
private theorem box17503_5_gram794_left_eq : splitChild? row17503Orientation.signs box17503_5_gram794_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram794_left := by decide +kernel

private def box17503_5_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram794_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram794_right : Option (Grid 11) := box17503_5_gram794_rightRows.map Grid.ofRows
private theorem box17503_5_gram794_right_eq : splitChild? row17503Orientation.signs box17503_5_gram794_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram794_right := by decide +kernel

private def box17503_5_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram794_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a082a554a1a25153a851a8a381a081))).map Grid.toRows)
private def box17503_5_gram795_run0 : Option (Grid 11) := box17503_5_gram795_run0Rows.map Grid.ofRows
private theorem box17503_5_gram795_run0_eq : (box17503_5_gram794_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a082a554a1a25153a851a8a381a081)) = box17503_5_gram795_run0 := by decide +kernel

private def box17503_5_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram795_run0.bind (run row17503Orientation.signs 4 0x21a0a28582a0a285))).map Grid.toRows)
private def box17503_5_gram795_run8 : Option (Grid 11) := box17503_5_gram795_run8Rows.map Grid.ofRows
private theorem box17503_5_gram795_run8_eq : (box17503_5_gram795_run0.bind (run row17503Orientation.signs 4 0x21a0a28582a0a285)) = box17503_5_gram795_run8 := by decide +kernel

private theorem box17503_5_gram795_run : box17503_5_gram794_left.bind (run row17503Orientation.signs 12 0x21a0a28582a0a28582a082a554a1a25153a851a8a381a081) = box17503_5_gram795_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a0a28582a0a28582a082a554a1a25153a851a8a381a081 box17503_5_gram795_run0_eq (box17503_5_gram795_run8_eq)

private def box17503_5_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram795_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram795_left : Option (Grid 11) := box17503_5_gram795_leftRows.map Grid.ofRows
private theorem box17503_5_gram795_left_eq : splitChild? row17503Orientation.signs box17503_5_gram795_run8 0 0 1 8 (134978309259830) false = box17503_5_gram795_left := by decide +kernel

private def box17503_5_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram795_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram795_right : Option (Grid 11) := box17503_5_gram795_rightRows.map Grid.ofRows
private theorem box17503_5_gram795_right_eq : splitChild? row17503Orientation.signs box17503_5_gram795_run8 0 0 1 8 (134978309259830) true = box17503_5_gram795_right := by decide +kernel

private def box17503_5_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram795_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908150a891849084954384a140a14381a0818031))).map Grid.toRows)
private def box17503_5_gram796_run0 : Option (Grid 11) := box17503_5_gram796_run0Rows.map Grid.ofRows
private theorem box17503_5_gram796_run0_eq : (box17503_5_gram795_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981908150a891849084954384a140a14381a0818031)) = box17503_5_gram796_run0 := by decide +kernel

private def box17503_5_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram796_run0.bind (run row17503Orientation.signs 7 0x90a2a092905292a1a981908150a8))).map Grid.toRows)
private def box17503_5_gram796_run8 : Option (Grid 11) := box17503_5_gram796_run8Rows.map Grid.ofRows
private theorem box17503_5_gram796_run8_eq : (box17503_5_gram796_run0.bind (run row17503Orientation.signs 7 0x90a2a092905292a1a981908150a8)) = box17503_5_gram796_run8 := by decide +kernel

private theorem box17503_5_gram796_run : box17503_5_gram795_left.bind (run row17503Orientation.signs 15 0x90a2a092905292a1a981908150a891849084954384a140a14381a0818031) = box17503_5_gram796_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a2a092905292a1a981908150a891849084954384a140a14381a0818031 box17503_5_gram796_run0_eq (box17503_5_gram796_run8_eq)

def box17503_5_gram796 : Tree 11 := .close 15 0x90a2a092905292a1a981908150a891849084954384a140a14381a0818031
private theorem box17503_5_gram796_checked : box17503_5_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram795_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram796_run (by decide +kernel)

private def box17503_5_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram795_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a050a89184954391a284a1a9814381a0818031))).map Grid.toRows)
private def box17503_5_gram797_run0 : Option (Grid 11) := box17503_5_gram797_run0Rows.map Grid.ofRows
private theorem box17503_5_gram797_run0_eq : (box17503_5_gram795_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a050a89184954391a284a1a9814381a0818031)) = box17503_5_gram797_run0 := by decide +kernel

private def box17503_5_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram797_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1408121a050a8))).map Grid.toRows)
private def box17503_5_gram797_run8 : Option (Grid 11) := box17503_5_gram797_run8Rows.map Grid.ofRows
private theorem box17503_5_gram797_run8_eq : (box17503_5_gram797_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1408121a050a8)) = box17503_5_gram797_run8 := by decide +kernel

private theorem box17503_5_gram797_run : box17503_5_gram795_right.bind (run row17503Orientation.signs 15 0x809490a2905292a1408121a050a89184954391a284a1a9814381a0818031) = box17503_5_gram797_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1408121a050a89184954391a284a1a9814381a0818031 box17503_5_gram797_run0_eq (box17503_5_gram797_run8_eq)

def box17503_5_gram797 : Tree 11 := .close 15 0x809490a2905292a1408121a050a89184954391a284a1a9814381a0818031
private theorem box17503_5_gram797_checked : box17503_5_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram795_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram797_run (by decide +kernel)

def box17503_5_gram795 : Tree 11 := .split 12 0x21a0a28582a0a28582a082a554a1a25153a851a8a381a081 1 8 (134978309259830) box17503_5_gram796 box17503_5_gram797
private theorem box17503_5_gram795_checked : box17503_5_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram794_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram795_run box17503_5_gram795_left_eq box17503_5_gram795_right_eq box17503_5_gram796_checked box17503_5_gram797_checked

private def box17503_5_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram794_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_5_gram798_run0 : Option (Grid 11) := box17503_5_gram798_run0Rows.map Grid.ofRows
private theorem box17503_5_gram798_run0_eq : (box17503_5_gram794_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_5_gram798_run0 := by decide +kernel

private def box17503_5_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram798_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_5_gram798_run8 : Option (Grid 11) := box17503_5_gram798_run8Rows.map Grid.ofRows
private theorem box17503_5_gram798_run8_eq : (box17503_5_gram798_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_5_gram798_run8 := by decide +kernel

private theorem box17503_5_gram798_run : box17503_5_gram794_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_5_gram798_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a25153a851a884a1a381a081 box17503_5_gram798_run0_eq (box17503_5_gram798_run8_eq)

private def box17503_5_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram798_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram798_left : Option (Grid 11) := box17503_5_gram798_leftRows.map Grid.ofRows
private theorem box17503_5_gram798_left_eq : splitChild? row17503Orientation.signs box17503_5_gram798_run8 0 0 1 8 (134978309259830) false = box17503_5_gram798_left := by decide +kernel

private def box17503_5_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram798_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram798_right : Option (Grid 11) := box17503_5_gram798_rightRows.map Grid.ofRows
private theorem box17503_5_gram798_right_eq : splitChild? row17503Orientation.signs box17503_5_gram798_run8 0 0 1 8 (134978309259830) true = box17503_5_gram798_right := by decide +kernel

private def box17503_5_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram798_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a8928591849084954384a193814381a08140818031))).map Grid.toRows)
private def box17503_5_gram799_run0 : Option (Grid 11) := box17503_5_gram799_run0Rows.map Grid.ofRows
private theorem box17503_5_gram799_run0_eq : (box17503_5_gram798_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a8928591849084954384a193814381a08140818031)) = box17503_5_gram799_run0 := by decide +kernel

private def box17503_5_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram799_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a892859184))).map Grid.toRows)
private def box17503_5_gram799_run8 : Option (Grid 11) := box17503_5_gram799_run8Rows.map Grid.ofRows
private theorem box17503_5_gram799_run8_eq : (box17503_5_gram799_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a981a92182a021a0a92050a892859184)) = box17503_5_gram799_run8 := by decide +kernel

private def box17503_5_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram799_run8.bind (run row17503Orientation.signs 4 0x50929582905292a1))).map Grid.toRows)
private def box17503_5_gram799_run16 : Option (Grid 11) := box17503_5_gram799_run16Rows.map Grid.ofRows
private theorem box17503_5_gram799_run16_eq : (box17503_5_gram799_run8.bind (run row17503Orientation.signs 4 0x50929582905292a1)) = box17503_5_gram799_run16 := by decide +kernel

private theorem box17503_5_gram799_run : box17503_5_gram798_left.bind (run row17503Orientation.signs 20 0x50929582905292a1a981a92182a021a0a92050a8928591849084954384a193814381a08140818031) = box17503_5_gram799_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x50929582905292a1a981a92182a021a0a92050a8928591849084954384a193814381a08140818031 box17503_5_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x50929582905292a1a981a92182a021a0a92050a892859184 box17503_5_gram799_run8_eq (box17503_5_gram799_run16_eq))

def box17503_5_gram799 : Tree 11 := .close 20 0x50929582905292a1a981a92182a021a0a92050a8928591849084954384a193814381a08140818031
private theorem box17503_5_gram799_checked : box17503_5_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram798_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram799_run (by decide +kernel)

private def box17503_5_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram798_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a14381a081))).map Grid.toRows)
private def box17503_5_gram800_run0 : Option (Grid 11) := box17503_5_gram800_run0Rows.map Grid.ofRows
private theorem box17503_5_gram800_run0_eq : (box17503_5_gram798_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a14381a081)) = box17503_5_gram800_run0 := by decide +kernel

private def box17503_5_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram800_run0.bind (run row17503Orientation.signs 4 0x8094905292a1a981))).map Grid.toRows)
private def box17503_5_gram800_run8 : Option (Grid 11) := box17503_5_gram800_run8Rows.map Grid.ofRows
private theorem box17503_5_gram800_run8_eq : (box17503_5_gram800_run0.bind (run row17503Orientation.signs 4 0x8094905292a1a981)) = box17503_5_gram800_run8 := by decide +kernel

private theorem box17503_5_gram800_run : box17503_5_gram798_right.bind (run row17503Orientation.signs 12 0x8094905292a1a981408121a050a89184954384a14381a081) = box17503_5_gram800_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8094905292a1a981408121a050a89184954384a14381a081 box17503_5_gram800_run0_eq (box17503_5_gram800_run8_eq)

def box17503_5_gram800 : Tree 11 := .close 12 0x8094905292a1a981408121a050a89184954384a14381a081
private theorem box17503_5_gram800_checked : box17503_5_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram798_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram800_run (by decide +kernel)

def box17503_5_gram798 : Tree 11 := .split 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (134978309259830) box17503_5_gram799 box17503_5_gram800
private theorem box17503_5_gram798_checked : box17503_5_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram794_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram798_run box17503_5_gram798_left_eq box17503_5_gram798_right_eq box17503_5_gram799_checked box17503_5_gram800_checked

def box17503_5_gram794 : Tree 11 := .split 3 0x9031938191a4 8 10 (-81885787159369) box17503_5_gram795 box17503_5_gram798
private theorem box17503_5_gram794_checked : box17503_5_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram790_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram794_run box17503_5_gram794_left_eq box17503_5_gram794_right_eq box17503_5_gram795_checked box17503_5_gram798_checked

def box17503_5_gram790 : Tree 11 := .split 1 0x8031 1 10 (132957403678015) box17503_5_gram791 box17503_5_gram794
private theorem box17503_5_gram790_checked : box17503_5_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram784_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram790_run box17503_5_gram790_left_eq box17503_5_gram790_right_eq box17503_5_gram791_checked box17503_5_gram794_checked

def box17503_5_gram784 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram785 box17503_5_gram790
private theorem box17503_5_gram784_checked : box17503_5_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram783_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram784_run box17503_5_gram784_left_eq box17503_5_gram784_right_eq box17503_5_gram785_checked box17503_5_gram790_checked

private theorem box17503_5_gram801_run : box17503_5_gram783_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram783_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram783_right

private def box17503_5_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram783_right 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram801_left : Option (Grid 11) := box17503_5_gram801_leftRows.map Grid.ofRows
private theorem box17503_5_gram801_left_eq : splitChild? row17503Orientation.signs box17503_5_gram783_right 0 0 1 8 (122614586246532) false = box17503_5_gram801_left := by decide +kernel

private def box17503_5_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram783_right 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram801_right : Option (Grid 11) := box17503_5_gram801_rightRows.map Grid.ofRows
private theorem box17503_5_gram801_right_eq : splitChild? row17503Orientation.signs box17503_5_gram783_right 0 0 1 8 (122614586246532) true = box17503_5_gram801_right := by decide +kernel

private def box17503_5_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram801_left.bind (run row17503Orientation.signs 8 0x408184a051a851834081904184a053a840a1a381a08187318031))).map Grid.toRows)
private def box17503_5_gram802_run0 : Option (Grid 11) := box17503_5_gram802_run0Rows.map Grid.ofRows
private theorem box17503_5_gram802_run0_eq : (box17503_5_gram801_left.bind (run row17503Orientation.signs 8 0x408184a051a851834081904184a053a840a1a381a08187318031)) = box17503_5_gram802_run0 := by decide +kernel

private def box17503_5_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram802_run0.bind (run row17503Orientation.signs 5 0x408184a051a851834081))).map Grid.toRows)
private def box17503_5_gram802_run8 : Option (Grid 11) := box17503_5_gram802_run8Rows.map Grid.ofRows
private theorem box17503_5_gram802_run8_eq : (box17503_5_gram802_run0.bind (run row17503Orientation.signs 5 0x408184a051a851834081)) = box17503_5_gram802_run8 := by decide +kernel

private theorem box17503_5_gram802_run : box17503_5_gram801_left.bind (run row17503Orientation.signs 13 0x408184a051a851834081904184a053a840a1a381a08187318031) = box17503_5_gram802_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x408184a051a851834081904184a053a840a1a381a08187318031 box17503_5_gram802_run0_eq (box17503_5_gram802_run8_eq)

private def box17503_5_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram802_run8 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram802_left : Option (Grid 11) := box17503_5_gram802_leftRows.map Grid.ofRows
private theorem box17503_5_gram802_left_eq : splitChild? row17503Orientation.signs box17503_5_gram802_run8 0 0 1 10 (132957403678015) false = box17503_5_gram802_left := by decide +kernel

private def box17503_5_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram802_run8 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram802_right : Option (Grid 11) := box17503_5_gram802_rightRows.map Grid.ofRows
private theorem box17503_5_gram802_right_eq : splitChild? row17503Orientation.signs box17503_5_gram802_run8 0 0 1 10 (132957403678015) true = box17503_5_gram802_right := by decide +kernel

private def box17503_5_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram802_left.bind (run row17503Orientation.signs 8 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a870a8a285918487a382a1a381a081a251))).map Grid.toRows)
private def box17503_5_gram803_run0 : Option (Grid 11) := box17503_5_gram803_run0Rows.map Grid.ofRows
private theorem box17503_5_gram803_run0_eq : (box17503_5_gram802_left.bind (run row17503Orientation.signs 8 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a870a8a285918487a382a1a381a081a251)) = box17503_5_gram803_run0 := by decide +kernel

private def box17503_5_gram803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram803_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a8))).map Grid.toRows)
private def box17503_5_gram803_run8 : Option (Grid 11) := box17503_5_gram803_run8Rows.map Grid.ofRows
private theorem box17503_5_gram803_run8_eq : (box17503_5_gram803_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a8)) = box17503_5_gram803_run8 := by decide +kernel

private def box17503_5_gram803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram803_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a3879276a285728597a487a175a174a1))).map Grid.toRows)
private def box17503_5_gram803_run16 : Option (Grid 11) := box17503_5_gram803_run16Rows.map Grid.ofRows
private theorem box17503_5_gram803_run16_eq : (box17503_5_gram803_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a3879276a285728597a487a175a174a1)) = box17503_5_gram803_run16 := by decide +kernel

private def box17503_5_gram803_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram803_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_5_gram803_run24 : Option (Grid 11) := box17503_5_gram803_run24Rows.map Grid.ofRows
private theorem box17503_5_gram803_run24_eq : (box17503_5_gram803_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_5_gram803_run24 := by decide +kernel

private theorem box17503_5_gram803_run : box17503_5_gram802_left.bind (run row17503Orientation.signs 27 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a870a8a285918487a382a1a381a081a251) = box17503_5_gram803_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a870a8a285918487a382a1a381a081a251 box17503_5_gram803_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a8 box17503_5_gram803_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a3879276a285728597a487a175a174a1 box17503_5_gram803_run16_eq (box17503_5_gram803_run24_eq)))

def box17503_5_gram803 : Tree 11 := .close 27 0x321032a921a9a3879276a285728597a487a175a174a1a9819381873182a07430431075a871a870a8a285918487a382a1a381a081a251
private theorem box17503_5_gram803_checked : box17503_5_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram802_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram803_run (by decide +kernel)

private def box17503_5_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram802_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a2859084938182a0a25050a89184a041))).map Grid.toRows)
private def box17503_5_gram804_run0 : Option (Grid 11) := box17503_5_gram804_run0Rows.map Grid.ofRows
private theorem box17503_5_gram804_run0_eq : (box17503_5_gram802_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a2859084938182a0a25050a89184a041)) = box17503_5_gram804_run0 := by decide +kernel

private def box17503_5_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram804_run0.bind (run row17503Orientation.signs 6 0x80949052923132a021a09580))).map Grid.toRows)
private def box17503_5_gram804_run8 : Option (Grid 11) := box17503_5_gram804_run8Rows.map Grid.ofRows
private theorem box17503_5_gram804_run8_eq : (box17503_5_gram804_run0.bind (run row17503Orientation.signs 6 0x80949052923132a021a09580)) = box17503_5_gram804_run8 := by decide +kernel

private theorem box17503_5_gram804_run : box17503_5_gram802_right.bind (run row17503Orientation.signs 14 0x80949052923132a021a09580a2859084938182a0a25050a89184a041) = box17503_5_gram804_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x80949052923132a021a09580a2859084938182a0a25050a89184a041 box17503_5_gram804_run0_eq (box17503_5_gram804_run8_eq)

def box17503_5_gram804 : Tree 11 := .close 14 0x80949052923132a021a09580a2859084938182a0a25050a89184a041
private theorem box17503_5_gram804_checked : box17503_5_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram802_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram804_run (by decide +kernel)

def box17503_5_gram802 : Tree 11 := .split 13 0x408184a051a851834081904184a053a840a1a381a08187318031 1 10 (132957403678015) box17503_5_gram803 box17503_5_gram804
private theorem box17503_5_gram802_checked : box17503_5_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram801_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram802_run box17503_5_gram802_left_eq box17503_5_gram802_right_eq box17503_5_gram803_checked box17503_5_gram804_checked

private def box17503_5_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram801_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_5_gram805_run0 : Option (Grid 11) := box17503_5_gram805_run0Rows.map Grid.ofRows
private theorem box17503_5_gram805_run0_eq : (box17503_5_gram801_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_5_gram805_run0 := by decide +kernel

private theorem box17503_5_gram805_run : box17503_5_gram801_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_5_gram805_run0 :=
  box17503_5_gram805_run0_eq

private def box17503_5_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram805_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram805_left : Option (Grid 11) := box17503_5_gram805_leftRows.map Grid.ofRows
private theorem box17503_5_gram805_left_eq : splitChild? row17503Orientation.signs box17503_5_gram805_run0 0 0 1 10 (132957403678015) false = box17503_5_gram805_left := by decide +kernel

private def box17503_5_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram805_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram805_right : Option (Grid 11) := box17503_5_gram805_rightRows.map Grid.ofRows
private theorem box17503_5_gram805_right_eq : splitChild? row17503Orientation.signs box17503_5_gram805_run0 0 0 1 10 (132957403678015) true = box17503_5_gram805_right := by decide +kernel

private def box17503_5_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram805_left.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1a25184a051a887a340a1a381a081a371))).map Grid.toRows)
private def box17503_5_gram806_run0 : Option (Grid 11) := box17503_5_gram806_run0Rows.map Grid.ofRows
private theorem box17503_5_gram806_run0_eq : (box17503_5_gram805_left.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1a25184a051a887a340a1a381a081a371)) = box17503_5_gram806_run0 := by decide +kernel

private def box17503_5_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram806_run0.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1))).map Grid.toRows)
private def box17503_5_gram806_run8 : Option (Grid 11) := box17503_5_gram806_run8Rows.map Grid.ofRows
private theorem box17503_5_gram806_run8_eq : (box17503_5_gram806_run0.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1)) = box17503_5_gram806_run8 := by decide +kernel

private def box17503_5_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram806_run8.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97475a174a19781))).map Grid.toRows)
private def box17503_5_gram806_run16 : Option (Grid 11) := box17503_5_gram806_run16Rows.map Grid.ofRows
private theorem box17503_5_gram806_run16_eq : (box17503_5_gram806_run8.bind (run row17503Orientation.signs 8 0x923193212130321021a99276a2857285a97475a174a19781)) = box17503_5_gram806_run16 := by decide +kernel

private def box17503_5_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram806_run16.bind (run row17503Orientation.signs 4 0x9231932121303210))).map Grid.toRows)
private def box17503_5_gram806_run24 : Option (Grid 11) := box17503_5_gram806_run24Rows.map Grid.ofRows
private theorem box17503_5_gram806_run24_eq : (box17503_5_gram806_run16.bind (run row17503Orientation.signs 4 0x9231932121303210)) = box17503_5_gram806_run24 := by decide +kernel

private theorem box17503_5_gram806_run : box17503_5_gram805_left.bind (run row17503Orientation.signs 28 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1a25184a051a887a340a1a381a081a371) = box17503_5_gram806_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1a25184a051a887a340a1a381a081a371 box17503_5_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1 box17503_5_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x923193212130321021a99276a2857285a97475a174a19781 box17503_5_gram806_run16_eq (box17503_5_gram806_run24_eq)))

def box17503_5_gram806 : Tree 11 := .close 28 0x923193212130321021a99276a2857285a97475a174a197817481938182a075a8a0879184718387a1a25184a051a887a340a1a381a081a371
private theorem box17503_5_gram806_checked : box17503_5_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram805_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram806_run (by decide +kernel)

private def box17503_5_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram805_right.bind (run row17503Orientation.signs 8 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381a25184a051a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_5_gram807_run0 : Option (Grid 11) := box17503_5_gram807_run0Rows.map Grid.ofRows
private theorem box17503_5_gram807_run0_eq : (box17503_5_gram805_right.bind (run row17503Orientation.signs 8 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381a25184a051a851a4918484a140a1a041)) = box17503_5_gram807_run0 := by decide +kernel

private def box17503_5_gram807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram807_run0.bind (run row17503Orientation.signs 8 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381))).map Grid.toRows)
private def box17503_5_gram807_run8 : Option (Grid 11) := box17503_5_gram807_run8Rows.map Grid.ofRows
private theorem box17503_5_gram807_run8_eq : (box17503_5_gram807_run0.bind (run row17503Orientation.signs 8 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381)) = box17503_5_gram807_run8 := by decide +kernel

private def box17503_5_gram807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram807_run8.bind (run row17503Orientation.signs 8 0x92a1a321321021a4429892a121a0a28582a0))).map Grid.toRows)
private def box17503_5_gram807_run16 : Option (Grid 11) := box17503_5_gram807_run16Rows.map Grid.ofRows
private theorem box17503_5_gram807_run16_eq : (box17503_5_gram807_run8.bind (run row17503Orientation.signs 8 0x92a1a321321021a4429892a121a0a28582a0)) = box17503_5_gram807_run16 := by decide +kernel

private def box17503_5_gram807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram807_run16.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_5_gram807_run24 : Option (Grid 11) := box17503_5_gram807_run24Rows.map Grid.ofRows
private theorem box17503_5_gram807_run24_eq : (box17503_5_gram807_run16.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_5_gram807_run24 := by decide +kernel

private theorem box17503_5_gram807_run : box17503_5_gram805_right.bind (run row17503Orientation.signs 25 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381a25184a051a851a4918484a140a1a041) = box17503_5_gram807_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381a25184a051a851a4918484a140a1a041 box17503_5_gram807_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381 box17503_5_gram807_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a321321021a4429892a121a0a28582a0 box17503_5_gram807_run16_eq (box17503_5_gram807_run24_eq)))

private def box17503_5_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram807_run24 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram807_left : Option (Grid 11) := box17503_5_gram807_leftRows.map Grid.ofRows
private theorem box17503_5_gram807_left_eq : splitChild? row17503Orientation.signs box17503_5_gram807_run24 0 0 8 10 (-56349978900045) false = box17503_5_gram807_left := by decide +kernel

private def box17503_5_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram807_run24 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram807_right : Option (Grid 11) := box17503_5_gram807_rightRows.map Grid.ofRows
private theorem box17503_5_gram807_right_eq : splitChild? row17503Orientation.signs box17503_5_gram807_run24 0 0 8 10 (-56349978900045) true = box17503_5_gram807_right := by decide +kernel

private def box17503_5_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram807_left.bind (run row17503Orientation.signs 8 0x4392934292a142a1a981938121a032104298a28591a421a482949243a98292a142a1a98121a04298a285438184a0))).map Grid.toRows)
private def box17503_5_gram808_run0 : Option (Grid 11) := box17503_5_gram808_run0Rows.map Grid.ofRows
private theorem box17503_5_gram808_run0_eq : (box17503_5_gram807_left.bind (run row17503Orientation.signs 8 0x4392934292a142a1a981938121a032104298a28591a421a482949243a98292a142a1a98121a04298a285438184a0)) = box17503_5_gram808_run0 := by decide +kernel

private def box17503_5_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram808_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a1a981938121a032104298a28591a421a482949243a982))).map Grid.toRows)
private def box17503_5_gram808_run8 : Option (Grid 11) := box17503_5_gram808_run8Rows.map Grid.ofRows
private theorem box17503_5_gram808_run8_eq : (box17503_5_gram808_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a1a981938121a032104298a28591a421a482949243a982)) = box17503_5_gram808_run8 := by decide +kernel

private def box17503_5_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram808_run8.bind (run row17503Orientation.signs 7 0x4392934292a142a1a981938121a0))).map Grid.toRows)
private def box17503_5_gram808_run16 : Option (Grid 11) := box17503_5_gram808_run16Rows.map Grid.ofRows
private theorem box17503_5_gram808_run16_eq : (box17503_5_gram808_run8.bind (run row17503Orientation.signs 7 0x4392934292a142a1a981938121a0)) = box17503_5_gram808_run16 := by decide +kernel

private theorem box17503_5_gram808_run : box17503_5_gram807_left.bind (run row17503Orientation.signs 23 0x4392934292a142a1a981938121a032104298a28591a421a482949243a98292a142a1a98121a04298a285438184a0) = box17503_5_gram808_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4392934292a142a1a981938121a032104298a28591a421a482949243a98292a142a1a98121a04298a285438184a0 box17503_5_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4392934292a142a1a981938121a032104298a28591a421a482949243a982 box17503_5_gram808_run8_eq (box17503_5_gram808_run16_eq))

def box17503_5_gram808 : Tree 11 := .close 23 0x4392934292a142a1a981938121a032104298a28591a421a482949243a98292a142a1a98121a04298a285438184a0
private theorem box17503_5_gram808_checked : box17503_5_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram807_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram808_run (by decide +kernel)

private def box17503_5_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram807_right.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298a28591a487a3a98284a1a381a08182a0))).map Grid.toRows)
private def box17503_5_gram809_run0 : Option (Grid 11) := box17503_5_gram809_run0Rows.map Grid.ofRows
private theorem box17503_5_gram809_run0_eq : (box17503_5_gram807_right.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298a28591a487a3a98284a1a381a08182a0)) = box17503_5_gram809_run0 := by decide +kernel

private def box17503_5_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram809_run0.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298))).map Grid.toRows)
private def box17503_5_gram809_run8 : Option (Grid 11) := box17503_5_gram809_run8Rows.map Grid.ofRows
private theorem box17503_5_gram809_run8_eq : (box17503_5_gram809_run0.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298)) = box17503_5_gram809_run8 := by decide +kernel

private def box17503_5_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram809_run8.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381))).map Grid.toRows)
private def box17503_5_gram809_run16 : Option (Grid 11) := box17503_5_gram809_run16Rows.map Grid.ofRows
private theorem box17503_5_gram809_run16_eq : (box17503_5_gram809_run8.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381)) = box17503_5_gram809_run16 := by decide +kernel

private def box17503_5_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram809_run16.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a2948294975395829762))).map Grid.toRows)
private def box17503_5_gram809_run24 : Option (Grid 11) := box17503_5_gram809_run24Rows.map Grid.ofRows
private theorem box17503_5_gram809_run24_eq : (box17503_5_gram809_run16.bind (run row17503Orientation.signs 8 0xa2877296927682a5a285a2948294975395829762)) = box17503_5_gram809_run24 := by decide +kernel

private def box17503_5_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram809_run24.bind (run row17503Orientation.signs 2 0xa2877296))).map Grid.toRows)
private def box17503_5_gram809_run32 : Option (Grid 11) := box17503_5_gram809_run32Rows.map Grid.ofRows
private theorem box17503_5_gram809_run32_eq : (box17503_5_gram809_run24.bind (run row17503Orientation.signs 2 0xa2877296)) = box17503_5_gram809_run32 := by decide +kernel

private theorem box17503_5_gram809_run : box17503_5_gram807_right.bind (run row17503Orientation.signs 34 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298a28591a487a3a98284a1a381a08182a0) = box17503_5_gram809_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298a28591a487a3a98284a1a381a08182a0 box17503_5_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298 box17503_5_gram809_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381 box17503_5_gram809_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa2877296927682a5a285a2948294975395829762 box17503_5_gram809_run24_eq (box17503_5_gram809_run32_eq))))

def box17503_5_gram809 : Tree 11 := .close 34 0xa2877296927682a5a285a294829497539582976287a175a192a172a142a1a98195819381a92184a082a021a075a853a851a84298a28591a487a3a98284a1a381a08182a0
private theorem box17503_5_gram809_checked : box17503_5_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram807_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram809_run (by decide +kernel)

def box17503_5_gram807 : Tree 11 := .split 25 0x92a1a321321021a4429892a121a0a28582a042a0a28582a0a980a285903182a09381a25184a051a851a4918484a140a1a041 8 10 (-56349978900045) box17503_5_gram808 box17503_5_gram809
private theorem box17503_5_gram807_checked : box17503_5_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram805_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram807_run box17503_5_gram807_left_eq box17503_5_gram807_right_eq box17503_5_gram808_checked box17503_5_gram809_checked

def box17503_5_gram805 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (132957403678015) box17503_5_gram806 box17503_5_gram807
private theorem box17503_5_gram805_checked : box17503_5_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram801_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram805_run box17503_5_gram805_left_eq box17503_5_gram805_right_eq box17503_5_gram806_checked box17503_5_gram807_checked

def box17503_5_gram801 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram802 box17503_5_gram805
private theorem box17503_5_gram801_checked : box17503_5_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram783_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram801_run box17503_5_gram801_left_eq box17503_5_gram801_right_eq box17503_5_gram802_checked box17503_5_gram805_checked

def box17503_5_gram783 : Tree 11 := .split 2 0x51a4a041 8 10 (-69117883029707) box17503_5_gram784 box17503_5_gram801
private theorem box17503_5_gram783_checked : box17503_5_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram771_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram783_run box17503_5_gram783_left_eq box17503_5_gram783_right_eq box17503_5_gram784_checked box17503_5_gram801_checked

def box17503_5_gram771 : Tree 11 := .split 0 0x0 1 10 (120189499548353) box17503_5_gram772 box17503_5_gram783
theorem box17503_5_gram771_checked : box17503_5_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram770_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram771_run box17503_5_gram771_left_eq box17503_5_gram771_right_eq box17503_5_gram772_checked box17503_5_gram783_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
