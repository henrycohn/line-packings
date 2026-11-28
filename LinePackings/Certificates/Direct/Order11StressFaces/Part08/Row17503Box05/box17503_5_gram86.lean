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
private theorem box17503_5_gram86_run : box17503_5_gram85_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram85_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram85_left

private def box17503_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram85_left 0 0 1 10 (69117883029706) false).map Grid.toRows)
private def box17503_5_gram86_left : Option (Grid 11) := box17503_5_gram86_leftRows.map Grid.ofRows
private theorem box17503_5_gram86_left_eq : splitChild? row17503Orientation.signs box17503_5_gram85_left 0 0 1 10 (69117883029706) false = box17503_5_gram86_left := by decide +kernel

private def box17503_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram85_left 0 0 1 10 (69117883029706) true).map Grid.toRows)
private def box17503_5_gram86_right : Option (Grid 11) := box17503_5_gram86_rightRows.map Grid.ofRows
private theorem box17503_5_gram86_right_eq : splitChild? row17503Orientation.signs box17503_5_gram85_left 0 0 1 10 (69117883029706) true = box17503_5_gram86_right := by decide +kernel

private theorem box17503_5_gram87_run : box17503_5_gram86_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram86_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram86_left

private def box17503_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram86_left 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram87_left : Option (Grid 11) := box17503_5_gram87_leftRows.map Grid.ofRows
private theorem box17503_5_gram87_left_eq : splitChild? row17503Orientation.signs box17503_5_gram86_left 0 0 8 10 (-171261116067001) false = box17503_5_gram87_left := by decide +kernel

private def box17503_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram86_left 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram87_right : Option (Grid 11) := box17503_5_gram87_rightRows.map Grid.ofRows
private theorem box17503_5_gram87_right_eq : splitChild? row17503Orientation.signs box17503_5_gram86_left 0 0 8 10 (-171261116067001) true = box17503_5_gram87_right := by decide +kernel

private theorem box17503_5_gram88_run : box17503_5_gram87_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram87_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram87_left

private def box17503_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram87_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram88_left : Option (Grid 11) := box17503_5_gram88_leftRows.map Grid.ofRows
private theorem box17503_5_gram88_left_eq : splitChild? row17503Orientation.signs box17503_5_gram87_left 0 0 1 8 (122614586246532) false = box17503_5_gram88_left := by decide +kernel

private def box17503_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram87_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram88_right : Option (Grid 11) := box17503_5_gram88_rightRows.map Grid.ofRows
private theorem box17503_5_gram88_right_eq : splitChild? row17503Orientation.signs box17503_5_gram87_left 0 0 1 8 (122614586246532) true = box17503_5_gram88_right := by decide +kernel

private def box17503_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram88_left.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1a081a0412180918484a1a98140818031))).map Grid.toRows)
private def box17503_5_gram89_run0 : Option (Grid 11) := box17503_5_gram89_run0Rows.map Grid.ofRows
private theorem box17503_5_gram89_run0_eq : (box17503_5_gram88_left.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1a081a0412180918484a1a98140818031)) = box17503_5_gram89_run0 := by decide +kernel

private def box17503_5_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram89_run0.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1))).map Grid.toRows)
private def box17503_5_gram89_run8 : Option (Grid 11) := box17503_5_gram89_run8Rows.map Grid.ofRows
private theorem box17503_5_gram89_run8_eq : (box17503_5_gram89_run0.bind (run row17503Orientation.signs 8 0xa08550a2a052a27150a8729697a192a1)) = box17503_5_gram89_run8 := by decide +kernel

private theorem box17503_5_gram89_run : box17503_5_gram88_left.bind (run row17503Orientation.signs 16 0xa08550a2a052a27150a8729697a192a1a081a0412180918484a1a98140818031) = box17503_5_gram89_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa08550a2a052a27150a8729697a192a1a081a0412180918484a1a98140818031 box17503_5_gram89_run0_eq (box17503_5_gram89_run8_eq)

def box17503_5_gram89 : Tree 11 := .close 16 0xa08550a2a052a27150a8729697a192a1a081a0412180918484a1a98140818031
private theorem box17503_5_gram89_checked : box17503_5_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram88_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram89_run (by decide +kernel)

private def box17503_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram88_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram90_run0 : Option (Grid 11) := box17503_5_gram90_run0Rows.map Grid.ofRows
private theorem box17503_5_gram90_run0_eq : (box17503_5_gram88_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031)) = box17503_5_gram90_run0 := by decide +kernel

private def box17503_5_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram90_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98090a1a980a041))).map Grid.toRows)
private def box17503_5_gram90_run8 : Option (Grid 11) := box17503_5_gram90_run8Rows.map Grid.ofRows
private theorem box17503_5_gram90_run8_eq : (box17503_5_gram90_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98090a1a980a041)) = box17503_5_gram90_run8 := by decide +kernel

private theorem box17503_5_gram90_run : box17503_5_gram88_right.bind (run row17503Orientation.signs 15 0x90a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031) = box17503_5_gram90_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031 box17503_5_gram90_run0_eq (box17503_5_gram90_run8_eq)

private def box17503_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram90_run8 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram90_left : Option (Grid 11) := box17503_5_gram90_leftRows.map Grid.ofRows
private theorem box17503_5_gram90_left_eq : splitChild? row17503Orientation.signs box17503_5_gram90_run8 0 0 1 10 (56349978900044) false = box17503_5_gram90_left := by decide +kernel

private def box17503_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram90_run8 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram90_right : Option (Grid 11) := box17503_5_gram90_rightRows.map Grid.ofRows
private theorem box17503_5_gram90_right_eq : splitChild? row17503Orientation.signs box17503_5_gram90_run8 0 0 1 10 (56349978900044) true = box17503_5_gram90_right := by decide +kernel

private def box17503_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram90_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a172a1a980))).map Grid.toRows)
private def box17503_5_gram91_run0 : Option (Grid 11) := box17503_5_gram91_run0Rows.map Grid.ofRows
private theorem box17503_5_gram91_run0_eq : (box17503_5_gram90_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a172a1a980)) = box17503_5_gram91_run0 := by decide +kernel

private def box17503_5_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram91_run0.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_5_gram91_run8 : Option (Grid 11) := box17503_5_gram91_run8Rows.map Grid.ofRows
private theorem box17503_5_gram91_run8_eq : (box17503_5_gram91_run0.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_5_gram91_run8 := by decide +kernel

private theorem box17503_5_gram91_run : box17503_5_gram90_left.bind (run row17503Orientation.signs 12 0x21a77296a28592a182312130321021a9927697a172a1a980) = box17503_5_gram91_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a182312130321021a9927697a172a1a980 box17503_5_gram91_run0_eq (box17503_5_gram91_run8_eq)

def box17503_5_gram91 : Tree 11 := .close 12 0x21a77296a28592a182312130321021a9927697a172a1a980
private theorem box17503_5_gram91_checked : box17503_5_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram90_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram91_run (by decide +kernel)

private def box17503_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram90_right.bind (run row17503Orientation.signs 8 0xa341a0414031a98097a143819081a980918484a190a1a081a371))).map Grid.toRows)
private def box17503_5_gram92_run0 : Option (Grid 11) := box17503_5_gram92_run0Rows.map Grid.ofRows
private theorem box17503_5_gram92_run0_eq : (box17503_5_gram90_right.bind (run row17503Orientation.signs 8 0xa341a0414031a98097a143819081a980918484a190a1a081a371)) = box17503_5_gram92_run0 := by decide +kernel

private def box17503_5_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram92_run0.bind (run row17503Orientation.signs 5 0xa341a0414031a98097a1))).map Grid.toRows)
private def box17503_5_gram92_run8 : Option (Grid 11) := box17503_5_gram92_run8Rows.map Grid.ofRows
private theorem box17503_5_gram92_run8_eq : (box17503_5_gram92_run0.bind (run row17503Orientation.signs 5 0xa341a0414031a98097a1)) = box17503_5_gram92_run8 := by decide +kernel

private theorem box17503_5_gram92_run : box17503_5_gram90_right.bind (run row17503Orientation.signs 13 0xa341a0414031a98097a143819081a980918484a190a1a081a371) = box17503_5_gram92_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa341a0414031a98097a143819081a980918484a190a1a081a371 box17503_5_gram92_run0_eq (box17503_5_gram92_run8_eq)

private def box17503_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram92_run8 0 0 8 10 (-184029020196663) false).map Grid.toRows)
private def box17503_5_gram92_left : Option (Grid 11) := box17503_5_gram92_leftRows.map Grid.ofRows
private theorem box17503_5_gram92_left_eq : splitChild? row17503Orientation.signs box17503_5_gram92_run8 0 0 8 10 (-184029020196663) false = box17503_5_gram92_left := by decide +kernel

private def box17503_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram92_run8 0 0 8 10 (-184029020196663) true).map Grid.toRows)
private def box17503_5_gram92_right : Option (Grid 11) := box17503_5_gram92_rightRows.map Grid.ofRows
private theorem box17503_5_gram92_right_eq : splitChild? row17503Orientation.signs box17503_5_gram92_run8 0 0 8 10 (-184029020196663) true = box17503_5_gram92_right := by decide +kernel

private def box17503_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram92_left.bind (run row17503Orientation.signs 8 0x321021a93298927682a5938497a192a172a193814381a27121a091a8729671a47483718387a184a192a1a081a980))).map Grid.toRows)
private def box17503_5_gram93_run0 : Option (Grid 11) := box17503_5_gram93_run0Rows.map Grid.ofRows
private theorem box17503_5_gram93_run0_eq : (box17503_5_gram92_left.bind (run row17503Orientation.signs 8 0x321021a93298927682a5938497a192a172a193814381a27121a091a8729671a47483718387a184a192a1a081a980)) = box17503_5_gram93_run0 := by decide +kernel

private def box17503_5_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram93_run0.bind (run row17503Orientation.signs 8 0x321021a93298927682a5938497a192a172a193814381a27121a091a87296))).map Grid.toRows)
private def box17503_5_gram93_run8 : Option (Grid 11) := box17503_5_gram93_run8Rows.map Grid.ofRows
private theorem box17503_5_gram93_run8_eq : (box17503_5_gram93_run0.bind (run row17503Orientation.signs 8 0x321021a93298927682a5938497a192a172a193814381a27121a091a87296)) = box17503_5_gram93_run8 := by decide +kernel

private def box17503_5_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram93_run8.bind (run row17503Orientation.signs 7 0x321021a93298927682a5938497a1))).map Grid.toRows)
private def box17503_5_gram93_run16 : Option (Grid 11) := box17503_5_gram93_run16Rows.map Grid.ofRows
private theorem box17503_5_gram93_run16_eq : (box17503_5_gram93_run8.bind (run row17503Orientation.signs 7 0x321021a93298927682a5938497a1)) = box17503_5_gram93_run16 := by decide +kernel

private theorem box17503_5_gram93_run : box17503_5_gram92_left.bind (run row17503Orientation.signs 23 0x321021a93298927682a5938497a192a172a193814381a27121a091a8729671a47483718387a184a192a1a081a980) = box17503_5_gram93_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a93298927682a5938497a192a172a193814381a27121a091a8729671a47483718387a184a192a1a081a980 box17503_5_gram93_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a93298927682a5938497a192a172a193814381a27121a091a87296 box17503_5_gram93_run8_eq (box17503_5_gram93_run16_eq))

def box17503_5_gram93 : Tree 11 := .close 23 0x321021a93298927682a5938497a192a172a193814381a27121a091a8729671a47483718387a184a192a1a081a980
private theorem box17503_5_gram93_checked : box17503_5_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram92_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram93_run (by decide +kernel)

private def box17503_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram92_right.bind (run row17503Orientation.signs 8 0xa15251323281a271218082302130321021a97296927682a571a4745375a154a192a172a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_5_gram94_run0 : Option (Grid 11) := box17503_5_gram94_run0Rows.map Grid.ofRows
private theorem box17503_5_gram94_run0_eq : (box17503_5_gram92_right.bind (run row17503Orientation.signs 8 0xa15251323281a271218082302130321021a97296927682a571a4745375a154a192a172a1a25151a8518353a8a381)) = box17503_5_gram94_run0 := by decide +kernel

private def box17503_5_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram94_run0.bind (run row17503Orientation.signs 8 0xa15251323281a271218082302130321021a97296927682a571a4745375a1))).map Grid.toRows)
private def box17503_5_gram94_run8 : Option (Grid 11) := box17503_5_gram94_run8Rows.map Grid.ofRows
private theorem box17503_5_gram94_run8_eq : (box17503_5_gram94_run0.bind (run row17503Orientation.signs 8 0xa15251323281a271218082302130321021a97296927682a571a4745375a1)) = box17503_5_gram94_run8 := by decide +kernel

private def box17503_5_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram94_run8.bind (run row17503Orientation.signs 7 0xa15251323281a271218082302130))).map Grid.toRows)
private def box17503_5_gram94_run16 : Option (Grid 11) := box17503_5_gram94_run16Rows.map Grid.ofRows
private theorem box17503_5_gram94_run16_eq : (box17503_5_gram94_run8.bind (run row17503Orientation.signs 7 0xa15251323281a271218082302130)) = box17503_5_gram94_run16 := by decide +kernel

private theorem box17503_5_gram94_run : box17503_5_gram92_right.bind (run row17503Orientation.signs 23 0xa15251323281a271218082302130321021a97296927682a571a4745375a154a192a172a1a25151a8518353a8a381) = box17503_5_gram94_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa15251323281a271218082302130321021a97296927682a571a4745375a154a192a172a1a25151a8518353a8a381 box17503_5_gram94_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa15251323281a271218082302130321021a97296927682a571a4745375a1 box17503_5_gram94_run8_eq (box17503_5_gram94_run16_eq))

def box17503_5_gram94 : Tree 11 := .close 23 0xa15251323281a271218082302130321021a97296927682a571a4745375a154a192a172a1a25151a8518353a8a381
private theorem box17503_5_gram94_checked : box17503_5_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram92_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram94_run (by decide +kernel)

def box17503_5_gram92 : Tree 11 := .split 13 0xa341a0414031a98097a143819081a980918484a190a1a081a371 8 10 (-184029020196663) box17503_5_gram93 box17503_5_gram94
private theorem box17503_5_gram92_checked : box17503_5_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram90_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram92_run box17503_5_gram92_left_eq box17503_5_gram92_right_eq box17503_5_gram93_checked box17503_5_gram94_checked

def box17503_5_gram90 : Tree 11 := .split 15 0x90a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031 1 10 (56349978900044) box17503_5_gram91 box17503_5_gram92
private theorem box17503_5_gram90_checked : box17503_5_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram88_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram90_run box17503_5_gram90_left_eq box17503_5_gram90_right_eq box17503_5_gram91_checked box17503_5_gram92_checked

def box17503_5_gram88 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram89 box17503_5_gram90
private theorem box17503_5_gram88_checked : box17503_5_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram87_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram88_run box17503_5_gram88_left_eq box17503_5_gram88_right_eq box17503_5_gram89_checked box17503_5_gram90_checked

private def box17503_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram87_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_5_gram95_run0 : Option (Grid 11) := box17503_5_gram95_run0Rows.map Grid.ofRows
private theorem box17503_5_gram95_run0_eq : (box17503_5_gram87_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_5_gram95_run0 := by decide +kernel

private theorem box17503_5_gram95_run : box17503_5_gram87_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_5_gram95_run0 :=
  box17503_5_gram95_run0_eq

private def box17503_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram95_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram95_left : Option (Grid 11) := box17503_5_gram95_leftRows.map Grid.ofRows
private theorem box17503_5_gram95_left_eq : splitChild? row17503Orientation.signs box17503_5_gram95_run0 0 0 1 8 (122614586246532) false = box17503_5_gram95_left := by decide +kernel

private def box17503_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram95_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram95_right : Option (Grid 11) := box17503_5_gram95_rightRows.map Grid.ofRows
private theorem box17503_5_gram95_right_eq : splitChild? row17503Orientation.signs box17503_5_gram95_run0 0 0 1 8 (122614586246532) true = box17503_5_gram95_right := by decide +kernel

private def box17503_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram95_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a2818271218051a8518791847183518387a184a1a98187318031))).map Grid.toRows)
private def box17503_5_gram96_run0 : Option (Grid 11) := box17503_5_gram96_run0Rows.map Grid.ofRows
private theorem box17503_5_gram96_run0_eq : (box17503_5_gram95_left.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a2818271218051a8518791847183518387a184a1a98187318031)) = box17503_5_gram96_run0 := by decide +kernel

private def box17503_5_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram96_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a2818271218051a85187))).map Grid.toRows)
private def box17503_5_gram96_run8 : Option (Grid 11) := box17503_5_gram96_run8Rows.map Grid.ofRows
private theorem box17503_5_gram96_run8_eq : (box17503_5_gram96_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a182a19781a2818271218051a85187)) = box17503_5_gram96_run8 := by decide +kernel

private def box17503_5_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram96_run8.bind (run row17503Orientation.signs 3 0x7296728575a1))).map Grid.toRows)
private def box17503_5_gram96_run16 : Option (Grid 11) := box17503_5_gram96_run16Rows.map Grid.ofRows
private theorem box17503_5_gram96_run16_eq : (box17503_5_gram96_run8.bind (run row17503Orientation.signs 3 0x7296728575a1)) = box17503_5_gram96_run16 := by decide +kernel

private theorem box17503_5_gram96_run : box17503_5_gram95_left.bind (run row17503Orientation.signs 19 0x7296728575a192a182a19781a2818271218051a8518791847183518387a184a1a98187318031) = box17503_5_gram96_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x7296728575a192a182a19781a2818271218051a8518791847183518387a184a1a98187318031 box17503_5_gram96_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x7296728575a192a182a19781a2818271218051a85187 box17503_5_gram96_run8_eq (box17503_5_gram96_run16_eq))

def box17503_5_gram96 : Tree 11 := .close 19 0x7296728575a192a182a19781a2818271218051a8518791847183518387a184a1a98187318031
private theorem box17503_5_gram96_checked : box17503_5_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram95_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram96_run (by decide +kernel)

private def box17503_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram95_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031))).map Grid.toRows)
private def box17503_5_gram97_run0 : Option (Grid 11) := box17503_5_gram97_run0Rows.map Grid.ofRows
private theorem box17503_5_gram97_run0_eq : (box17503_5_gram95_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031)) = box17503_5_gram97_run0 := by decide +kernel

private theorem box17503_5_gram97_run : box17503_5_gram95_right.bind (run row17503Orientation.signs 8 0x518353a8a341a0414031438184a18031) = box17503_5_gram97_run0 :=
  box17503_5_gram97_run0_eq

private def box17503_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram97_run0 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram97_left : Option (Grid 11) := box17503_5_gram97_leftRows.map Grid.ofRows
private theorem box17503_5_gram97_left_eq : splitChild? row17503Orientation.signs box17503_5_gram97_run0 0 0 8 10 (-158493211937339) false = box17503_5_gram97_left := by decide +kernel

private def box17503_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram97_run0 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram97_right : Option (Grid 11) := box17503_5_gram97_rightRows.map Grid.ofRows
private theorem box17503_5_gram97_right_eq : splitChild? row17503Orientation.signs box17503_5_gram97_run0 0 0 8 10 (-158493211937339) true = box17503_5_gram97_right := by decide +kernel

private def box17503_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram97_left.bind (run row17503Orientation.signs 4 0x9083938151a89184))).map Grid.toRows)
private def box17503_5_gram98_run0 : Option (Grid 11) := box17503_5_gram98_run0Rows.map Grid.ofRows
private theorem box17503_5_gram98_run0_eq : (box17503_5_gram97_left.bind (run row17503Orientation.signs 4 0x9083938151a89184)) = box17503_5_gram98_run0 := by decide +kernel

private theorem box17503_5_gram98_run : box17503_5_gram97_left.bind (run row17503Orientation.signs 4 0x9083938151a89184) = box17503_5_gram98_run0 :=
  box17503_5_gram98_run0_eq

private def box17503_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram98_run0 0 0 1 10 (56349978900044) false).map Grid.toRows)
private def box17503_5_gram98_left : Option (Grid 11) := box17503_5_gram98_leftRows.map Grid.ofRows
private theorem box17503_5_gram98_left_eq : splitChild? row17503Orientation.signs box17503_5_gram98_run0 0 0 1 10 (56349978900044) false = box17503_5_gram98_left := by decide +kernel

private def box17503_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram98_run0 0 0 1 10 (56349978900044) true).map Grid.toRows)
private def box17503_5_gram98_right : Option (Grid 11) := box17503_5_gram98_rightRows.map Grid.ofRows
private theorem box17503_5_gram98_right_eq : splitChild? row17503Orientation.signs box17503_5_gram98_run0 0 0 1 10 (56349978900044) true = box17503_5_gram98_right := by decide +kernel

private def box17503_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram98_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a984918497a187a175a184a172a1a981a081a251))).map Grid.toRows)
private def box17503_5_gram99_run0 : Option (Grid 11) := box17503_5_gram99_run0Rows.map Grid.ofRows
private theorem box17503_5_gram99_run0_eq : (box17503_5_gram98_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a984918497a187a175a184a172a1a981a081a251)) = box17503_5_gram99_run0 := by decide +kernel

private def box17503_5_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram99_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a9849184))).map Grid.toRows)
private def box17503_5_gram99_run8 : Option (Grid 11) := box17503_5_gram99_run8Rows.map Grid.ofRows
private theorem box17503_5_gram99_run8_eq : (box17503_5_gram99_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a9849184)) = box17503_5_gram99_run8 := by decide +kernel

private def box17503_5_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram99_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a172a1a251a9802130))).map Grid.toRows)
private def box17503_5_gram99_run16 : Option (Grid 11) := box17503_5_gram99_run16Rows.map Grid.ofRows
private theorem box17503_5_gram99_run16_eq : (box17503_5_gram99_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a172a1a251a9802130)) = box17503_5_gram99_run16 := by decide +kernel

private def box17503_5_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram99_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_5_gram99_run24 : Option (Grid 11) := box17503_5_gram99_run24Rows.map Grid.ofRows
private theorem box17503_5_gram99_run24_eq : (box17503_5_gram99_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_5_gram99_run24 := by decide +kernel

private theorem box17503_5_gram99_run : box17503_5_gram98_left.bind (run row17503Orientation.signs 26 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a984918497a187a175a184a172a1a981a081a251) = box17503_5_gram99_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a984918497a187a175a184a172a1a981a081a251 box17503_5_gram99_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a9849184 box17503_5_gram99_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28597a192a182a172a1a251a9802130 box17503_5_gram99_run16_eq (box17503_5_gram99_run24_eq)))

def box17503_5_gram99 : Tree 11 := .close 26 0x21a77296a28597a192a182a172a1a251a9802130321021a951a85187927687a5a984918497a187a175a184a172a1a981a081a251
private theorem box17503_5_gram99_checked : box17503_5_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram98_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram99_run (by decide +kernel)

private def box17503_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram98_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251))).map Grid.toRows)
private def box17503_5_gram100_run0 : Option (Grid 11) := box17503_5_gram100_run0Rows.map Grid.ofRows
private theorem box17503_5_gram100_run0_eq : (box17503_5_gram98_right.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251)) = box17503_5_gram100_run0 := by decide +kernel

private def box17503_5_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram100_run0.bind (run row17503Orientation.signs 7 0x218021308210321021a9927697a1))).map Grid.toRows)
private def box17503_5_gram100_run8 : Option (Grid 11) := box17503_5_gram100_run8Rows.map Grid.ofRows
private theorem box17503_5_gram100_run8_eq : (box17503_5_gram100_run0.bind (run row17503Orientation.signs 7 0x218021308210321021a9927697a1)) = box17503_5_gram100_run8 := by decide +kernel

private theorem box17503_5_gram100_run : box17503_5_gram98_right.bind (run row17503Orientation.signs 15 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251) = box17503_5_gram100_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251 box17503_5_gram100_run0_eq (box17503_5_gram100_run8_eq)

def box17503_5_gram100 : Tree 11 := .close 15 0x218021308210321021a9927697a1a251725121a0a98051a875a1a081a251
private theorem box17503_5_gram100_checked : box17503_5_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram98_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram100_run (by decide +kernel)

def box17503_5_gram98 : Tree 11 := .split 4 0x9083938151a89184 1 10 (56349978900044) box17503_5_gram99 box17503_5_gram100
private theorem box17503_5_gram98_checked : box17503_5_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram97_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram98_run box17503_5_gram98_left_eq box17503_5_gram98_right_eq box17503_5_gram99_checked box17503_5_gram100_checked

private def box17503_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram97_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a05287a175a151a850a8918487a3a381a081))).map Grid.toRows)
private def box17503_5_gram101_run0 : Option (Grid 11) := box17503_5_gram101_run0Rows.map Grid.ofRows
private theorem box17503_5_gram101_run0_eq : (box17503_5_gram97_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a05287a175a151a850a8918487a3a381a081)) = box17503_5_gram101_run0 := by decide +kernel

private def box17503_5_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram101_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a052))).map Grid.toRows)
private def box17503_5_gram101_run8 : Option (Grid 11) := box17503_5_gram101_run8Rows.map Grid.ofRows
private theorem box17503_5_gram101_run8_eq : (box17503_5_gram101_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a052)) = box17503_5_gram101_run8 := by decide +kernel

private def box17503_5_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram101_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a0))).map Grid.toRows)
private def box17503_5_gram101_run16 : Option (Grid 11) := box17503_5_gram101_run16Rows.map Grid.ofRows
private theorem box17503_5_gram101_run16_eq : (box17503_5_gram101_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a0)) = box17503_5_gram101_run16 := by decide +kernel

private def box17503_5_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram101_run16.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_5_gram101_run24 : Option (Grid 11) := box17503_5_gram101_run24Rows.map Grid.ofRows
private theorem box17503_5_gram101_run24_eq : (box17503_5_gram101_run16.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_5_gram101_run24 := by decide +kernel

private theorem box17503_5_gram101_run : box17503_5_gram97_right.bind (run row17503Orientation.signs 26 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a05287a175a151a850a8918487a3a381a081) = box17503_5_gram101_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a05287a175a151a850a8918487a3a381a081 box17503_5_gram101_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a052 box17503_5_gram101_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a8927682a572a5a28597a175a182a0 box17503_5_gram101_run16_eq (box17503_5_gram101_run24_eq)))

def box17503_5_gram101 : Tree 11 := .close 26 0x321021a932a8927682a572a5a28597a175a182a021a0a0529781a251a98050a85187a05287a175a151a850a8918487a3a381a081
private theorem box17503_5_gram101_checked : box17503_5_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram97_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram101_run (by decide +kernel)

def box17503_5_gram97 : Tree 11 := .split 8 0x518353a8a341a0414031438184a18031 8 10 (-158493211937339) box17503_5_gram98 box17503_5_gram101
private theorem box17503_5_gram97_checked : box17503_5_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram95_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram97_run box17503_5_gram97_left_eq box17503_5_gram97_right_eq box17503_5_gram98_checked box17503_5_gram101_checked

def box17503_5_gram95 : Tree 11 := .split 1 0x75a8 1 8 (122614586246532) box17503_5_gram96 box17503_5_gram97
private theorem box17503_5_gram95_checked : box17503_5_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram95_run box17503_5_gram95_left_eq box17503_5_gram95_right_eq box17503_5_gram96_checked box17503_5_gram97_checked

def box17503_5_gram87 : Tree 11 := .split 0 0x0 8 10 (-171261116067001) box17503_5_gram88 box17503_5_gram95
private theorem box17503_5_gram87_checked : box17503_5_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram86_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram87_run box17503_5_gram87_left_eq box17503_5_gram87_right_eq box17503_5_gram88_checked box17503_5_gram95_checked

private def box17503_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram86_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_5_gram102_run0 : Option (Grid 11) := box17503_5_gram102_run0Rows.map Grid.ofRows
private theorem box17503_5_gram102_run0_eq : (box17503_5_gram86_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_5_gram102_run0 := by decide +kernel

private theorem box17503_5_gram102_run : box17503_5_gram86_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_5_gram102_run0 :=
  box17503_5_gram102_run0_eq

private def box17503_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram102_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram102_left : Option (Grid 11) := box17503_5_gram102_leftRows.map Grid.ofRows
private theorem box17503_5_gram102_left_eq : splitChild? row17503Orientation.signs box17503_5_gram102_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram102_left := by decide +kernel

private def box17503_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram102_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram102_right : Option (Grid 11) := box17503_5_gram102_rightRows.map Grid.ofRows
private theorem box17503_5_gram102_right_eq : splitChild? row17503Orientation.signs box17503_5_gram102_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram102_right := by decide +kernel

private theorem box17503_5_gram103_run : box17503_5_gram102_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram102_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram102_left

private def box17503_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram102_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram103_left : Option (Grid 11) := box17503_5_gram103_leftRows.map Grid.ofRows
private theorem box17503_5_gram103_left_eq : splitChild? row17503Orientation.signs box17503_5_gram102_left 0 0 1 8 (122614586246532) false = box17503_5_gram103_left := by decide +kernel

private def box17503_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram102_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram103_right : Option (Grid 11) := box17503_5_gram103_rightRows.map Grid.ofRows
private theorem box17503_5_gram103_right_eq : splitChild? row17503Orientation.signs box17503_5_gram102_left 0 0 1 8 (122614586246532) true = box17503_5_gram103_right := by decide +kernel

private def box17503_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram103_left.bind (run row17503Orientation.signs 8 0x927692a172a1218082a5a28597a18231a9803210a04190412180918484a1a08140818031))).map Grid.toRows)
private def box17503_5_gram104_run0 : Option (Grid 11) := box17503_5_gram104_run0Rows.map Grid.ofRows
private theorem box17503_5_gram104_run0_eq : (box17503_5_gram103_left.bind (run row17503Orientation.signs 8 0x927692a172a1218082a5a28597a18231a9803210a04190412180918484a1a08140818031)) = box17503_5_gram104_run0 := by decide +kernel

private def box17503_5_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram104_run0.bind (run row17503Orientation.signs 8 0x927692a172a1218082a5a28597a18231a9803210))).map Grid.toRows)
private def box17503_5_gram104_run8 : Option (Grid 11) := box17503_5_gram104_run8Rows.map Grid.ofRows
private theorem box17503_5_gram104_run8_eq : (box17503_5_gram104_run0.bind (run row17503Orientation.signs 8 0x927692a172a1218082a5a28597a18231a9803210)) = box17503_5_gram104_run8 := by decide +kernel

private def box17503_5_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram104_run8.bind (run row17503Orientation.signs 2 0x927692a1))).map Grid.toRows)
private def box17503_5_gram104_run16 : Option (Grid 11) := box17503_5_gram104_run16Rows.map Grid.ofRows
private theorem box17503_5_gram104_run16_eq : (box17503_5_gram104_run8.bind (run row17503Orientation.signs 2 0x927692a1)) = box17503_5_gram104_run16 := by decide +kernel

private theorem box17503_5_gram104_run : box17503_5_gram103_left.bind (run row17503Orientation.signs 18 0x927692a172a1218082a5a28597a18231a9803210a04190412180918484a1a08140818031) = box17503_5_gram104_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927692a172a1218082a5a28597a18231a9803210a04190412180918484a1a08140818031 box17503_5_gram104_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927692a172a1218082a5a28597a18231a9803210 box17503_5_gram104_run8_eq (box17503_5_gram104_run16_eq))

def box17503_5_gram104 : Tree 11 := .close 18 0x927692a172a1218082a5a28597a18231a9803210a04190412180918484a1a08140818031
private theorem box17503_5_gram104_checked : box17503_5_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram103_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram104_run (by decide +kernel)

private def box17503_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram103_right.bind (run row17503Orientation.signs 8 0xa041403174839083438191a887a184a19381a0818031))).map Grid.toRows)
private def box17503_5_gram105_run0 : Option (Grid 11) := box17503_5_gram105_run0Rows.map Grid.ofRows
private theorem box17503_5_gram105_run0_eq : (box17503_5_gram103_right.bind (run row17503Orientation.signs 8 0xa041403174839083438191a887a184a19381a0818031)) = box17503_5_gram105_run0 := by decide +kernel

private def box17503_5_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram105_run0.bind (run row17503Orientation.signs 3 0xa04140317483))).map Grid.toRows)
private def box17503_5_gram105_run8 : Option (Grid 11) := box17503_5_gram105_run8Rows.map Grid.ofRows
private theorem box17503_5_gram105_run8_eq : (box17503_5_gram105_run0.bind (run row17503Orientation.signs 3 0xa04140317483)) = box17503_5_gram105_run8 := by decide +kernel

private theorem box17503_5_gram105_run : box17503_5_gram103_right.bind (run row17503Orientation.signs 11 0xa041403174839083438191a887a184a19381a0818031) = box17503_5_gram105_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa041403174839083438191a887a184a19381a0818031 box17503_5_gram105_run0_eq (box17503_5_gram105_run8_eq)

private def box17503_5_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram105_run8 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram105_left : Option (Grid 11) := box17503_5_gram105_leftRows.map Grid.ofRows
private theorem box17503_5_gram105_left_eq : splitChild? row17503Orientation.signs box17503_5_gram105_run8 0 0 1 10 (81885787159368) false = box17503_5_gram105_left := by decide +kernel

private def box17503_5_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram105_run8 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram105_right : Option (Grid 11) := box17503_5_gram105_rightRows.map Grid.ofRows
private theorem box17503_5_gram105_right_eq : splitChild? row17503Orientation.signs box17503_5_gram105_run8 0 0 1 10 (81885787159368) true = box17503_5_gram105_right := by decide +kernel

private def box17503_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram105_left.bind (run row17503Orientation.signs 8 0x927697a172a1a0414031a9803210718387a14381908121a064a771a484a174a190a1a941a041))).map Grid.toRows)
private def box17503_5_gram106_run0 : Option (Grid 11) := box17503_5_gram106_run0Rows.map Grid.ofRows
private theorem box17503_5_gram106_run0_eq : (box17503_5_gram105_left.bind (run row17503Orientation.signs 8 0x927697a172a1a0414031a9803210718387a14381908121a064a771a484a174a190a1a941a041)) = box17503_5_gram106_run0 := by decide +kernel

private def box17503_5_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram106_run0.bind (run row17503Orientation.signs 8 0x927697a172a1a0414031a9803210718387a143819081))).map Grid.toRows)
private def box17503_5_gram106_run8 : Option (Grid 11) := box17503_5_gram106_run8Rows.map Grid.ofRows
private theorem box17503_5_gram106_run8_eq : (box17503_5_gram106_run0.bind (run row17503Orientation.signs 8 0x927697a172a1a0414031a9803210718387a143819081)) = box17503_5_gram106_run8 := by decide +kernel

private def box17503_5_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram106_run8.bind (run row17503Orientation.signs 3 0x927697a172a1))).map Grid.toRows)
private def box17503_5_gram106_run16 : Option (Grid 11) := box17503_5_gram106_run16Rows.map Grid.ofRows
private theorem box17503_5_gram106_run16_eq : (box17503_5_gram106_run8.bind (run row17503Orientation.signs 3 0x927697a172a1)) = box17503_5_gram106_run16 := by decide +kernel

private theorem box17503_5_gram106_run : box17503_5_gram105_left.bind (run row17503Orientation.signs 19 0x927697a172a1a0414031a9803210718387a14381908121a064a771a484a174a190a1a941a041) = box17503_5_gram106_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697a172a1a0414031a9803210718387a14381908121a064a771a484a174a190a1a941a041 box17503_5_gram106_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a172a1a0414031a9803210718387a143819081 box17503_5_gram106_run8_eq (box17503_5_gram106_run16_eq))

private def box17503_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram106_run16 0 0 8 10 (-184029020196663) false).map Grid.toRows)
private def box17503_5_gram106_left : Option (Grid 11) := box17503_5_gram106_leftRows.map Grid.ofRows
private theorem box17503_5_gram106_left_eq : splitChild? row17503Orientation.signs box17503_5_gram106_run16 0 0 8 10 (-184029020196663) false = box17503_5_gram106_left := by decide +kernel

private def box17503_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram106_run16 0 0 8 10 (-184029020196663) true).map Grid.toRows)
private def box17503_5_gram106_right : Option (Grid 11) := box17503_5_gram106_rightRows.map Grid.ofRows
private theorem box17503_5_gram106_right_eq : splitChild? row17503Orientation.signs box17503_5_gram106_run16 0 0 8 10 (-184029020196663) true = box17503_5_gram106_right := by decide +kernel

private def box17503_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram106_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a872964296718387a184a192a140a1a081a980))).map Grid.toRows)
private def box17503_5_gram107_run0 : Option (Grid 11) := box17503_5_gram107_run0Rows.map Grid.ofRows
private theorem box17503_5_gram107_run0_eq : (box17503_5_gram106_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a872964296718387a184a192a140a1a081a980)) = box17503_5_gram107_run0 := by decide +kernel

private def box17503_5_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram107_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a87296))).map Grid.toRows)
private def box17503_5_gram107_run8 : Option (Grid 11) := box17503_5_gram107_run8Rows.map Grid.ofRows
private theorem box17503_5_gram107_run8_eq : (box17503_5_gram107_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a87296)) = box17503_5_gram107_run8 := by decide +kernel

private def box17503_5_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram107_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a1))).map Grid.toRows)
private def box17503_5_gram107_run16 : Option (Grid 11) := box17503_5_gram107_run16Rows.map Grid.ofRows
private theorem box17503_5_gram107_run16_eq : (box17503_5_gram107_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285824397a192a1)) = box17503_5_gram107_run16 := by decide +kernel

private theorem box17503_5_gram107_run : box17503_5_gram106_left.bind (run row17503Orientation.signs 24 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a872964296718387a184a192a140a1a081a980) = box17503_5_gram107_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a872964296718387a184a192a140a1a081a980 box17503_5_gram107_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a87296 box17503_5_gram107_run8_eq (box17503_5_gram107_run16_eq))

def box17503_5_gram107 : Tree 11 := .close 24 0x21a72187729682a5a285824397a192a14381a27142a021a0a98091a890a872964296718387a184a192a140a1a081a980
private theorem box17503_5_gram107_checked : box17503_5_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram106_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram107_run (by decide +kernel)

private def box17503_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram106_right.bind (run row17503Orientation.signs 6 0x53a84276a38553a8729692a1))).map Grid.toRows)
private def box17503_5_gram108_run0 : Option (Grid 11) := box17503_5_gram108_run0Rows.map Grid.ofRows
private theorem box17503_5_gram108_run0_eq : (box17503_5_gram106_right.bind (run row17503Orientation.signs 6 0x53a84276a38553a8729692a1)) = box17503_5_gram108_run0 := by decide +kernel

private theorem box17503_5_gram108_run : box17503_5_gram106_right.bind (run row17503Orientation.signs 6 0x53a84276a38553a8729692a1) = box17503_5_gram108_run0 :=
  box17503_5_gram108_run0_eq

private def box17503_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram108_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram108_left : Option (Grid 11) := box17503_5_gram108_leftRows.map Grid.ofRows
private theorem box17503_5_gram108_left_eq : splitChild? row17503Orientation.signs box17503_5_gram108_run0 0 0 1 8 (134978309259830) false = box17503_5_gram108_left := by decide +kernel

private def box17503_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram108_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram108_right : Option (Grid 11) := box17503_5_gram108_rightRows.map Grid.ofRows
private theorem box17503_5_gram108_right_eq : splitChild? row17503Orientation.signs box17503_5_gram108_run0 0 0 1 8 (134978309259830) true = box17503_5_gram108_right := by decide +kernel

private def box17503_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram108_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031))).map Grid.toRows)
private def box17503_5_gram109_run0 : Option (Grid 11) := box17503_5_gram109_run0Rows.map Grid.ofRows
private theorem box17503_5_gram109_run0_eq : (box17503_5_gram108_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031)) = box17503_5_gram109_run0 := by decide +kernel

private theorem box17503_5_gram109_run : box17503_5_gram108_left.bind (run row17503Orientation.signs 8 0x927692a172a1a251218051a851838031) = box17503_5_gram109_run0 :=
  box17503_5_gram109_run0_eq

def box17503_5_gram109 : Tree 11 := .close 8 0x927692a172a1a251218051a851838031
private theorem box17503_5_gram109_checked : box17503_5_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram109_run (by decide +kernel)

private def box17503_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram108_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a980718387a184a140a1a08190818031))).map Grid.toRows)
private def box17503_5_gram110_run0 : Option (Grid 11) := box17503_5_gram110_run0Rows.map Grid.ofRows
private theorem box17503_5_gram110_run0_eq : (box17503_5_gram108_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a980718387a184a140a1a08190818031)) = box17503_5_gram110_run0 := by decide +kernel

private def box17503_5_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram110_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0))).map Grid.toRows)
private def box17503_5_gram110_run8 : Option (Grid 11) := box17503_5_gram110_run8Rows.map Grid.ofRows
private theorem box17503_5_gram110_run8_eq : (box17503_5_gram110_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0)) = box17503_5_gram110_run8 := by decide +kernel

private def box17503_5_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram110_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_5_gram110_run16 : Option (Grid 11) := box17503_5_gram110_run16Rows.map Grid.ofRows
private theorem box17503_5_gram110_run16_eq : (box17503_5_gram110_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_5_gram110_run16 := by decide +kernel

private theorem box17503_5_gram110_run : box17503_5_gram108_right.bind (run row17503Orientation.signs 17 0x21a77296a285824397a192a1438142a021a0a980718387a184a140a1a08190818031) = box17503_5_gram110_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a285824397a192a1438142a021a0a980718387a184a140a1a08190818031 box17503_5_gram110_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285824397a192a1438142a021a0 box17503_5_gram110_run8_eq (box17503_5_gram110_run16_eq))

def box17503_5_gram110 : Tree 11 := .close 17 0x21a77296a285824397a192a1438142a021a0a980718387a184a140a1a08190818031
private theorem box17503_5_gram110_checked : box17503_5_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram108_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram110_run (by decide +kernel)

def box17503_5_gram108 : Tree 11 := .split 6 0x53a84276a38553a8729692a1 1 8 (134978309259830) box17503_5_gram109 box17503_5_gram110
private theorem box17503_5_gram108_checked : box17503_5_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram106_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram108_run box17503_5_gram108_left_eq box17503_5_gram108_right_eq box17503_5_gram109_checked box17503_5_gram110_checked

def box17503_5_gram106 : Tree 11 := .split 19 0x927697a172a1a0414031a9803210718387a14381908121a064a771a484a174a190a1a941a041 8 10 (-184029020196663) box17503_5_gram107 box17503_5_gram108
private theorem box17503_5_gram106_checked : box17503_5_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram105_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram106_run box17503_5_gram106_left_eq box17503_5_gram106_right_eq box17503_5_gram107_checked box17503_5_gram108_checked

private def box17503_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram105_right.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a94121a091a891a471a4718387a174a1a081))).map Grid.toRows)
private def box17503_5_gram111_run0 : Option (Grid 11) := box17503_5_gram111_run0Rows.map Grid.ofRows
private theorem box17503_5_gram111_run0_eq : (box17503_5_gram105_right.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a94121a091a891a471a4718387a174a1a081)) = box17503_5_gram111_run0 := by decide +kernel

private def box17503_5_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram111_run0.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a941))).map Grid.toRows)
private def box17503_5_gram111_run8 : Option (Grid 11) := box17503_5_gram111_run8Rows.map Grid.ofRows
private theorem box17503_5_gram111_run8_eq : (box17503_5_gram111_run0.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a941)) = box17503_5_gram111_run8 := by decide +kernel

private def box17503_5_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram111_run8.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a172a1a271))).map Grid.toRows)
private def box17503_5_gram111_run16 : Option (Grid 11) := box17503_5_gram111_run16Rows.map Grid.ofRows
private theorem box17503_5_gram111_run16_eq : (box17503_5_gram111_run8.bind (run row17503Orientation.signs 8 0x21a721877296927682a5a28592a172a1a271)) = box17503_5_gram111_run16 := by decide +kernel

private def box17503_5_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram111_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_5_gram111_run24 : Option (Grid 11) := box17503_5_gram111_run24Rows.map Grid.ofRows
private theorem box17503_5_gram111_run24_eq : (box17503_5_gram111_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_5_gram111_run24 := by decide +kernel

private theorem box17503_5_gram111_run : box17503_5_gram105_right.bind (run row17503Orientation.signs 25 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a94121a091a891a471a4718387a174a1a081) = box17503_5_gram111_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a94121a091a891a471a4718387a174a1a081 box17503_5_gram111_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a941 box17503_5_gram111_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a721877296927682a5a28592a172a1a271 box17503_5_gram111_run16_eq (box17503_5_gram111_run24_eq)))

def box17503_5_gram111 : Tree 11 := .close 25 0x21a721877296927682a5a28592a172a1a2718231218082a5a271729697a192a1a94121a091a891a471a4718387a174a1a081
private theorem box17503_5_gram111_checked : box17503_5_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram105_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram111_run (by decide +kernel)

def box17503_5_gram105 : Tree 11 := .split 11 0xa041403174839083438191a887a184a19381a0818031 1 10 (81885787159368) box17503_5_gram106 box17503_5_gram111
private theorem box17503_5_gram105_checked : box17503_5_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram103_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram105_run box17503_5_gram105_left_eq box17503_5_gram105_right_eq box17503_5_gram106_checked box17503_5_gram111_checked

def box17503_5_gram103 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram104 box17503_5_gram105
private theorem box17503_5_gram103_checked : box17503_5_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram102_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram103_run box17503_5_gram103_left_eq box17503_5_gram103_right_eq box17503_5_gram104_checked box17503_5_gram105_checked

private theorem box17503_5_gram112_run : box17503_5_gram102_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram102_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram102_right

private def box17503_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram102_right 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram112_left : Option (Grid 11) := box17503_5_gram112_leftRows.map Grid.ofRows
private theorem box17503_5_gram112_left_eq : splitChild? row17503Orientation.signs box17503_5_gram102_right 0 0 1 8 (122614586246532) false = box17503_5_gram112_left := by decide +kernel

private def box17503_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram102_right 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram112_right : Option (Grid 11) := box17503_5_gram112_rightRows.map Grid.ofRows
private theorem box17503_5_gram112_right_eq : splitChild? row17503Orientation.signs box17503_5_gram102_right 0 0 1 8 (122614586246532) true = box17503_5_gram112_right := by decide +kernel

private def box17503_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram112_left.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a28582313210a081a0419041218040818031))).map Grid.toRows)
private def box17503_5_gram113_run0 : Option (Grid 11) := box17503_5_gram113_run0Rows.map Grid.ofRows
private theorem box17503_5_gram113_run0_eq : (box17503_5_gram112_left.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a28582313210a081a0419041218040818031)) = box17503_5_gram113_run0 := by decide +kernel

private def box17503_5_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram113_run0.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a285))).map Grid.toRows)
private def box17503_5_gram113_run8 : Option (Grid 11) := box17503_5_gram113_run8Rows.map Grid.ofRows
private theorem box17503_5_gram113_run8_eq : (box17503_5_gram113_run0.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a285)) = box17503_5_gram113_run8 := by decide +kernel

private def box17503_5_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram113_run8.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a491a2a0829762))).map Grid.toRows)
private def box17503_5_gram113_run16 : Option (Grid 11) := box17503_5_gram113_run16Rows.map Grid.ofRows
private theorem box17503_5_gram113_run16_eq : (box17503_5_gram113_run8.bind (run row17503Orientation.signs 8 0xa92121a0a9809276a28590a491a2a0829762)) = box17503_5_gram113_run16 := by decide +kernel

private def box17503_5_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram113_run16.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_5_gram113_run24 : Option (Grid 11) := box17503_5_gram113_run24Rows.map Grid.ofRows
private theorem box17503_5_gram113_run24_eq : (box17503_5_gram113_run16.bind (run row17503Orientation.signs 1 0xa921)) = box17503_5_gram113_run24 := by decide +kernel

private theorem box17503_5_gram113_run : box17503_5_gram112_left.bind (run row17503Orientation.signs 25 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a28582313210a081a0419041218040818031) = box17503_5_gram113_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a28582313210a081a0419041218040818031 box17503_5_gram113_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a285 box17503_5_gram113_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa92121a0a9809276a28590a491a2a0829762 box17503_5_gram113_run16_eq (box17503_5_gram113_run24_eq)))

def box17503_5_gram113 : Tree 11 := .close 25 0xa92121a0a9809276a28590a491a2a082976292a172a182a0a980a280218082a5a28582313210a081a0419041218040818031
private theorem box17503_5_gram113_checked : box17503_5_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram112_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram113_run (by decide +kernel)

private def box17503_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram112_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram114_run0 : Option (Grid 11) := box17503_5_gram114_run0Rows.map Grid.ofRows
private theorem box17503_5_gram114_run0_eq : (box17503_5_gram112_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram114_run0 := by decide +kernel

private theorem box17503_5_gram114_run : box17503_5_gram112_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram114_run0 :=
  box17503_5_gram114_run0_eq

private def box17503_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram114_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram114_left : Option (Grid 11) := box17503_5_gram114_leftRows.map Grid.ofRows
private theorem box17503_5_gram114_left_eq : splitChild? row17503Orientation.signs box17503_5_gram114_run0 0 0 1 10 (81885787159368) false = box17503_5_gram114_left := by decide +kernel

private def box17503_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram114_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram114_right : Option (Grid 11) := box17503_5_gram114_rightRows.map Grid.ofRows
private theorem box17503_5_gram114_right_eq : splitChild? row17503Orientation.signs box17503_5_gram114_run0 0 0 1 10 (81885787159368) true = box17503_5_gram114_right := by decide +kernel

private def box17503_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram114_left.bind (run row17503Orientation.signs 5 0xa0414381408184a1a371))).map Grid.toRows)
private def box17503_5_gram115_run0 : Option (Grid 11) := box17503_5_gram115_run0Rows.map Grid.ofRows
private theorem box17503_5_gram115_run0_eq : (box17503_5_gram114_left.bind (run row17503Orientation.signs 5 0xa0414381408184a1a371)) = box17503_5_gram115_run0 := by decide +kernel

private theorem box17503_5_gram115_run : box17503_5_gram114_left.bind (run row17503Orientation.signs 5 0xa0414381408184a1a371) = box17503_5_gram115_run0 :=
  box17503_5_gram115_run0_eq

private def box17503_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram115_run0 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram115_left : Option (Grid 11) := box17503_5_gram115_leftRows.map Grid.ofRows
private theorem box17503_5_gram115_left_eq : splitChild? row17503Orientation.signs box17503_5_gram115_run0 0 0 8 10 (-158493211937339) false = box17503_5_gram115_left := by decide +kernel

private def box17503_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram115_run0 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram115_right : Option (Grid 11) := box17503_5_gram115_rightRows.map Grid.ofRows
private theorem box17503_5_gram115_right_eq : splitChild? row17503Orientation.signs box17503_5_gram115_run0 0 0 8 10 (-158493211937339) true = box17503_5_gram115_right := by decide +kernel

private def box17503_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram115_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481938143819184748387a184a1a981a081))).map Grid.toRows)
private def box17503_5_gram116_run0 : Option (Grid 11) := box17503_5_gram116_run0Rows.map Grid.ofRows
private theorem box17503_5_gram116_run0_eq : (box17503_5_gram115_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481938143819184748387a184a1a981a081)) = box17503_5_gram116_run0 := by decide +kernel

private def box17503_5_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram116_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481))).map Grid.toRows)
private def box17503_5_gram116_run8 : Option (Grid 11) := box17503_5_gram116_run8Rows.map Grid.ofRows
private theorem box17503_5_gram116_run8_eq : (box17503_5_gram116_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481)) = box17503_5_gram116_run8 := by decide +kernel

private def box17503_5_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram116_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a8))).map Grid.toRows)
private def box17503_5_gram116_run16 : Option (Grid 11) := box17503_5_gram116_run16Rows.map Grid.ofRows
private theorem box17503_5_gram116_run16_eq : (box17503_5_gram116_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a8)) = box17503_5_gram116_run16 := by decide +kernel

private def box17503_5_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram116_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1))).map Grid.toRows)
private def box17503_5_gram116_run24 : Option (Grid 11) := box17503_5_gram116_run24Rows.map Grid.ofRows
private theorem box17503_5_gram116_run24_eq : (box17503_5_gram116_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1)) = box17503_5_gram116_run24 := by decide +kernel

private def box17503_5_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram116_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a942969276))).map Grid.toRows)
private def box17503_5_gram116_run32 : Option (Grid 11) := box17503_5_gram116_run32Rows.map Grid.ofRows
private theorem box17503_5_gram116_run32_eq : (box17503_5_gram116_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28582432130321021a942969276)) = box17503_5_gram116_run32 := by decide +kernel

private def box17503_5_gram116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram116_run32.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5))).map Grid.toRows)
private def box17503_5_gram116_run40 : Option (Grid 11) := box17503_5_gram116_run40Rows.map Grid.ofRows
private theorem box17503_5_gram116_run40_eq : (box17503_5_gram116_run32.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5)) = box17503_5_gram116_run40 := by decide +kernel

private theorem box17503_5_gram116_run : box17503_5_gram115_left.bind (run row17503Orientation.signs 45 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481938143819184748387a184a1a981a081) = box17503_5_gram116_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481938143819184748387a184a1a981a081 box17503_5_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481 box17503_5_gram116_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a8 box17503_5_gram116_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1 box17503_5_gram116_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a8927682a572a5a28582432130321021a942969276 box17503_5_gram116_run32_eq (box17503_5_gram116_run40_eq)))))

def box17503_5_gram116 : Tree 11 := .close 45 0x321021a932a8927682a572a5a28582432130321021a94296927697a172514251a98082a575a154a190a1a251a98051a8518390a1a031a98053a890a1a381a371a34171a4908374a17481938143819184748387a184a1a981a081
private theorem box17503_5_gram116_checked : box17503_5_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram116_run (by decide +kernel)

private def box17503_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram115_right.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381512050a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram117_run0 : Option (Grid 11) := box17503_5_gram117_run0Rows.map Grid.ofRows
private theorem box17503_5_gram117_run0_eq : (box17503_5_gram115_right.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381512050a8918487a384a140a1a381a081)) = box17503_5_gram117_run0 := by decide +kernel

private def box17503_5_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram117_run0.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381))).map Grid.toRows)
private def box17503_5_gram117_run8 : Option (Grid 11) := box17503_5_gram117_run8Rows.map Grid.ofRows
private theorem box17503_5_gram117_run8_eq : (box17503_5_gram117_run0.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381)) = box17503_5_gram117_run8 := by decide +kernel

private def box17503_5_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram117_run8.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1))).map Grid.toRows)
private def box17503_5_gram117_run16 : Option (Grid 11) := box17503_5_gram117_run16Rows.map Grid.ofRows
private theorem box17503_5_gram117_run16_eq : (box17503_5_gram117_run8.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1)) = box17503_5_gram117_run16 := by decide +kernel

private def box17503_5_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram117_run16.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251))).map Grid.toRows)
private def box17503_5_gram117_run24 : Option (Grid 11) := box17503_5_gram117_run24Rows.map Grid.ofRows
private theorem box17503_5_gram117_run24_eq : (box17503_5_gram117_run16.bind (run row17503Orientation.signs 8 0x92819241823142a0a280218082402130321021a94296927692a1a2517251)) = box17503_5_gram117_run24 := by decide +kernel

private def box17503_5_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram117_run24.bind (run row17503Orientation.signs 7 0x92819241823142a0a28021808240))).map Grid.toRows)
private def box17503_5_gram117_run32 : Option (Grid 11) := box17503_5_gram117_run32Rows.map Grid.ofRows
private theorem box17503_5_gram117_run32_eq : (box17503_5_gram117_run24.bind (run row17503Orientation.signs 7 0x92819241823142a0a28021808240)) = box17503_5_gram117_run32 := by decide +kernel

private theorem box17503_5_gram117_run : box17503_5_gram115_right.bind (run row17503Orientation.signs 39 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381512050a8918487a384a140a1a381a081) = box17503_5_gram117_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381512050a8918487a384a140a1a381a081 box17503_5_gram117_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381 box17503_5_gram117_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1 box17503_5_gram117_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x92819241823142a0a280218082402130321021a94296927692a1a2517251 box17503_5_gram117_run24_eq (box17503_5_gram117_run32_eq))))

def box17503_5_gram117 : Tree 11 := .close 39 0x92819241823142a0a280218082402130321021a94296927692a1a2517251425121a064a782a597a175a174a154a1a251a98051a871a4908374a174819381512050a8918487a384a140a1a381a081
private theorem box17503_5_gram117_checked : box17503_5_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram117_run (by decide +kernel)

def box17503_5_gram115 : Tree 11 := .split 5 0xa0414381408184a1a371 8 10 (-158493211937339) box17503_5_gram116 box17503_5_gram117
private theorem box17503_5_gram115_checked : box17503_5_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram114_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram115_run box17503_5_gram115_left_eq box17503_5_gram115_right_eq box17503_5_gram116_checked box17503_5_gram117_checked

private def box17503_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram114_right.bind (run row17503Orientation.signs 2 0xa38553a8))).map Grid.toRows)
private def box17503_5_gram118_run0 : Option (Grid 11) := box17503_5_gram118_run0Rows.map Grid.ofRows
private theorem box17503_5_gram118_run0_eq : (box17503_5_gram114_right.bind (run row17503Orientation.signs 2 0xa38553a8)) = box17503_5_gram118_run0 := by decide +kernel

private theorem box17503_5_gram118_run : box17503_5_gram114_right.bind (run row17503Orientation.signs 2 0xa38553a8) = box17503_5_gram118_run0 :=
  box17503_5_gram118_run0_eq

private def box17503_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram118_run0 0 0 8 10 (-158493211937339) false).map Grid.toRows)
private def box17503_5_gram118_left : Option (Grid 11) := box17503_5_gram118_leftRows.map Grid.ofRows
private theorem box17503_5_gram118_left_eq : splitChild? row17503Orientation.signs box17503_5_gram118_run0 0 0 8 10 (-158493211937339) false = box17503_5_gram118_left := by decide +kernel

private def box17503_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram118_run0 0 0 8 10 (-158493211937339) true).map Grid.toRows)
private def box17503_5_gram118_right : Option (Grid 11) := box17503_5_gram118_rightRows.map Grid.ofRows
private theorem box17503_5_gram118_right_eq : splitChild? row17503Orientation.signs box17503_5_gram118_run0 0 0 8 10 (-158493211937339) true = box17503_5_gram118_right := by decide +kernel

private def box17503_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram118_left.bind (run row17503Orientation.signs 6 0xa0414031438153a884a1a381))).map Grid.toRows)
private def box17503_5_gram119_run0 : Option (Grid 11) := box17503_5_gram119_run0Rows.map Grid.ofRows
private theorem box17503_5_gram119_run0_eq : (box17503_5_gram118_left.bind (run row17503Orientation.signs 6 0xa0414031438153a884a1a381)) = box17503_5_gram119_run0 := by decide +kernel

private theorem box17503_5_gram119_run : box17503_5_gram118_left.bind (run row17503Orientation.signs 6 0xa0414031438153a884a1a381) = box17503_5_gram119_run0 :=
  box17503_5_gram119_run0_eq

private def box17503_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram119_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram119_left : Option (Grid 11) := box17503_5_gram119_leftRows.map Grid.ofRows
private theorem box17503_5_gram119_left_eq : splitChild? row17503Orientation.signs box17503_5_gram119_run0 0 0 1 8 (134978309259830) false = box17503_5_gram119_left := by decide +kernel

private def box17503_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram119_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram119_right : Option (Grid 11) := box17503_5_gram119_rightRows.map Grid.ofRows
private theorem box17503_5_gram119_right_eq : splitChild? row17503Orientation.signs box17503_5_gram119_run0 0 0 1 8 (134978309259830) true = box17503_5_gram119_right := by decide +kernel

private def box17503_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram119_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a891845183a08384a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram120_run0 : Option (Grid 11) := box17503_5_gram120_run0Rows.map Grid.ofRows
private theorem box17503_5_gram120_run0_eq : (box17503_5_gram119_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a891845183a08384a1a981a381a0818031)) = box17503_5_gram120_run0 := by decide +kernel

private def box17503_5_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram120_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a8))).map Grid.toRows)
private def box17503_5_gram120_run8 : Option (Grid 11) := box17503_5_gram120_run8Rows.map Grid.ofRows
private theorem box17503_5_gram120_run8_eq : (box17503_5_gram120_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a182a172a1a2512180215051a850a8)) = box17503_5_gram120_run8 := by decide +kernel

private def box17503_5_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram120_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1))).map Grid.toRows)
private def box17503_5_gram120_run16 : Option (Grid 11) := box17503_5_gram120_run16Rows.map Grid.ofRows
private theorem box17503_5_gram120_run16_eq : (box17503_5_gram120_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1)) = box17503_5_gram120_run16 := by decide +kernel

private theorem box17503_5_gram120_run : box17503_5_gram119_left.bind (run row17503Orientation.signs 21 0x21a772969276a28597a192a182a172a1a2512180215051a850a891845183a08384a1a981a381a0818031) = box17503_5_gram120_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a772969276a28597a192a182a172a1a2512180215051a850a891845183a08384a1a981a381a0818031 box17503_5_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a28597a192a182a172a1a2512180215051a850a8 box17503_5_gram120_run8_eq (box17503_5_gram120_run16_eq))

def box17503_5_gram120 : Tree 11 := .close 21 0x21a772969276a28597a192a182a172a1a2512180215051a850a891845183a08384a1a981a381a0818031
private theorem box17503_5_gram120_checked : box17503_5_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram120_run (by decide +kernel)

private def box17503_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram119_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271823121803210729697a192a1a94121a091a8718387a1a0818031))).map Grid.toRows)
private def box17503_5_gram121_run0 : Option (Grid 11) := box17503_5_gram121_run0Rows.map Grid.ofRows
private theorem box17503_5_gram121_run0_eq : (box17503_5_gram119_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271823121803210729697a192a1a94121a091a8718387a1a0818031)) = box17503_5_gram121_run0 := by decide +kernel

private def box17503_5_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram121_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271823121803210729697a1))).map Grid.toRows)
private def box17503_5_gram121_run8 : Option (Grid 11) := box17503_5_gram121_run8Rows.map Grid.ofRows
private theorem box17503_5_gram121_run8_eq : (box17503_5_gram121_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a271823121803210729697a1)) = box17503_5_gram121_run8 := by decide +kernel

private def box17503_5_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram121_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_5_gram121_run16 : Option (Grid 11) := box17503_5_gram121_run16Rows.map Grid.ofRows
private theorem box17503_5_gram121_run16_eq : (box17503_5_gram121_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_5_gram121_run16 := by decide +kernel

private theorem box17503_5_gram121_run : box17503_5_gram119_right.bind (run row17503Orientation.signs 18 0x21a77296a28592a1a271823121803210729697a192a1a94121a091a8718387a1a0818031) = box17503_5_gram121_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a1a271823121803210729697a192a1a94121a091a8718387a1a0818031 box17503_5_gram121_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a1a271823121803210729697a1 box17503_5_gram121_run8_eq (box17503_5_gram121_run16_eq))

def box17503_5_gram121 : Tree 11 := .close 18 0x21a77296a28592a1a271823121803210729697a192a1a94121a091a8718387a1a0818031
private theorem box17503_5_gram121_checked : box17503_5_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram119_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram121_run (by decide +kernel)

def box17503_5_gram119 : Tree 11 := .split 6 0xa0414031438153a884a1a381 1 8 (134978309259830) box17503_5_gram120 box17503_5_gram121
private theorem box17503_5_gram119_checked : box17503_5_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram118_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram119_run box17503_5_gram119_left_eq box17503_5_gram119_right_eq box17503_5_gram120_checked box17503_5_gram121_checked

private def box17503_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram118_right.bind (run row17503Orientation.signs 8 0x518390839381a03153a8918484a1a381))).map Grid.toRows)
private def box17503_5_gram122_run0 : Option (Grid 11) := box17503_5_gram122_run0Rows.map Grid.ofRows
private theorem box17503_5_gram122_run0_eq : (box17503_5_gram118_right.bind (run row17503Orientation.signs 8 0x518390839381a03153a8918484a1a381)) = box17503_5_gram122_run0 := by decide +kernel

private theorem box17503_5_gram122_run : box17503_5_gram118_right.bind (run row17503Orientation.signs 8 0x518390839381a03153a8918484a1a381) = box17503_5_gram122_run0 :=
  box17503_5_gram122_run0_eq

private def box17503_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram122_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram122_left : Option (Grid 11) := box17503_5_gram122_leftRows.map Grid.ofRows
private theorem box17503_5_gram122_left_eq : splitChild? row17503Orientation.signs box17503_5_gram122_run0 0 0 1 8 (134978309259830) false = box17503_5_gram122_left := by decide +kernel

private def box17503_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram122_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram122_right : Option (Grid 11) := box17503_5_gram122_rightRows.map Grid.ofRows
private theorem box17503_5_gram122_right_eq : splitChild? row17503Orientation.signs box17503_5_gram122_run0 0 0 1 8 (134978309259830) true = box17503_5_gram122_right := by decide +kernel

private def box17503_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram122_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram123_run0 : Option (Grid 11) := box17503_5_gram123_run0Rows.map Grid.ofRows
private theorem box17503_5_gram123_run0_eq : (box17503_5_gram122_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a8918484a1a0818031)) = box17503_5_gram123_run0 := by decide +kernel

private def box17503_5_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram123_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a980))).map Grid.toRows)
private def box17503_5_gram123_run8 : Option (Grid 11) := box17503_5_gram123_run8Rows.map Grid.ofRows
private theorem box17503_5_gram123_run8_eq : (box17503_5_gram123_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a980)) = box17503_5_gram123_run8 := by decide +kernel

private theorem box17503_5_gram123_run : box17503_5_gram122_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a251a9802180215051a850a8918484a1a0818031) = box17503_5_gram123_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a251a9802180215051a850a8918484a1a0818031 box17503_5_gram123_run0_eq (box17503_5_gram123_run8_eq)

def box17503_5_gram123 : Tree 11 := .close 14 0x927697a192a172a1a251a9802180215051a850a8918484a1a0818031
private theorem box17503_5_gram123_checked : box17503_5_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram122_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram123_run (by decide +kernel)

private def box17503_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram122_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a890a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram124_run0 : Option (Grid 11) := box17503_5_gram124_run0Rows.map Grid.ofRows
private theorem box17503_5_gram124_run0_eq : (box17503_5_gram122_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a890a1a981a0818031)) = box17503_5_gram124_run0 := by decide +kernel

private def box17503_5_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram124_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980))).map Grid.toRows)
private def box17503_5_gram124_run8 : Option (Grid 11) := box17503_5_gram124_run8Rows.map Grid.ofRows
private theorem box17503_5_gram124_run8_eq : (box17503_5_gram124_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a0a980)) = box17503_5_gram124_run8 := by decide +kernel

private theorem box17503_5_gram124_run : box17503_5_gram122_right.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1a25182a0a9802180215051a850a890a1a981a0818031) = box17503_5_gram124_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a25182a0a9802180215051a850a890a1a981a0818031 box17503_5_gram124_run0_eq (box17503_5_gram124_run8_eq)

def box17503_5_gram124 : Tree 11 := .close 16 0x21a77296a28597a192a1a25182a0a9802180215051a850a890a1a981a0818031
private theorem box17503_5_gram124_checked : box17503_5_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram122_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram124_run (by decide +kernel)

def box17503_5_gram122 : Tree 11 := .split 8 0x518390839381a03153a8918484a1a381 1 8 (134978309259830) box17503_5_gram123 box17503_5_gram124
private theorem box17503_5_gram122_checked : box17503_5_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram118_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram122_run box17503_5_gram122_left_eq box17503_5_gram122_right_eq box17503_5_gram123_checked box17503_5_gram124_checked

def box17503_5_gram118 : Tree 11 := .split 2 0xa38553a8 8 10 (-158493211937339) box17503_5_gram119 box17503_5_gram122
private theorem box17503_5_gram118_checked : box17503_5_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram118_run box17503_5_gram118_left_eq box17503_5_gram118_right_eq box17503_5_gram119_checked box17503_5_gram122_checked

def box17503_5_gram114 : Tree 11 := .split 1 0x8031 1 10 (81885787159368) box17503_5_gram115 box17503_5_gram118
private theorem box17503_5_gram114_checked : box17503_5_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram114_run box17503_5_gram114_left_eq box17503_5_gram114_right_eq box17503_5_gram115_checked box17503_5_gram118_checked

def box17503_5_gram112 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram113 box17503_5_gram114
private theorem box17503_5_gram112_checked : box17503_5_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram102_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram112_run box17503_5_gram112_left_eq box17503_5_gram112_right_eq box17503_5_gram113_checked box17503_5_gram114_checked

def box17503_5_gram102 : Tree 11 := .split 1 0x84a1 8 10 (-171261116067001) box17503_5_gram103 box17503_5_gram112
private theorem box17503_5_gram102_checked : box17503_5_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram86_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram102_run box17503_5_gram102_left_eq box17503_5_gram102_right_eq box17503_5_gram103_checked box17503_5_gram112_checked

def box17503_5_gram86 : Tree 11 := .split 0 0x0 1 10 (69117883029706) box17503_5_gram87 box17503_5_gram102
theorem box17503_5_gram86_checked : box17503_5_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram86_run box17503_5_gram86_left_eq box17503_5_gram86_right_eq box17503_5_gram87_checked box17503_5_gram102_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
