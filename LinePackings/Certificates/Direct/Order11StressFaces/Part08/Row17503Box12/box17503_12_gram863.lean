module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram862_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_12_gram863_run0 : Option (Grid 11) := box17503_12_gram863_run0Rows.map Grid.ofRows
private theorem box17503_12_gram863_run0_eq : (box17503_12_gram862_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_12_gram863_run0 := by decide +kernel

private theorem box17503_12_gram863_run : box17503_12_gram862_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_12_gram863_run0 :=
  box17503_12_gram863_run0_eq

private def box17503_12_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram863_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram863_left : Option (Grid 11) := box17503_12_gram863_leftRows.map Grid.ofRows
private theorem box17503_12_gram863_left_eq : splitChild? row17503Orientation.signs box17503_12_gram863_run0 0 0 1 8 (127412003606019) false = box17503_12_gram863_left := by decide +kernel

private def box17503_12_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram863_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram863_right : Option (Grid 11) := box17503_12_gram863_rightRows.map Grid.ofRows
private theorem box17503_12_gram863_right_eq : splitChild? row17503Orientation.signs box17503_12_gram863_run0 0 0 1 8 (127412003606019) true = box17503_12_gram863_right := by decide +kernel

private def box17503_12_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram863_left.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_12_gram864_run0 : Option (Grid 11) := box17503_12_gram864_run0Rows.map Grid.ofRows
private theorem box17503_12_gram864_run0_eq : (box17503_12_gram863_left.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_12_gram864_run0 := by decide +kernel

private theorem box17503_12_gram864_run : box17503_12_gram863_left.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_12_gram864_run0 :=
  box17503_12_gram864_run0_eq

private def box17503_12_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram864_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram864_left : Option (Grid 11) := box17503_12_gram864_leftRows.map Grid.ofRows
private theorem box17503_12_gram864_left_eq : splitChild? row17503Orientation.signs box17503_12_gram864_run0 0 0 1 10 (112815980040712) false = box17503_12_gram864_left := by decide +kernel

private def box17503_12_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram864_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram864_right : Option (Grid 11) := box17503_12_gram864_rightRows.map Grid.ofRows
private theorem box17503_12_gram864_right_eq : splitChild? row17503Orientation.signs box17503_12_gram864_run0 0 0 1 10 (112815980040712) true = box17503_12_gram864_right := by decide +kernel

private def box17503_12_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram864_left.bind (run row17503Orientation.signs 6 0x5183904153a884a1a381a371))).map Grid.toRows)
private def box17503_12_gram865_run0 : Option (Grid 11) := box17503_12_gram865_run0Rows.map Grid.ofRows
private theorem box17503_12_gram865_run0_eq : (box17503_12_gram864_left.bind (run row17503Orientation.signs 6 0x5183904153a884a1a381a371)) = box17503_12_gram865_run0 := by decide +kernel

private theorem box17503_12_gram865_run : box17503_12_gram864_left.bind (run row17503Orientation.signs 6 0x5183904153a884a1a381a371) = box17503_12_gram865_run0 :=
  box17503_12_gram865_run0_eq

private def box17503_12_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram865_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram865_left : Option (Grid 11) := box17503_12_gram865_leftRows.map Grid.ofRows
private theorem box17503_12_gram865_left_eq : splitChild? row17503Orientation.signs box17503_12_gram865_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram865_left := by decide +kernel

private def box17503_12_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram865_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram865_right : Option (Grid 11) := box17503_12_gram865_rightRows.map Grid.ofRows
private theorem box17503_12_gram865_right_eq : splitChild? row17503Orientation.signs box17503_12_gram865_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram865_right := by decide +kernel

private def box17503_12_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram865_left.bind (run row17503Orientation.signs 7 0x9184a25184a0a98051a882a5a081))).map Grid.toRows)
private def box17503_12_gram866_run0 : Option (Grid 11) := box17503_12_gram866_run0Rows.map Grid.ofRows
private theorem box17503_12_gram866_run0_eq : (box17503_12_gram865_left.bind (run row17503Orientation.signs 7 0x9184a25184a0a98051a882a5a081)) = box17503_12_gram866_run0 := by decide +kernel

private theorem box17503_12_gram866_run : box17503_12_gram865_left.bind (run row17503Orientation.signs 7 0x9184a25184a0a98051a882a5a081) = box17503_12_gram866_run0 :=
  box17503_12_gram866_run0_eq

private def box17503_12_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram866_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram866_left : Option (Grid 11) := box17503_12_gram866_leftRows.map Grid.ofRows
private theorem box17503_12_gram866_left_eq : splitChild? row17503Orientation.signs box17503_12_gram866_run0 0 0 1 8 (115346340908974) false = box17503_12_gram866_left := by decide +kernel

private def box17503_12_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram866_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram866_right : Option (Grid 11) := box17503_12_gram866_rightRows.map Grid.ofRows
private theorem box17503_12_gram866_right_eq : splitChild? row17503Orientation.signs box17503_12_gram866_run0 0 0 1 8 (115346340908974) true = box17503_12_gram866_right := by decide +kernel

private def box17503_12_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram866_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a28182a0a9802180918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram867_run0 : Option (Grid 11) := box17503_12_gram867_run0Rows.map Grid.ofRows
private theorem box17503_12_gram867_run0_eq : (box17503_12_gram866_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a1a28182a0a9802180918484a1a0818031)) = box17503_12_gram867_run0 := by decide +kernel

private def box17503_12_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram867_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a1))).map Grid.toRows)
private def box17503_12_gram867_run8 : Option (Grid 11) := box17503_12_gram867_run8Rows.map Grid.ofRows
private theorem box17503_12_gram867_run8_eq : (box17503_12_gram867_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a1)) = box17503_12_gram867_run8 := by decide +kernel

private theorem box17503_12_gram867_run : box17503_12_gram866_left.bind (run row17503Orientation.signs 14 0x21a77296a28597a192a182a1a28182a0a9802180918484a1a0818031) = box17503_12_gram867_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a182a1a28182a0a9802180918484a1a0818031 box17503_12_gram867_run0_eq (box17503_12_gram867_run8_eq)

def box17503_12_gram867 : Tree 11 := .close 14 0x21a77296a28597a192a182a1a28182a0a9802180918484a1a0818031
private theorem box17503_12_gram867_checked : box17503_12_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram866_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram867_run (by decide +kernel)

private def box17503_12_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram866_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1408182a084a190a193814381a0818031))).map Grid.toRows)
private def box17503_12_gram868_run0 : Option (Grid 11) := box17503_12_gram868_run0Rows.map Grid.ofRows
private theorem box17503_12_gram868_run0_eq : (box17503_12_gram866_right.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1408182a084a190a193814381a0818031)) = box17503_12_gram868_run0 := by decide +kernel

private def box17503_12_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram868_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1))).map Grid.toRows)
private def box17503_12_gram868_run8 : Option (Grid 11) := box17503_12_gram868_run8Rows.map Grid.ofRows
private theorem box17503_12_gram868_run8_eq : (box17503_12_gram868_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1)) = box17503_12_gram868_run8 := by decide +kernel

private def box17503_12_gram868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram868_run8.bind (run row17503Orientation.signs 5 0x809490a2a082905292a1))).map Grid.toRows)
private def box17503_12_gram868_run16 : Option (Grid 11) := box17503_12_gram868_run16Rows.map Grid.ofRows
private theorem box17503_12_gram868_run16_eq : (box17503_12_gram868_run8.bind (run row17503Orientation.signs 5 0x809490a2a082905292a1)) = box17503_12_gram868_run16 := by decide +kernel

private theorem box17503_12_gram868_run : box17503_12_gram866_right.bind (run row17503Orientation.signs 21 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1408182a084a190a193814381a0818031) = box17503_12_gram868_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1408182a084a190a193814381a0818031 box17503_12_gram868_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1 box17503_12_gram868_run8_eq (box17503_12_gram868_run16_eq))

def box17503_12_gram868 : Tree 11 := .close 21 0x809490a2a082905292a182a021a0a98050a8a2859084954354a1408182a084a190a193814381a0818031
private theorem box17503_12_gram868_checked : box17503_12_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram866_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram868_run (by decide +kernel)

def box17503_12_gram866 : Tree 11 := .split 7 0x9184a25184a0a98051a882a5a081 1 8 (115346340908974) box17503_12_gram867 box17503_12_gram868
private theorem box17503_12_gram866_checked : box17503_12_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram865_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram866_run box17503_12_gram866_left_eq box17503_12_gram866_right_eq box17503_12_gram867_checked box17503_12_gram868_checked

private def box17503_12_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram865_right.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a053a851a850a887a384a1a381a0814081))).map Grid.toRows)
private def box17503_12_gram869_run0 : Option (Grid 11) := box17503_12_gram869_run0Rows.map Grid.ofRows
private theorem box17503_12_gram869_run0_eq : (box17503_12_gram865_right.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a053a851a850a887a384a1a381a0814081)) = box17503_12_gram869_run0 := by decide +kernel

private def box17503_12_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram869_run0.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a0))).map Grid.toRows)
private def box17503_12_gram869_run8 : Option (Grid 11) := box17503_12_gram869_run8Rows.map Grid.ofRows
private theorem box17503_12_gram869_run8_eq : (box17503_12_gram869_run0.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a0)) = box17503_12_gram869_run8 := by decide +kernel

private def box17503_12_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram869_run8.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a0))).map Grid.toRows)
private def box17503_12_gram869_run16 : Option (Grid 11) := box17503_12_gram869_run16Rows.map Grid.ofRows
private theorem box17503_12_gram869_run16_eq : (box17503_12_gram869_run8.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a0)) = box17503_12_gram869_run16 := by decide +kernel

private def box17503_12_gram869_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram869_run16.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8))).map Grid.toRows)
private def box17503_12_gram869_run24 : Option (Grid 11) := box17503_12_gram869_run24Rows.map Grid.ofRows
private theorem box17503_12_gram869_run24_eq : (box17503_12_gram869_run16.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8)) = box17503_12_gram869_run24 := by decide +kernel

private def box17503_12_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram869_run24.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a1))).map Grid.toRows)
private def box17503_12_gram869_run32 : Option (Grid 11) := box17503_12_gram869_run32Rows.map Grid.ofRows
private theorem box17503_12_gram869_run32_eq : (box17503_12_gram869_run24.bind (run row17503Orientation.signs 8 0xa980a840a920842042989276a2859084a082905292a172a1)) = box17503_12_gram869_run32 := by decide +kernel

private def box17503_12_gram869_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram869_run32.bind (run row17503Orientation.signs 4 0xa980a840a9208420))).map Grid.toRows)
private def box17503_12_gram869_run40 : Option (Grid 11) := box17503_12_gram869_run40Rows.map Grid.ofRows
private theorem box17503_12_gram869_run40_eq : (box17503_12_gram869_run32.bind (run row17503Orientation.signs 4 0xa980a840a9208420)) = box17503_12_gram869_run40 := by decide +kernel

private theorem box17503_12_gram869_run : box17503_12_gram865_right.bind (run row17503Orientation.signs 44 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a053a851a850a887a384a1a381a0814081) = box17503_12_gram869_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a053a851a850a887a384a1a381a0814081 box17503_12_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a0 box17503_12_gram869_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a0 box17503_12_gram869_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8 box17503_12_gram869_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa980a840a920842042989276a2859084a082905292a172a1 box17503_12_gram869_run32_eq (box17503_12_gram869_run40_eq)))))

def box17503_12_gram869 : Tree 11 := .close 44 0xa980a840a920842042989276a2859084a082905292a172a190a1978182a042a0a9802180213032a8a28591849543904393814381904184a082a09184718387a154a14081a25184a053a851a850a887a384a1a381a0814081
private theorem box17503_12_gram869_checked : box17503_12_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram865_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram869_run (by decide +kernel)

def box17503_12_gram865 : Tree 11 := .split 6 0x5183904153a884a1a381a371 8 10 (-137670265682879) box17503_12_gram866 box17503_12_gram869
private theorem box17503_12_gram865_checked : box17503_12_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram864_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram865_run box17503_12_gram865_left_eq box17503_12_gram865_right_eq box17503_12_gram866_checked box17503_12_gram869_checked

private def box17503_12_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram864_right.bind (run row17503Orientation.signs 3 0x904191a451a4))).map Grid.toRows)
private def box17503_12_gram870_run0 : Option (Grid 11) := box17503_12_gram870_run0Rows.map Grid.ofRows
private theorem box17503_12_gram870_run0_eq : (box17503_12_gram864_right.bind (run row17503Orientation.signs 3 0x904191a451a4)) = box17503_12_gram870_run0 := by decide +kernel

private theorem box17503_12_gram870_run : box17503_12_gram864_right.bind (run row17503Orientation.signs 3 0x904191a451a4) = box17503_12_gram870_run0 :=
  box17503_12_gram870_run0_eq

private def box17503_12_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram870_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram870_left : Option (Grid 11) := box17503_12_gram870_leftRows.map Grid.ofRows
private theorem box17503_12_gram870_left_eq : splitChild? row17503Orientation.signs box17503_12_gram870_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram870_left := by decide +kernel

private def box17503_12_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram870_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram870_right : Option (Grid 11) := box17503_12_gram870_rightRows.map Grid.ofRows
private theorem box17503_12_gram870_right_eq : splitChild? row17503Orientation.signs box17503_12_gram870_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram870_right := by decide +kernel

private def box17503_12_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram870_left.bind (run row17503Orientation.signs 7 0x90a182a5a285918484a1a981a081))).map Grid.toRows)
private def box17503_12_gram871_run0 : Option (Grid 11) := box17503_12_gram871_run0Rows.map Grid.ofRows
private theorem box17503_12_gram871_run0_eq : (box17503_12_gram870_left.bind (run row17503Orientation.signs 7 0x90a182a5a285918484a1a981a081)) = box17503_12_gram871_run0 := by decide +kernel

private theorem box17503_12_gram871_run : box17503_12_gram870_left.bind (run row17503Orientation.signs 7 0x90a182a5a285918484a1a981a081) = box17503_12_gram871_run0 :=
  box17503_12_gram871_run0_eq

private def box17503_12_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram871_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram871_left : Option (Grid 11) := box17503_12_gram871_leftRows.map Grid.ofRows
private theorem box17503_12_gram871_left_eq : splitChild? row17503Orientation.signs box17503_12_gram871_run0 0 0 1 8 (115346340908974) false = box17503_12_gram871_left := by decide +kernel

private def box17503_12_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram871_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram871_right : Option (Grid 11) := box17503_12_gram871_rightRows.map Grid.ofRows
private theorem box17503_12_gram871_right_eq : splitChild? row17503Orientation.signs box17503_12_gram871_run0 0 0 1 8 (115346340908974) true = box17503_12_gram871_right := by decide +kernel

private def box17503_12_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram871_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a285908484a082a0a9802180a081908140818031))).map Grid.toRows)
private def box17503_12_gram872_run0 : Option (Grid 11) := box17503_12_gram872_run0Rows.map Grid.ofRows
private theorem box17503_12_gram872_run0_eq : (box17503_12_gram871_left.bind (run row17503Orientation.signs 8 0x809490a2a08292a1a285908484a082a0a9802180a081908140818031)) = box17503_12_gram872_run0 := by decide +kernel

private def box17503_12_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram872_run0.bind (run row17503Orientation.signs 6 0x809490a2a08292a1a2859084))).map Grid.toRows)
private def box17503_12_gram872_run8 : Option (Grid 11) := box17503_12_gram872_run8Rows.map Grid.ofRows
private theorem box17503_12_gram872_run8_eq : (box17503_12_gram872_run0.bind (run row17503Orientation.signs 6 0x809490a2a08292a1a2859084)) = box17503_12_gram872_run8 := by decide +kernel

private theorem box17503_12_gram872_run : box17503_12_gram871_left.bind (run row17503Orientation.signs 14 0x809490a2a08292a1a285908484a082a0a9802180a081908140818031) = box17503_12_gram872_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490a2a08292a1a285908484a082a0a9802180a081908140818031 box17503_12_gram872_run0_eq (box17503_12_gram872_run8_eq)

def box17503_12_gram872 : Tree 11 := .close 14 0x809490a2a08292a1a285908484a082a0a9802180a081908140818031
private theorem box17503_12_gram872_checked : box17503_12_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram871_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram872_run (by decide +kernel)

private def box17503_12_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram871_right.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a9802180215051a850a884a1a08190818031))).map Grid.toRows)
private def box17503_12_gram873_run0 : Option (Grid 11) := box17503_12_gram873_run0Rows.map Grid.ofRows
private theorem box17503_12_gram873_run0_eq : (box17503_12_gram871_right.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a9802180215051a850a884a1a08190818031)) = box17503_12_gram873_run0 := by decide +kernel

private def box17503_12_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram873_run0.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a980))).map Grid.toRows)
private def box17503_12_gram873_run8 : Option (Grid 11) := box17503_12_gram873_run8Rows.map Grid.ofRows
private theorem box17503_12_gram873_run8_eq : (box17503_12_gram873_run0.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a980)) = box17503_12_gram873_run8 := by decide +kernel

private def box17503_12_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram873_run8.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a2856052))).map Grid.toRows)
private def box17503_12_gram873_run16 : Option (Grid 11) := box17503_12_gram873_run16Rows.map Grid.ofRows
private theorem box17503_12_gram873_run16_eq : (box17503_12_gram873_run8.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a2856052)) = box17503_12_gram873_run16 := by decide +kernel

private def box17503_12_gram873_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram873_run16.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a1))).map Grid.toRows)
private def box17503_12_gram873_run24 : Option (Grid 11) := box17503_12_gram873_run24Rows.map Grid.ofRows
private theorem box17503_12_gram873_run24_eq : (box17503_12_gram873_run16.bind (run row17503Orientation.signs 8 0xa27172612180824042762176a285619491a272a1)) = box17503_12_gram873_run24 := by decide +kernel

private def box17503_12_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram873_run24.bind (run row17503Orientation.signs 2 0xa2717261))).map Grid.toRows)
private def box17503_12_gram873_run32 : Option (Grid 11) := box17503_12_gram873_run32Rows.map Grid.ofRows
private theorem box17503_12_gram873_run32_eq : (box17503_12_gram873_run24.bind (run row17503Orientation.signs 2 0xa2717261)) = box17503_12_gram873_run32 := by decide +kernel

private theorem box17503_12_gram873_run : box17503_12_gram871_right.bind (run row17503Orientation.signs 34 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a9802180215051a850a884a1a08190818031) = box17503_12_gram873_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a9802180215051a850a884a1a08190818031 box17503_12_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a980 box17503_12_gram873_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a2856052 box17503_12_gram873_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa27172612180824042762176a285619491a272a1 box17503_12_gram873_run24_eq (box17503_12_gram873_run32_eq))))

def box17503_12_gram873 : Tree 11 := .close 34 0xa27172612180824042762176a285619491a272a142a182a06480218061207296a285605274a192a174814081a25182a042a0a9802180215051a850a884a1a08190818031
private theorem box17503_12_gram873_checked : box17503_12_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram871_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram873_run (by decide +kernel)

def box17503_12_gram871 : Tree 11 := .split 7 0x90a182a5a285918484a1a981a081 1 8 (115346340908974) box17503_12_gram872 box17503_12_gram873
private theorem box17503_12_gram871_checked : box17503_12_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram870_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram871_run box17503_12_gram871_left_eq box17503_12_gram871_right_eq box17503_12_gram872_checked box17503_12_gram873_checked

private def box17503_12_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram870_right.bind (run row17503Orientation.signs 8 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285904184a082a04081a25184a051a8a081))).map Grid.toRows)
private def box17503_12_gram874_run0 : Option (Grid 11) := box17503_12_gram874_run0Rows.map Grid.ofRows
private theorem box17503_12_gram874_run0_eq : (box17503_12_gram870_right.bind (run row17503Orientation.signs 8 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285904184a082a04081a25184a051a8a081)) = box17503_12_gram874_run0 := by decide +kernel

private def box17503_12_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram874_run0.bind (run row17503Orientation.signs 8 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285))).map Grid.toRows)
private def box17503_12_gram874_run8 : Option (Grid 11) := box17503_12_gram874_run8Rows.map Grid.ofRows
private theorem box17503_12_gram874_run8_eq : (box17503_12_gram874_run0.bind (run row17503Orientation.signs 8 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285)) = box17503_12_gram874_run8 := by decide +kernel

private def box17503_12_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram874_run8.bind (run row17503Orientation.signs 8 0x809490a292a190814081a941927691a2))).map Grid.toRows)
private def box17503_12_gram874_run16 : Option (Grid 11) := box17503_12_gram874_run16Rows.map Grid.ofRows
private theorem box17503_12_gram874_run16_eq : (box17503_12_gram874_run8.bind (run row17503Orientation.signs 8 0x809490a292a190814081a941927691a2)) = box17503_12_gram874_run16 := by decide +kernel

private theorem box17503_12_gram874_run : box17503_12_gram870_right.bind (run row17503Orientation.signs 24 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285904184a082a04081a25184a051a8a081) = box17503_12_gram874_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285904184a082a04081a25184a051a8a081 box17503_12_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285 box17503_12_gram874_run8_eq (box17503_12_gram874_run16_eq))

def box17503_12_gram874 : Tree 11 := .close 24 0x809490a292a190814081a941927691a2a08272a12180a28582a021a0a980a285904184a082a04081a25184a051a8a081
private theorem box17503_12_gram874_checked : box17503_12_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram870_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram874_run (by decide +kernel)

def box17503_12_gram870 : Tree 11 := .split 3 0x904191a451a4 8 10 (-137670265682879) box17503_12_gram871 box17503_12_gram874
private theorem box17503_12_gram870_checked : box17503_12_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram864_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram870_run box17503_12_gram870_left_eq box17503_12_gram870_right_eq box17503_12_gram871_checked box17503_12_gram874_checked

def box17503_12_gram864 : Tree 11 := .split 4 0xa041408184a18031 1 10 (112815980040712) box17503_12_gram865 box17503_12_gram870
private theorem box17503_12_gram864_checked : box17503_12_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram863_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram864_run box17503_12_gram864_left_eq box17503_12_gram864_right_eq box17503_12_gram865_checked box17503_12_gram870_checked

private def box17503_12_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram863_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_12_gram875_run0 : Option (Grid 11) := box17503_12_gram875_run0Rows.map Grid.ofRows
private theorem box17503_12_gram875_run0_eq : (box17503_12_gram863_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_12_gram875_run0 := by decide +kernel

private theorem box17503_12_gram875_run : box17503_12_gram863_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_12_gram875_run0 :=
  box17503_12_gram875_run0_eq

private def box17503_12_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram875_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram875_left : Option (Grid 11) := box17503_12_gram875_leftRows.map Grid.ofRows
private theorem box17503_12_gram875_left_eq : splitChild? row17503Orientation.signs box17503_12_gram875_run0 0 0 1 10 (112815980040712) false = box17503_12_gram875_left := by decide +kernel

private def box17503_12_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram875_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram875_right : Option (Grid 11) := box17503_12_gram875_rightRows.map Grid.ofRows
private theorem box17503_12_gram875_right_eq : splitChild? row17503Orientation.signs box17503_12_gram875_run0 0 0 1 10 (112815980040712) true = box17503_12_gram875_right := by decide +kernel

private theorem box17503_12_gram876_run : box17503_12_gram875_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram875_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram875_left

private def box17503_12_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram875_left 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram876_left : Option (Grid 11) := box17503_12_gram876_leftRows.map Grid.ofRows
private theorem box17503_12_gram876_left_eq : splitChild? row17503Orientation.signs box17503_12_gram875_left 0 0 8 10 (-137670265682879) false = box17503_12_gram876_left := by decide +kernel

private def box17503_12_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram875_left 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram876_right : Option (Grid 11) := box17503_12_gram876_rightRows.map Grid.ofRows
private theorem box17503_12_gram876_right_eq : splitChild? row17503Orientation.signs box17503_12_gram875_left 0 0 8 10 (-137670265682879) true = box17503_12_gram876_right := by decide +kernel

private def box17503_12_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram876_left.bind (run row17503Orientation.signs 8 0xa04140314381903191a882a5a28584a1))).map Grid.toRows)
private def box17503_12_gram877_run0 : Option (Grid 11) := box17503_12_gram877_run0Rows.map Grid.ofRows
private theorem box17503_12_gram877_run0_eq : (box17503_12_gram876_left.bind (run row17503Orientation.signs 8 0xa04140314381903191a882a5a28584a1)) = box17503_12_gram877_run0 := by decide +kernel

private theorem box17503_12_gram877_run : box17503_12_gram876_left.bind (run row17503Orientation.signs 8 0xa04140314381903191a882a5a28584a1) = box17503_12_gram877_run0 :=
  box17503_12_gram877_run0_eq

private def box17503_12_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram877_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram877_left : Option (Grid 11) := box17503_12_gram877_leftRows.map Grid.ofRows
private theorem box17503_12_gram877_left_eq : splitChild? row17503Orientation.signs box17503_12_gram877_run0 0 0 1 8 (139477666303064) false = box17503_12_gram877_left := by decide +kernel

private def box17503_12_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram877_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram877_right : Option (Grid 11) := box17503_12_gram877_rightRows.map Grid.ofRows
private theorem box17503_12_gram877_right_eq : splitChild? row17503Orientation.signs box17503_12_gram877_run0 0 0 1 8 (139477666303064) true = box17503_12_gram877_right := by decide +kernel

private def box17503_12_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram877_left.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a081908140819083a04384a1a3819381438140818031))).map Grid.toRows)
private def box17503_12_gram878_run0 : Option (Grid 11) := box17503_12_gram878_run0Rows.map Grid.ofRows
private theorem box17503_12_gram878_run0_eq : (box17503_12_gram877_left.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a081908140819083a04384a1a3819381438140818031)) = box17503_12_gram878_run0 := by decide +kernel

private def box17503_12_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram878_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a08190814081))).map Grid.toRows)
private def box17503_12_gram878_run8 : Option (Grid 11) := box17503_12_gram878_run8Rows.map Grid.ofRows
private theorem box17503_12_gram878_run8_eq : (box17503_12_gram878_run0.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a08190814081)) = box17503_12_gram878_run8 := by decide +kernel

private def box17503_12_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram878_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a0))).map Grid.toRows)
private def box17503_12_gram878_run16 : Option (Grid 11) := box17503_12_gram878_run16Rows.map Grid.ofRows
private theorem box17503_12_gram878_run16_eq : (box17503_12_gram878_run8.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a0)) = box17503_12_gram878_run16 := by decide +kernel

private def box17503_12_gram878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram878_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692))).map Grid.toRows)
private def box17503_12_gram878_run24 : Option (Grid 11) := box17503_12_gram878_run24Rows.map Grid.ofRows
private theorem box17503_12_gram878_run24_eq : (box17503_12_gram878_run16.bind (run row17503Orientation.signs 8 0x21766194648272a142a18490648091804296a28590a28692)) = box17503_12_gram878_run24 := by decide +kernel

private def box17503_12_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram878_run24.bind (run row17503Orientation.signs 4 0x21766194648272a1))).map Grid.toRows)
private def box17503_12_gram878_run32 : Option (Grid 11) := box17503_12_gram878_run32Rows.map Grid.ofRows
private theorem box17503_12_gram878_run32_eq : (box17503_12_gram878_run24.bind (run row17503Orientation.signs 4 0x21766194648272a1)) = box17503_12_gram878_run32 := by decide +kernel

private theorem box17503_12_gram878_run : box17503_12_gram877_left.bind (run row17503Orientation.signs 36 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a081908140819083a04384a1a3819381438140818031) = box17503_12_gram878_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a081908140819083a04384a1a3819381438140818031 box17503_12_gram878_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a08190814081 box17503_12_gram878_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a0 box17503_12_gram878_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194648272a142a18490648091804296a28590a28692 box17503_12_gram878_run24_eq (box17503_12_gram878_run32_eq))))

def box17503_12_gram878 : Tree 11 := .close 36 0x21766194648272a142a18490648091804296a28590a28692905292a182a064802180a285605282a042a021a0a980958050a8a081908140819083a04384a1a3819381438140818031
private theorem box17503_12_gram878_checked : box17503_12_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram877_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram878_run (by decide +kernel)

private def box17503_12_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram877_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8718387a184a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram879_run0 : Option (Grid 11) := box17503_12_gram879_run0Rows.map Grid.ofRows
private theorem box17503_12_gram879_run0_eq : (box17503_12_gram877_right.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8718387a184a190a1a981a381a0818031)) = box17503_12_gram879_run0 := by decide +kernel

private def box17503_12_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram879_run0.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8))).map Grid.toRows)
private def box17503_12_gram879_run8 : Option (Grid 11) := box17503_12_gram879_run8Rows.map Grid.ofRows
private theorem box17503_12_gram879_run8_eq : (box17503_12_gram879_run0.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8)) = box17503_12_gram879_run8 := by decide +kernel

private def box17503_12_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram879_run8.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a1))).map Grid.toRows)
private def box17503_12_gram879_run16 : Option (Grid 11) := box17503_12_gram879_run16Rows.map Grid.ofRows
private theorem box17503_12_gram879_run16_eq : (box17503_12_gram879_run8.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a1)) = box17503_12_gram879_run16 := by decide +kernel

private def box17503_12_gram879_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram879_run16.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_12_gram879_run24 : Option (Grid 11) := box17503_12_gram879_run24Rows.map Grid.ofRows
private theorem box17503_12_gram879_run24_eq : (box17503_12_gram879_run16.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a1)) = box17503_12_gram879_run24 := by decide +kernel

private def box17503_12_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram879_run24.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198))).map Grid.toRows)
private def box17503_12_gram879_run32 : Option (Grid 11) := box17503_12_gram879_run32Rows.map Grid.ofRows
private theorem box17503_12_gram879_run32_eq : (box17503_12_gram879_run24.bind (run row17503Orientation.signs 8 0xa25121a075a1a25151a85198954354a15198)) = box17503_12_gram879_run32 := by decide +kernel

private def box17503_12_gram879_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram879_run32.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_12_gram879_run40 : Option (Grid 11) := box17503_12_gram879_run40Rows.map Grid.ofRows
private theorem box17503_12_gram879_run40_eq : (box17503_12_gram879_run32.bind (run row17503Orientation.signs 1 0xa251)) = box17503_12_gram879_run40 := by decide +kernel

private theorem box17503_12_gram879_run : box17503_12_gram877_right.bind (run row17503Orientation.signs 41 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8718387a184a190a1a981a381a0818031) = box17503_12_gram879_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8718387a184a190a1a981a381a0818031 box17503_12_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8 box17503_12_gram879_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a1 box17503_12_gram879_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a1 box17503_12_gram879_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a075a1a25151a85198954354a15198 box17503_12_gram879_run32_eq (box17503_12_gram879_run40_eq)))))

private def box17503_12_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram879_run40 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram879_left : Option (Grid 11) := box17503_12_gram879_leftRows.map Grid.ofRows
private theorem box17503_12_gram879_left_eq : splitChild? row17503Orientation.signs box17503_12_gram879_run40 0 0 1 10 (106602408630171) false = box17503_12_gram879_left := by decide +kernel

private def box17503_12_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram879_run40 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram879_right : Option (Grid 11) := box17503_12_gram879_rightRows.map Grid.ofRows
private theorem box17503_12_gram879_right_eq : splitChild? row17503Orientation.signs box17503_12_gram879_run40 0 0 1 10 (106602408630171) true = box17503_12_gram879_right := by decide +kernel

private def box17503_12_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram879_left.bind (run row17503Orientation.signs 8 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a175a192a1a381a081a2517251a94121a0))).map Grid.toRows)
private def box17503_12_gram880_run0 : Option (Grid 11) := box17503_12_gram880_run0Rows.map Grid.ofRows
private theorem box17503_12_gram880_run0_eq : (box17503_12_gram879_left.bind (run row17503Orientation.signs 8 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a175a192a1a381a081a2517251a94121a0)) = box17503_12_gram880_run0 := by decide +kernel

private def box17503_12_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram880_run0.bind (run row17503Orientation.signs 8 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a1))).map Grid.toRows)
private def box17503_12_gram880_run8 : Option (Grid 11) := box17503_12_gram880_run8Rows.map Grid.ofRows
private theorem box17503_12_gram880_run8_eq : (box17503_12_gram880_run0.bind (run row17503Orientation.signs 8 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a1)) = box17503_12_gram880_run8 := by decide +kernel

private def box17503_12_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram880_run8.bind (run row17503Orientation.signs 8 0xa073a09270929762905292a170a1a251))).map Grid.toRows)
private def box17503_12_gram880_run16 : Option (Grid 11) := box17503_12_gram880_run16Rows.map Grid.ofRows
private theorem box17503_12_gram880_run16_eq : (box17503_12_gram880_run8.bind (run row17503Orientation.signs 8 0xa073a09270929762905292a170a1a251)) = box17503_12_gram880_run16 := by decide +kernel

private theorem box17503_12_gram880_run : box17503_12_gram879_left.bind (run row17503Orientation.signs 24 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a175a192a1a381a081a2517251a94121a0) = box17503_12_gram880_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a175a192a1a381a081a2517251a94121a0 box17503_12_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a1 box17503_12_gram880_run8_eq (box17503_12_gram880_run16_eq))

def box17503_12_gram880 : Tree 11 := .close 24 0xa073a09270929762905292a170a1a251725121a021a951a850a87296927697a175a192a1a381a081a2517251a94121a0
private theorem box17503_12_gram880_checked : box17503_12_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram879_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram880_run (by decide +kernel)

private def box17503_12_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram879_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a8927691a4718397a187a1a0817251a031))).map Grid.toRows)
private def box17503_12_gram881_run0 : Option (Grid 11) := box17503_12_gram881_run0Rows.map Grid.ofRows
private theorem box17503_12_gram881_run0_eq : (box17503_12_gram879_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a8927691a4718397a187a1a0817251a031)) = box17503_12_gram881_run0 := by decide +kernel

private def box17503_12_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram881_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a8))).map Grid.toRows)
private def box17503_12_gram881_run8 : Option (Grid 11) := box17503_12_gram881_run8Rows.map Grid.ofRows
private theorem box17503_12_gram881_run8_eq : (box17503_12_gram881_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a2517251a94121a091a851a8)) = box17503_12_gram881_run8 := by decide +kernel

private def box17503_12_gram881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram881_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_12_gram881_run16 : Option (Grid 11) := box17503_12_gram881_run16Rows.map Grid.ofRows
private theorem box17503_12_gram881_run16_eq : (box17503_12_gram881_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_12_gram881_run16 := by decide +kernel

private theorem box17503_12_gram881_run : box17503_12_gram879_right.bind (run row17503Orientation.signs 21 0x21a7219772969276976297a192a1a2517251a94121a091a851a8927691a4718397a187a1a0817251a031) = box17503_12_gram881_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976297a192a1a2517251a94121a091a851a8927691a4718397a187a1a0817251a031 box17503_12_gram881_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976297a192a1a2517251a94121a091a851a8 box17503_12_gram881_run8_eq (box17503_12_gram881_run16_eq))

def box17503_12_gram881 : Tree 11 := .close 21 0x21a7219772969276976297a192a1a2517251a94121a091a851a8927691a4718397a187a1a0817251a031
private theorem box17503_12_gram881_checked : box17503_12_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram879_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram881_run (by decide +kernel)

def box17503_12_gram879 : Tree 11 := .split 41 0xa25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a1a04121a05198954354a19381438190814081a03153a891a851a8718387a184a190a1a981a381a0818031 1 10 (106602408630171) box17503_12_gram880 box17503_12_gram881
private theorem box17503_12_gram879_checked : box17503_12_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram877_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram879_run box17503_12_gram879_left_eq box17503_12_gram879_right_eq box17503_12_gram880_checked box17503_12_gram881_checked

def box17503_12_gram877 : Tree 11 := .split 8 0xa04140314381903191a882a5a28584a1 1 8 (139477666303064) box17503_12_gram878 box17503_12_gram879
private theorem box17503_12_gram877_checked : box17503_12_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram876_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram877_run box17503_12_gram877_left_eq box17503_12_gram877_right_eq box17503_12_gram878_checked box17503_12_gram879_checked

private def box17503_12_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram876_right.bind (run row17503Orientation.signs 5 0x9083938191a8a083a381))).map Grid.toRows)
private def box17503_12_gram882_run0 : Option (Grid 11) := box17503_12_gram882_run0Rows.map Grid.ofRows
private theorem box17503_12_gram882_run0_eq : (box17503_12_gram876_right.bind (run row17503Orientation.signs 5 0x9083938191a8a083a381)) = box17503_12_gram882_run0 := by decide +kernel

private theorem box17503_12_gram882_run : box17503_12_gram876_right.bind (run row17503Orientation.signs 5 0x9083938191a8a083a381) = box17503_12_gram882_run0 :=
  box17503_12_gram882_run0_eq

private def box17503_12_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram882_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram882_left : Option (Grid 11) := box17503_12_gram882_leftRows.map Grid.ofRows
private theorem box17503_12_gram882_left_eq : splitChild? row17503Orientation.signs box17503_12_gram882_run0 0 0 1 8 (139477666303064) false = box17503_12_gram882_left := by decide +kernel

private def box17503_12_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram882_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram882_right : Option (Grid 11) := box17503_12_gram882_rightRows.map Grid.ofRows
private theorem box17503_12_gram882_right_eq : splitChild? row17503Orientation.signs box17503_12_gram882_run0 0 0 1 8 (139477666303064) true = box17503_12_gram882_right := by decide +kernel

private def box17503_12_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram882_left.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a285908482a0918484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram883_run0 : Option (Grid 11) := box17503_12_gram883_run0Rows.map Grid.ofRows
private theorem box17503_12_gram883_run0_eq : (box17503_12_gram882_left.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a285908482a0918484a190a140a1a981a0818031)) = box17503_12_gram883_run0 := by decide +kernel

private def box17503_12_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram883_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a2859084))).map Grid.toRows)
private def box17503_12_gram883_run8 : Option (Grid 11) := box17503_12_gram883_run8Rows.map Grid.ofRows
private theorem box17503_12_gram883_run8_eq : (box17503_12_gram883_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285976297a192a172a182a021a0a980a2859084)) = box17503_12_gram883_run8 := by decide +kernel

private def box17503_12_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram883_run8.bind (run row17503Orientation.signs 5 0x21a772969276a2859762))).map Grid.toRows)
private def box17503_12_gram883_run16 : Option (Grid 11) := box17503_12_gram883_run16Rows.map Grid.ofRows
private theorem box17503_12_gram883_run16_eq : (box17503_12_gram883_run8.bind (run row17503Orientation.signs 5 0x21a772969276a2859762)) = box17503_12_gram883_run16 := by decide +kernel

private theorem box17503_12_gram883_run : box17503_12_gram882_left.bind (run row17503Orientation.signs 21 0x21a772969276a285976297a192a172a182a021a0a980a285908482a0918484a190a140a1a981a0818031) = box17503_12_gram883_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a772969276a285976297a192a172a182a021a0a980a285908482a0918484a190a140a1a981a0818031 box17503_12_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a285976297a192a172a182a021a0a980a2859084 box17503_12_gram883_run8_eq (box17503_12_gram883_run16_eq))

def box17503_12_gram883 : Tree 11 := .close 21 0x21a772969276a285976297a192a172a182a021a0a980a285908482a0918484a190a140a1a981a0818031
private theorem box17503_12_gram883_checked : box17503_12_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram882_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram883_run (by decide +kernel)

private def box17503_12_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram882_right.bind (run row17503Orientation.signs 8 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a091a887a384a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram884_run0 : Option (Grid 11) := box17503_12_gram884_run0Rows.map Grid.ofRows
private theorem box17503_12_gram884_run0_eq : (box17503_12_gram882_right.bind (run row17503Orientation.signs 8 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a091a887a384a190a1a981a381a0818031)) = box17503_12_gram884_run0 := by decide +kernel

private def box17503_12_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram884_run0.bind (run row17503Orientation.signs 8 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a0))).map Grid.toRows)
private def box17503_12_gram884_run8 : Option (Grid 11) := box17503_12_gram884_run8Rows.map Grid.ofRows
private theorem box17503_12_gram884_run8_eq : (box17503_12_gram884_run0.bind (run row17503Orientation.signs 8 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a0)) = box17503_12_gram884_run8 := by decide +kernel

private def box17503_12_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram884_run8.bind (run row17503Orientation.signs 8 0x21766194612064a7729691a2a69274a192a172a121a0a285))).map Grid.toRows)
private def box17503_12_gram884_run16 : Option (Grid 11) := box17503_12_gram884_run16Rows.map Grid.ofRows
private theorem box17503_12_gram884_run16_eq : (box17503_12_gram884_run8.bind (run row17503Orientation.signs 8 0x21766194612064a7729691a2a69274a192a172a121a0a285)) = box17503_12_gram884_run16 := by decide +kernel

private def box17503_12_gram884_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram884_run16.bind (run row17503Orientation.signs 4 0x21766194612064a7))).map Grid.toRows)
private def box17503_12_gram884_run24 : Option (Grid 11) := box17503_12_gram884_run24Rows.map Grid.ofRows
private theorem box17503_12_gram884_run24_eq : (box17503_12_gram884_run16.bind (run row17503Orientation.signs 4 0x21766194612064a7)) = box17503_12_gram884_run24 := by decide +kernel

private theorem box17503_12_gram884_run : box17503_12_gram882_right.bind (run row17503Orientation.signs 28 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a091a887a384a190a1a981a381a0818031) = box17503_12_gram884_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a091a887a384a190a1a981a381a0818031 box17503_12_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a0 box17503_12_gram884_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194612064a7729691a2a69274a192a172a121a0a285 box17503_12_gram884_run16_eq (box17503_12_gram884_run24_eq)))

def box17503_12_gram884 : Tree 11 := .close 28 0x21766194612064a7729691a2a69274a192a172a121a0a285718382a0a980a28587a17481908182a091a887a384a190a1a981a381a0818031
private theorem box17503_12_gram884_checked : box17503_12_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram882_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram884_run (by decide +kernel)

def box17503_12_gram882 : Tree 11 := .split 5 0x9083938191a8a083a381 1 8 (139477666303064) box17503_12_gram883 box17503_12_gram884
private theorem box17503_12_gram882_checked : box17503_12_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram882_run box17503_12_gram882_left_eq box17503_12_gram882_right_eq box17503_12_gram883_checked box17503_12_gram884_checked

def box17503_12_gram876 : Tree 11 := .split 0 0x0 8 10 (-137670265682879) box17503_12_gram877 box17503_12_gram882
private theorem box17503_12_gram876_checked : box17503_12_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram875_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram876_run box17503_12_gram876_left_eq box17503_12_gram876_right_eq box17503_12_gram877_checked box17503_12_gram882_checked

private def box17503_12_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram875_right.bind (run row17503Orientation.signs 5 0x903191a891a451a4a081))).map Grid.toRows)
private def box17503_12_gram885_run0 : Option (Grid 11) := box17503_12_gram885_run0Rows.map Grid.ofRows
private theorem box17503_12_gram885_run0_eq : (box17503_12_gram875_right.bind (run row17503Orientation.signs 5 0x903191a891a451a4a081)) = box17503_12_gram885_run0 := by decide +kernel

private theorem box17503_12_gram885_run : box17503_12_gram875_right.bind (run row17503Orientation.signs 5 0x903191a891a451a4a081) = box17503_12_gram885_run0 :=
  box17503_12_gram885_run0_eq

private def box17503_12_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram885_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram885_left : Option (Grid 11) := box17503_12_gram885_leftRows.map Grid.ofRows
private theorem box17503_12_gram885_left_eq : splitChild? row17503Orientation.signs box17503_12_gram885_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram885_left := by decide +kernel

private def box17503_12_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram885_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram885_right : Option (Grid 11) := box17503_12_gram885_rightRows.map Grid.ofRows
private theorem box17503_12_gram885_right_eq : splitChild? row17503Orientation.signs box17503_12_gram885_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram885_right := by decide +kernel

private def box17503_12_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram885_left.bind (run row17503Orientation.signs 8 0x54a153a891a851a8a285718387a184a190a1a981))).map Grid.toRows)
private def box17503_12_gram886_run0 : Option (Grid 11) := box17503_12_gram886_run0Rows.map Grid.ofRows
private theorem box17503_12_gram886_run0_eq : (box17503_12_gram885_left.bind (run row17503Orientation.signs 8 0x54a153a891a851a8a285718387a184a190a1a981)) = box17503_12_gram886_run0 := by decide +kernel

private def box17503_12_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram886_run0.bind (run row17503Orientation.signs 2 0x54a153a8))).map Grid.toRows)
private def box17503_12_gram886_run8 : Option (Grid 11) := box17503_12_gram886_run8Rows.map Grid.ofRows
private theorem box17503_12_gram886_run8_eq : (box17503_12_gram886_run0.bind (run row17503Orientation.signs 2 0x54a153a8)) = box17503_12_gram886_run8 := by decide +kernel

private theorem box17503_12_gram886_run : box17503_12_gram885_left.bind (run row17503Orientation.signs 10 0x54a153a891a851a8a285718387a184a190a1a981) = box17503_12_gram886_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x54a153a891a851a8a285718387a184a190a1a981 box17503_12_gram886_run0_eq (box17503_12_gram886_run8_eq)

private def box17503_12_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram886_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram886_left : Option (Grid 11) := box17503_12_gram886_leftRows.map Grid.ofRows
private theorem box17503_12_gram886_left_eq : splitChild? row17503Orientation.signs box17503_12_gram886_run8 0 0 1 8 (139477666303064) false = box17503_12_gram886_left := by decide +kernel

private def box17503_12_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram886_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram886_right : Option (Grid 11) := box17503_12_gram886_rightRows.map Grid.ofRows
private theorem box17503_12_gram886_right_eq : splitChild? row17503Orientation.signs box17503_12_gram886_run8 0 0 1 8 (139477666303064) true = box17503_12_gram886_right := by decide +kernel

private def box17503_12_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram886_left.bind (run row17503Orientation.signs 8 0x75a151a85198954354a1a041519895434381408153a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram887_run0 : Option (Grid 11) := box17503_12_gram887_run0Rows.map Grid.ofRows
private theorem box17503_12_gram887_run0_eq : (box17503_12_gram886_left.bind (run row17503Orientation.signs 8 0x75a151a85198954354a1a041519895434381408153a851a884a1a3819381a0818031)) = box17503_12_gram887_run0 := by decide +kernel

private def box17503_12_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram887_run0.bind (run row17503Orientation.signs 8 0x75a151a85198954354a1a041519895434381))).map Grid.toRows)
private def box17503_12_gram887_run8 : Option (Grid 11) := box17503_12_gram887_run8Rows.map Grid.ofRows
private theorem box17503_12_gram887_run8_eq : (box17503_12_gram887_run0.bind (run row17503Orientation.signs 8 0x75a151a85198954354a1a041519895434381)) = box17503_12_gram887_run8 := by decide +kernel

private def box17503_12_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram887_run8.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_12_gram887_run16 : Option (Grid 11) := box17503_12_gram887_run16Rows.map Grid.ofRows
private theorem box17503_12_gram887_run16_eq : (box17503_12_gram887_run8.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_12_gram887_run16 := by decide +kernel

private theorem box17503_12_gram887_run : box17503_12_gram886_left.bind (run row17503Orientation.signs 17 0x75a151a85198954354a1a041519895434381408153a851a884a1a3819381a0818031) = box17503_12_gram887_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x75a151a85198954354a1a041519895434381408153a851a884a1a3819381a0818031 box17503_12_gram887_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x75a151a85198954354a1a041519895434381 box17503_12_gram887_run8_eq (box17503_12_gram887_run16_eq))

private def box17503_12_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram887_run16 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram887_left : Option (Grid 11) := box17503_12_gram887_leftRows.map Grid.ofRows
private theorem box17503_12_gram887_left_eq : splitChild? row17503Orientation.signs box17503_12_gram887_run16 0 0 1 10 (119029551451253) false = box17503_12_gram887_left := by decide +kernel

private def box17503_12_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram887_run16 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram887_right : Option (Grid 11) := box17503_12_gram887_rightRows.map Grid.ofRows
private theorem box17503_12_gram887_right_eq : splitChild? row17503Orientation.signs box17503_12_gram887_run16 0 0 1 10 (119029551451253) true = box17503_12_gram887_right := by decide +kernel

private def box17503_12_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram887_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a051a8927697a175a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_12_gram888_run0 : Option (Grid 11) := box17503_12_gram888_run0Rows.map Grid.ofRows
private theorem box17503_12_gram888_run0_eq : (box17503_12_gram887_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a051a8927697a175a1a081a2517251a94121a0)) = box17503_12_gram888_run0 := by decide +kernel

private def box17503_12_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram888_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a051a8))).map Grid.toRows)
private def box17503_12_gram888_run8 : Option (Grid 11) := box17503_12_gram888_run8Rows.map Grid.ofRows
private theorem box17503_12_gram888_run8_eq : (box17503_12_gram888_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a251725182a021a051a8)) = box17503_12_gram888_run8 := by decide +kernel

private def box17503_12_gram888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram888_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_12_gram888_run16 : Option (Grid 11) := box17503_12_gram888_run16Rows.map Grid.ofRows
private theorem box17503_12_gram888_run16_eq : (box17503_12_gram888_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_12_gram888_run16 := by decide +kernel

private theorem box17503_12_gram888_run : box17503_12_gram887_left.bind (run row17503Orientation.signs 20 0x21a7219772969276a285976292a1a251725182a021a051a8927697a175a1a081a2517251a94121a0) = box17503_12_gram888_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a285976292a1a251725182a021a051a8927697a175a1a081a2517251a94121a0 box17503_12_gram888_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a285976292a1a251725182a021a051a8 box17503_12_gram888_run8_eq (box17503_12_gram888_run16_eq))

def box17503_12_gram888 : Tree 11 := .close 20 0x21a7219772969276a285976292a1a251725182a021a051a8927697a175a1a081a2517251a94121a0
private theorem box17503_12_gram888_checked : box17503_12_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram887_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram888_run (by decide +kernel)

private def box17503_12_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram887_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a17251a94182a021a091a891a4718387a1a081))).map Grid.toRows)
private def box17503_12_gram889_run0 : Option (Grid 11) := box17503_12_gram889_run0Rows.map Grid.ofRows
private theorem box17503_12_gram889_run0_eq : (box17503_12_gram887_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a17251a94182a021a091a891a4718387a1a081)) = box17503_12_gram889_run0 := by decide +kernel

private def box17503_12_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram889_run0.bind (run row17503Orientation.signs 7 0x321032a921a99276a28597a17251))).map Grid.toRows)
private def box17503_12_gram889_run8 : Option (Grid 11) := box17503_12_gram889_run8Rows.map Grid.ofRows
private theorem box17503_12_gram889_run8_eq : (box17503_12_gram889_run0.bind (run row17503Orientation.signs 7 0x321032a921a99276a28597a17251)) = box17503_12_gram889_run8 := by decide +kernel

private theorem box17503_12_gram889_run : box17503_12_gram887_right.bind (run row17503Orientation.signs 15 0x321032a921a99276a28597a17251a94182a021a091a891a4718387a1a081) = box17503_12_gram889_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321032a921a99276a28597a17251a94182a021a091a891a4718387a1a081 box17503_12_gram889_run0_eq (box17503_12_gram889_run8_eq)

def box17503_12_gram889 : Tree 11 := .close 15 0x321032a921a99276a28597a17251a94182a021a091a891a4718387a1a081
private theorem box17503_12_gram889_checked : box17503_12_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram887_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram889_run (by decide +kernel)

def box17503_12_gram887 : Tree 11 := .split 17 0x75a151a85198954354a1a041519895434381408153a851a884a1a3819381a0818031 1 10 (119029551451253) box17503_12_gram888 box17503_12_gram889
private theorem box17503_12_gram887_checked : box17503_12_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram886_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram887_run box17503_12_gram887_left_eq box17503_12_gram887_right_eq box17503_12_gram888_checked box17503_12_gram889_checked

private def box17503_12_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram886_right.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a184a1a38193814381a081908140818031))).map Grid.toRows)
private def box17503_12_gram890_run0 : Option (Grid 11) := box17503_12_gram890_run0Rows.map Grid.ofRows
private theorem box17503_12_gram890_run0_eq : (box17503_12_gram886_right.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a184a1a38193814381a081908140818031)) = box17503_12_gram890_run0 := by decide +kernel

private def box17503_12_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram890_run0.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a1))).map Grid.toRows)
private def box17503_12_gram890_run8 : Option (Grid 11) := box17503_12_gram890_run8Rows.map Grid.ofRows
private theorem box17503_12_gram890_run8_eq : (box17503_12_gram890_run0.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a1)) = box17503_12_gram890_run8 := by decide +kernel

private def box17503_12_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram890_run8.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a8))).map Grid.toRows)
private def box17503_12_gram890_run16 : Option (Grid 11) := box17503_12_gram890_run16Rows.map Grid.ofRows
private theorem box17503_12_gram890_run16_eq : (box17503_12_gram890_run8.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a8)) = box17503_12_gram890_run16 := by decide +kernel

private def box17503_12_gram890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram890_run16.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a9))).map Grid.toRows)
private def box17503_12_gram890_run24 : Option (Grid 11) := box17503_12_gram890_run24Rows.map Grid.ofRows
private theorem box17503_12_gram890_run24_eq : (box17503_12_gram890_run16.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a9)) = box17503_12_gram890_run24 := by decide +kernel

private def box17503_12_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram890_run24.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1))).map Grid.toRows)
private def box17503_12_gram890_run32 : Option (Grid 11) := box17503_12_gram890_run32Rows.map Grid.ofRows
private theorem box17503_12_gram890_run32_eq : (box17503_12_gram890_run24.bind (run row17503Orientation.signs 8 0x8064605265718690849090766152605275a1)) = box17503_12_gram890_run32 := by decide +kernel

private def box17503_12_gram890_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram890_run32.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_12_gram890_run40 : Option (Grid 11) := box17503_12_gram890_run40Rows.map Grid.ofRows
private theorem box17503_12_gram890_run40_eq : (box17503_12_gram890_run32.bind (run row17503Orientation.signs 1 0x8064)) = box17503_12_gram890_run40 := by decide +kernel

private theorem box17503_12_gram890_run : box17503_12_gram886_right.bind (run row17503Orientation.signs 41 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a184a1a38193814381a081908140818031) = box17503_12_gram890_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a184a1a38193814381a081908140818031 box17503_12_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a1 box17503_12_gram890_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a8 box17503_12_gram890_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a9 box17503_12_gram890_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x8064605265718690849090766152605275a1 box17503_12_gram890_run32_eq (box17503_12_gram890_run40_eq)))))

def box17503_12_gram890 : Tree 11 := .close 41 0x8064605265718690849090766152605275a1657140315198619475a1438164a961a995a8519895a397a1a371a941703193a853a891a851a850a8a0987183504387a184a1a38193814381a081908140818031
private theorem box17503_12_gram890_checked : box17503_12_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram886_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram890_run (by decide +kernel)

def box17503_12_gram886 : Tree 11 := .split 10 0x54a153a891a851a8a285718387a184a190a1a981 1 8 (139477666303064) box17503_12_gram887 box17503_12_gram890
private theorem box17503_12_gram886_checked : box17503_12_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram885_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram886_run box17503_12_gram886_left_eq box17503_12_gram886_right_eq box17503_12_gram887_checked box17503_12_gram890_checked

private def box17503_12_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram885_right.bind (run row17503Orientation.signs 4 0x90a1a941a031a381))).map Grid.toRows)
private def box17503_12_gram891_run0 : Option (Grid 11) := box17503_12_gram891_run0Rows.map Grid.ofRows
private theorem box17503_12_gram891_run0_eq : (box17503_12_gram885_right.bind (run row17503Orientation.signs 4 0x90a1a941a031a381)) = box17503_12_gram891_run0 := by decide +kernel

private theorem box17503_12_gram891_run : box17503_12_gram885_right.bind (run row17503Orientation.signs 4 0x90a1a941a031a381) = box17503_12_gram891_run0 :=
  box17503_12_gram891_run0_eq

private def box17503_12_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram891_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram891_left : Option (Grid 11) := box17503_12_gram891_leftRows.map Grid.ofRows
private theorem box17503_12_gram891_left_eq : splitChild? row17503Orientation.signs box17503_12_gram891_run0 0 0 1 8 (139477666303064) false = box17503_12_gram891_left := by decide +kernel

private def box17503_12_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram891_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram891_right : Option (Grid 11) := box17503_12_gram891_rightRows.map Grid.ofRows
private theorem box17503_12_gram891_right_eq : splitChild? row17503Orientation.signs box17503_12_gram891_run0 0 0 1 8 (139477666303064) true = box17503_12_gram891_right := by decide +kernel

private def box17503_12_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram891_left.bind (run row17503Orientation.signs 8 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031))).map Grid.toRows)
private def box17503_12_gram892_run0 : Option (Grid 11) := box17503_12_gram892_run0Rows.map Grid.ofRows
private theorem box17503_12_gram892_run0_eq : (box17503_12_gram891_left.bind (run row17503Orientation.signs 8 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031)) = box17503_12_gram892_run0 := by decide +kernel

private def box17503_12_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram892_run0.bind (run row17503Orientation.signs 8 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a2854081))).map Grid.toRows)
private def box17503_12_gram892_run8 : Option (Grid 11) := box17503_12_gram892_run8Rows.map Grid.ofRows
private theorem box17503_12_gram892_run8_eq : (box17503_12_gram892_run0.bind (run row17503Orientation.signs 8 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a2854081)) = box17503_12_gram892_run8 := by decide +kernel

private def box17503_12_gram892_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram892_run8.bind (run row17503Orientation.signs 7 0xa09490a2a941a041a98091804098))).map Grid.toRows)
private def box17503_12_gram892_run16 : Option (Grid 11) := box17503_12_gram892_run16Rows.map Grid.ofRows
private theorem box17503_12_gram892_run16_eq : (box17503_12_gram892_run8.bind (run row17503Orientation.signs 7 0xa09490a2a941a041a98091804098)) = box17503_12_gram892_run16 := by decide +kernel

private theorem box17503_12_gram892_run : box17503_12_gram891_left.bind (run row17503Orientation.signs 23 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031) = box17503_12_gram892_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031 box17503_12_gram892_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a2854081 box17503_12_gram892_run8_eq (box17503_12_gram892_run16_eq))

def box17503_12_gram892 : Tree 11 := .close 23 0xa09490a2a941a041a9809180409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031
private theorem box17503_12_gram892_checked : box17503_12_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram891_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram892_run (by decide +kernel)

private def box17503_12_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram891_right.bind (run row17503Orientation.signs 8 0x51a85198954354a19381438153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_12_gram893_run0 : Option (Grid 11) := box17503_12_gram893_run0Rows.map Grid.ofRows
private theorem box17503_12_gram893_run0_eq : (box17503_12_gram891_right.bind (run row17503Orientation.signs 8 0x51a85198954354a19381438153a891a851a8718387a184a1a3818031)) = box17503_12_gram893_run0 := by decide +kernel

private def box17503_12_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram893_run0.bind (run row17503Orientation.signs 6 0x51a85198954354a193814381))).map Grid.toRows)
private def box17503_12_gram893_run8 : Option (Grid 11) := box17503_12_gram893_run8Rows.map Grid.ofRows
private theorem box17503_12_gram893_run8_eq : (box17503_12_gram893_run0.bind (run row17503Orientation.signs 6 0x51a85198954354a193814381)) = box17503_12_gram893_run8 := by decide +kernel

private theorem box17503_12_gram893_run : box17503_12_gram891_right.bind (run row17503Orientation.signs 14 0x51a85198954354a19381438153a891a851a8718387a184a1a3818031) = box17503_12_gram893_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a85198954354a19381438153a891a851a8718387a184a1a3818031 box17503_12_gram893_run0_eq (box17503_12_gram893_run8_eq)

private def box17503_12_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram893_run8 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram893_left : Option (Grid 11) := box17503_12_gram893_leftRows.map Grid.ofRows
private theorem box17503_12_gram893_left_eq : splitChild? row17503Orientation.signs box17503_12_gram893_run8 0 0 1 10 (119029551451253) false = box17503_12_gram893_left := by decide +kernel

private def box17503_12_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram893_run8 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram893_right : Option (Grid 11) := box17503_12_gram893_rightRows.map Grid.ofRows
private theorem box17503_12_gram893_right_eq : splitChild? row17503Orientation.signs box17503_12_gram893_run8 0 0 1 10 (119029551451253) true = box17503_12_gram893_right := by decide +kernel

private def box17503_12_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram893_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a021a051a897a175a1a081a251a941a031))).map Grid.toRows)
private def box17503_12_gram894_run0 : Option (Grid 11) := box17503_12_gram894_run0Rows.map Grid.ofRows
private theorem box17503_12_gram894_run0_eq : (box17503_12_gram893_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285725182a021a051a897a175a1a081a251a941a031)) = box17503_12_gram894_run0 := by decide +kernel

private def box17503_12_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram894_run0.bind (run row17503Orientation.signs 7 0x321032a921a99276a285725182a0))).map Grid.toRows)
private def box17503_12_gram894_run8 : Option (Grid 11) := box17503_12_gram894_run8Rows.map Grid.ofRows
private theorem box17503_12_gram894_run8_eq : (box17503_12_gram894_run0.bind (run row17503Orientation.signs 7 0x321032a921a99276a285725182a0)) = box17503_12_gram894_run8 := by decide +kernel

private theorem box17503_12_gram894_run : box17503_12_gram893_left.bind (run row17503Orientation.signs 15 0x321032a921a99276a285725182a021a051a897a175a1a081a251a941a031) = box17503_12_gram894_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321032a921a99276a285725182a021a051a897a175a1a081a251a941a031 box17503_12_gram894_run0_eq (box17503_12_gram894_run8_eq)

def box17503_12_gram894 : Tree 11 := .close 15 0x321032a921a99276a285725182a021a051a897a175a1a081a251a941a031
private theorem box17503_12_gram894_checked : box17503_12_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram893_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram894_run (by decide +kernel)

private def box17503_12_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram893_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081a251a031))).map Grid.toRows)
private def box17503_12_gram895_run0 : Option (Grid 11) := box17503_12_gram895_run0Rows.map Grid.ofRows
private theorem box17503_12_gram895_run0_eq : (box17503_12_gram893_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081a251a031)) = box17503_12_gram895_run0 := by decide +kernel

private def box17503_12_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram895_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8))).map Grid.toRows)
private def box17503_12_gram895_run8 : Option (Grid 11) := box17503_12_gram895_run8Rows.map Grid.ofRows
private theorem box17503_12_gram895_run8_eq : (box17503_12_gram895_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8)) = box17503_12_gram895_run8 := by decide +kernel

private def box17503_12_gram895_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram895_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_12_gram895_run16 : Option (Grid 11) := box17503_12_gram895_run16Rows.map Grid.ofRows
private theorem box17503_12_gram895_run16_eq : (box17503_12_gram895_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_12_gram895_run16 := by decide +kernel

private theorem box17503_12_gram895_run : box17503_12_gram893_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081a251a031) = box17503_12_gram895_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081a251a031 box17503_12_gram895_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a19381a2517251a94121a091a851a8 box17503_12_gram895_run8_eq (box17503_12_gram895_run16_eq))

def box17503_12_gram895 : Tree 11 := .close 20 0x321032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a381a081a251a031
private theorem box17503_12_gram895_checked : box17503_12_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram893_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram895_run (by decide +kernel)

def box17503_12_gram893 : Tree 11 := .split 14 0x51a85198954354a19381438153a891a851a8718387a184a1a3818031 1 10 (119029551451253) box17503_12_gram894 box17503_12_gram895
private theorem box17503_12_gram893_checked : box17503_12_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram891_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram893_run box17503_12_gram893_left_eq box17503_12_gram893_right_eq box17503_12_gram894_checked box17503_12_gram895_checked

def box17503_12_gram891 : Tree 11 := .split 4 0x90a1a941a031a381 1 8 (139477666303064) box17503_12_gram892 box17503_12_gram893
private theorem box17503_12_gram891_checked : box17503_12_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram885_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram891_run box17503_12_gram891_left_eq box17503_12_gram891_right_eq box17503_12_gram892_checked box17503_12_gram893_checked

def box17503_12_gram885 : Tree 11 := .split 5 0x903191a891a451a4a081 8 10 (-137670265682879) box17503_12_gram886 box17503_12_gram891
private theorem box17503_12_gram885_checked : box17503_12_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram875_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram885_run box17503_12_gram885_left_eq box17503_12_gram885_right_eq box17503_12_gram886_checked box17503_12_gram891_checked

def box17503_12_gram875 : Tree 11 := .split 2 0x93818031 1 10 (112815980040712) box17503_12_gram876 box17503_12_gram885
private theorem box17503_12_gram875_checked : box17503_12_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram863_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram875_run box17503_12_gram875_left_eq box17503_12_gram875_right_eq box17503_12_gram876_checked box17503_12_gram885_checked

def box17503_12_gram863 : Tree 11 := .split 2 0x82a5a285 1 8 (127412003606019) box17503_12_gram864 box17503_12_gram875
theorem box17503_12_gram863_checked : box17503_12_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram862_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram863_run box17503_12_gram863_left_eq box17503_12_gram863_right_eq box17503_12_gram864_checked box17503_12_gram875_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
