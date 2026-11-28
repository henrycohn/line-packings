module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram374_run : box17503_11_gram373_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram373_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram373_left

private def box17503_11_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram373_left 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram374_left : Option (Grid 11) := box17503_11_gram374_leftRows.map Grid.ofRows
private theorem box17503_11_gram374_left_eq : splitChild? row17503Orientation.signs box17503_11_gram373_left 0 0 1 10 (87089276379343) false = box17503_11_gram374_left := by decide +kernel

private def box17503_11_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram373_left 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram374_right : Option (Grid 11) := box17503_11_gram374_rightRows.map Grid.ofRows
private theorem box17503_11_gram374_right_eq : splitChild? row17503Orientation.signs box17503_11_gram373_left 0 0 1 10 (87089276379343) true = box17503_11_gram374_right := by decide +kernel

private theorem box17503_11_gram375_run : box17503_11_gram374_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram374_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram374_left

private def box17503_11_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram374_left 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram375_left : Option (Grid 11) := box17503_11_gram375_leftRows.map Grid.ofRows
private theorem box17503_11_gram375_left_eq : splitChild? row17503Orientation.signs box17503_11_gram374_left 0 0 8 10 (-136994537865101) false = box17503_11_gram375_left := by decide +kernel

private def box17503_11_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram374_left 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram375_right : Option (Grid 11) := box17503_11_gram375_rightRows.map Grid.ofRows
private theorem box17503_11_gram375_right_eq : splitChild? row17503Orientation.signs box17503_11_gram374_left 0 0 8 10 (-136994537865101) true = box17503_11_gram375_right := by decide +kernel

private def box17503_11_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram375_left.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a882a5a28584a1))).map Grid.toRows)
private def box17503_11_gram376_run0 : Option (Grid 11) := box17503_11_gram376_run0Rows.map Grid.ofRows
private theorem box17503_11_gram376_run0_eq : (box17503_11_gram375_left.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a882a5a28584a1)) = box17503_11_gram376_run0 := by decide +kernel

private def box17503_11_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram376_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_11_gram376_run8 : Option (Grid 11) := box17503_11_gram376_run8Rows.map Grid.ofRows
private theorem box17503_11_gram376_run8_eq : (box17503_11_gram376_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_11_gram376_run8 := by decide +kernel

private theorem box17503_11_gram376_run : box17503_11_gram375_left.bind (run row17503Orientation.signs 10 0xa0414031908393814381a94191a882a5a28584a1) = box17503_11_gram376_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0414031908393814381a94191a882a5a28584a1 box17503_11_gram376_run0_eq (box17503_11_gram376_run8_eq)

private def box17503_11_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram376_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram376_left : Option (Grid 11) := box17503_11_gram376_leftRows.map Grid.ofRows
private theorem box17503_11_gram376_left_eq : splitChild? row17503Orientation.signs box17503_11_gram376_run8 0 0 1 8 (163049309957412) false = box17503_11_gram376_left := by decide +kernel

private def box17503_11_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram376_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram376_right : Option (Grid 11) := box17503_11_gram376_rightRows.map Grid.ofRows
private theorem box17503_11_gram376_right_eq : splitChild? row17503Orientation.signs box17503_11_gram376_run8 0 0 1 8 (163049309957412) true = box17503_11_gram376_right := by decide +kernel

private def box17503_11_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram376_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908182a090a1a0818031))).map Grid.toRows)
private def box17503_11_gram377_run0 : Option (Grid 11) := box17503_11_gram377_run0Rows.map Grid.ofRows
private theorem box17503_11_gram377_run0_eq : (box17503_11_gram376_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a021a0a980a285908182a090a1a0818031)) = box17503_11_gram377_run0 := by decide +kernel

private def box17503_11_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram377_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a0))).map Grid.toRows)
private def box17503_11_gram377_run8 : Option (Grid 11) := box17503_11_gram377_run8Rows.map Grid.ofRows
private theorem box17503_11_gram377_run8_eq : (box17503_11_gram377_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a0)) = box17503_11_gram377_run8 := by decide +kernel

private theorem box17503_11_gram377_run : box17503_11_gram376_left.bind (run row17503Orientation.signs 14 0x21a77296a28597a192a182a021a0a980a285908182a090a1a0818031) = box17503_11_gram377_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a182a021a0a980a285908182a090a1a0818031 box17503_11_gram377_run0_eq (box17503_11_gram377_run8_eq)

def box17503_11_gram377 : Tree 11 := .close 14 0x21a77296a28597a192a182a021a0a980a285908182a090a1a0818031
private theorem box17503_11_gram377_checked : box17503_11_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram376_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram377_run (by decide +kernel)

private def box17503_11_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram376_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a851a8748387a184a14381a08184318031))).map Grid.toRows)
private def box17503_11_gram378_run0 : Option (Grid 11) := box17503_11_gram378_run0Rows.map Grid.ofRows
private theorem box17503_11_gram378_run0_eq : (box17503_11_gram376_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a851a8748387a184a14381a08184318031)) = box17503_11_gram378_run0 := by decide +kernel

private def box17503_11_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram378_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a8))).map Grid.toRows)
private def box17503_11_gram378_run8 : Option (Grid 11) := box17503_11_gram378_run8Rows.map Grid.ofRows
private theorem box17503_11_gram378_run8_eq : (box17503_11_gram378_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a8)) = box17503_11_gram378_run8 := by decide +kernel

private def box17503_11_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram378_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8))).map Grid.toRows)
private def box17503_11_gram378_run16 : Option (Grid 11) := box17503_11_gram378_run16Rows.map Grid.ofRows
private theorem box17503_11_gram378_run16_eq : (box17503_11_gram378_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8)) = box17503_11_gram378_run16 := by decide +kernel

private def box17503_11_gram378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram378_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_11_gram378_run24 : Option (Grid 11) := box17503_11_gram378_run24Rows.map Grid.ofRows
private theorem box17503_11_gram378_run24_eq : (box17503_11_gram378_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198)) = box17503_11_gram378_run24 := by decide +kernel

private def box17503_11_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram378_run24.bind (run row17503Orientation.signs 5 0x5198954354a151989543))).map Grid.toRows)
private def box17503_11_gram378_run32 : Option (Grid 11) := box17503_11_gram378_run32Rows.map Grid.ofRows
private theorem box17503_11_gram378_run32_eq : (box17503_11_gram378_run24.bind (run row17503Orientation.signs 5 0x5198954354a151989543)) = box17503_11_gram378_run32 := by decide +kernel

private theorem box17503_11_gram378_run : box17503_11_gram376_right.bind (run row17503Orientation.signs 37 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a851a8748387a184a14381a08184318031) = box17503_11_gram378_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a851a8748387a184a14381a08184318031 box17503_11_gram378_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a8 box17503_11_gram378_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8 box17503_11_gram378_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x5198954354a15198954354a15198954354a15198954354a15198 box17503_11_gram378_run24_eq (box17503_11_gram378_run32_eq))))

private def box17503_11_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram378_run32 0 0 1 10 (80851118693623) false).map Grid.toRows)
private def box17503_11_gram378_left : Option (Grid 11) := box17503_11_gram378_leftRows.map Grid.ofRows
private theorem box17503_11_gram378_left_eq : splitChild? row17503Orientation.signs box17503_11_gram378_run32 0 0 1 10 (80851118693623) false = box17503_11_gram378_left := by decide +kernel

private def box17503_11_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram378_run32 0 0 1 10 (80851118693623) true).map Grid.toRows)
private def box17503_11_gram378_right : Option (Grid 11) := box17503_11_gram378_rightRows.map Grid.ofRows
private theorem box17503_11_gram378_right_eq : splitChild? row17503Orientation.signs box17503_11_gram378_run32 0 0 1 10 (80851118693623) true = box17503_11_gram378_right := by decide +kernel

private def box17503_11_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram378_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a8729697a184a174a192a1a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram379_run0 : Option (Grid 11) := box17503_11_gram379_run0Rows.map Grid.ofRows
private theorem box17503_11_gram379_run0_eq : (box17503_11_gram378_left.bind (run row17503Orientation.signs 8 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a8729697a184a174a192a1a081a251a94121a0)) = box17503_11_gram379_run0 := by decide +kernel

private def box17503_11_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram379_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a87296))).map Grid.toRows)
private def box17503_11_gram379_run8 : Option (Grid 11) := box17503_11_gram379_run8Rows.map Grid.ofRows
private theorem box17503_11_gram379_run8_eq : (box17503_11_gram379_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a87296)) = box17503_11_gram379_run8 := by decide +kernel

private def box17503_11_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram379_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927687a5a285824375a192a172a1))).map Grid.toRows)
private def box17503_11_gram379_run16 : Option (Grid 11) := box17503_11_gram379_run16Rows.map Grid.ofRows
private theorem box17503_11_gram379_run16_eq : (box17503_11_gram379_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927687a5a285824375a192a172a1)) = box17503_11_gram379_run16 := by decide +kernel

private def box17503_11_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram379_run16.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_11_gram379_run24 : Option (Grid 11) := box17503_11_gram379_run24Rows.map Grid.ofRows
private theorem box17503_11_gram379_run24_eq : (box17503_11_gram379_run16.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_11_gram379_run24 := by decide +kernel

private theorem box17503_11_gram379_run : box17503_11_gram378_left.bind (run row17503Orientation.signs 27 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a8729697a184a174a192a1a081a251a94121a0) = box17503_11_gram379_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a8729697a184a174a192a1a081a251a94121a0 box17503_11_gram379_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a87296 box17503_11_gram379_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a77296927687a5a285824375a192a172a1 box17503_11_gram379_run16_eq (box17503_11_gram379_run24_eq)))

def box17503_11_gram379 : Tree 11 := .close 27 0x429882a742a77296927687a5a285824375a192a172a142a14381a25142a021a0321051a8729697a184a174a192a1a081a251a94121a0
private theorem box17503_11_gram379_checked : box17503_11_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram378_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram379_run (by decide +kernel)

private def box17503_11_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram378_right.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a851987183954387a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram380_run0 : Option (Grid 11) := box17503_11_gram380_run0Rows.map Grid.ofRows
private theorem box17503_11_gram380_run0_eq : (box17503_11_gram378_right.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a851987183954387a184a154a140a1a381a081)) = box17503_11_gram380_run0 := by decide +kernel

private def box17503_11_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram380_run0.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a85198))).map Grid.toRows)
private def box17503_11_gram380_run8 : Option (Grid 11) := box17503_11_gram380_run8Rows.map Grid.ofRows
private theorem box17503_11_gram380_run8_eq : (box17503_11_gram380_run0.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a85198)) = box17503_11_gram380_run8 := by decide +kernel

private def box17503_11_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram380_run8.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381))).map Grid.toRows)
private def box17503_11_gram380_run16 : Option (Grid 11) := box17503_11_gram380_run16Rows.map Grid.ofRows
private theorem box17503_11_gram380_run16_eq : (box17503_11_gram380_run8.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381)) = box17503_11_gram380_run16 := by decide +kernel

private def box17503_11_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram380_run16.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243))).map Grid.toRows)
private def box17503_11_gram380_run24 : Option (Grid 11) := box17503_11_gram380_run24Rows.map Grid.ofRows
private theorem box17503_11_gram380_run24_eq : (box17503_11_gram380_run16.bind (run row17503Orientation.signs 8 0x715275a172a1a25121305120321021a932a872969276a285718387538243)) = box17503_11_gram380_run24 := by decide +kernel

private def box17503_11_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram380_run24.bind (run row17503Orientation.signs 7 0x715275a172a1a251213051203210))).map Grid.toRows)
private def box17503_11_gram380_run32 : Option (Grid 11) := box17503_11_gram380_run32Rows.map Grid.ofRows
private theorem box17503_11_gram380_run32_eq : (box17503_11_gram380_run24.bind (run row17503Orientation.signs 7 0x715275a172a1a251213051203210)) = box17503_11_gram380_run32 := by decide +kernel

private theorem box17503_11_gram380_run : box17503_11_gram378_right.bind (run row17503Orientation.signs 39 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a851987183954387a184a154a140a1a381a081) = box17503_11_gram380_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a851987183954387a184a154a140a1a381a081 box17503_11_gram380_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a85198 box17503_11_gram380_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381 box17503_11_gram380_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x715275a172a1a25121305120321021a932a872969276a285718387538243 box17503_11_gram380_run24_eq (box17503_11_gram380_run32_eq))))

def box17503_11_gram380 : Tree 11 := .close 39 0x715275a172a1a25121305120321021a932a872969276a285718387538243504397a175a154a192a172a142a14381a251a94142a021a053a891a851a851987183954387a184a154a140a1a381a081
private theorem box17503_11_gram380_checked : box17503_11_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram378_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram380_run (by decide +kernel)

def box17503_11_gram378 : Tree 11 := .split 37 0x5198954354a15198954354a15198954354a15198954354a15198954354a1a04140315120321053a850a8a38193814381a341a041403121a091a851a8748387a184a14381a08184318031 1 10 (80851118693623) box17503_11_gram379 box17503_11_gram380
private theorem box17503_11_gram378_checked : box17503_11_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram376_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram378_run box17503_11_gram378_left_eq box17503_11_gram378_right_eq box17503_11_gram379_checked box17503_11_gram380_checked

def box17503_11_gram376 : Tree 11 := .split 10 0xa0414031908393814381a94191a882a5a28584a1 1 8 (163049309957412) box17503_11_gram377 box17503_11_gram378
private theorem box17503_11_gram376_checked : box17503_11_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram375_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram376_run box17503_11_gram376_left_eq box17503_11_gram376_right_eq box17503_11_gram377_checked box17503_11_gram378_checked

private def box17503_11_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram375_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_11_gram381_run0 : Option (Grid 11) := box17503_11_gram381_run0Rows.map Grid.ofRows
private theorem box17503_11_gram381_run0_eq : (box17503_11_gram375_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_11_gram381_run0 := by decide +kernel

private theorem box17503_11_gram381_run : box17503_11_gram375_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_11_gram381_run0 :=
  box17503_11_gram381_run0_eq

private def box17503_11_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram381_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram381_left : Option (Grid 11) := box17503_11_gram381_leftRows.map Grid.ofRows
private theorem box17503_11_gram381_left_eq : splitChild? row17503Orientation.signs box17503_11_gram381_run0 0 0 1 8 (163049309957412) false = box17503_11_gram381_left := by decide +kernel

private def box17503_11_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram381_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram381_right : Option (Grid 11) := box17503_11_gram381_rightRows.map Grid.ofRows
private theorem box17503_11_gram381_right_eq : splitChild? row17503Orientation.signs box17503_11_gram381_run0 0 0 1 8 (163049309957412) true = box17503_11_gram381_right := by decide +kernel

private def box17503_11_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram381_left.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8918487a3908384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram382_run0 : Option (Grid 11) := box17503_11_gram382_run0Rows.map Grid.ofRows
private theorem box17503_11_gram382_run0_eq : (box17503_11_gram381_left.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8918487a3908384a1a3819381a0818031)) = box17503_11_gram382_run0 := by decide +kernel

private def box17503_11_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram382_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8))).map Grid.toRows)
private def box17503_11_gram382_run8 : Option (Grid 11) := box17503_11_gram382_run8Rows.map Grid.ofRows
private theorem box17503_11_gram382_run8_eq : (box17503_11_gram382_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8)) = box17503_11_gram382_run8 := by decide +kernel

private def box17503_11_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram382_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a8518790849043))).map Grid.toRows)
private def box17503_11_gram382_run16 : Option (Grid 11) := box17503_11_gram382_run16Rows.map Grid.ofRows
private theorem box17503_11_gram382_run16_eq : (box17503_11_gram382_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a8518790849043)) = box17503_11_gram382_run16 := by decide +kernel

private def box17503_11_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram382_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a251))).map Grid.toRows)
private def box17503_11_gram382_run24 : Option (Grid 11) := box17503_11_gram382_run24Rows.map Grid.ofRows
private theorem box17503_11_gram382_run24_eq : (box17503_11_gram382_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a25121a021a9927697a1a251)) = box17503_11_gram382_run24 := by decide +kernel

private def box17503_11_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram382_run24.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_11_gram382_run32 : Option (Grid 11) := box17503_11_gram382_run32Rows.map Grid.ofRows
private theorem box17503_11_gram382_run32_eq : (box17503_11_gram382_run24.bind (run row17503Orientation.signs 1 0xa092)) = box17503_11_gram382_run32 := by decide +kernel

private theorem box17503_11_gram382_run : box17503_11_gram381_left.bind (run row17503Orientation.signs 33 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8918487a3908384a1a3819381a0818031) = box17503_11_gram382_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8918487a3908384a1a3819381a0818031 box17503_11_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8 box17503_11_gram382_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a8518790849043 box17503_11_gram382_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa092905292a1a25121a021a9927697a1a251 box17503_11_gram382_run24_eq (box17503_11_gram382_run32_eq))))

def box17503_11_gram382 : Tree 11 := .close 33 0xa092905292a1a25121a021a9927697a1a2517251a980215075a851a851879084904387a190a1a9814381408175a851a850a8918487a3908384a1a3819381a0818031
private theorem box17503_11_gram382_checked : box17503_11_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram381_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram382_run (by decide +kernel)

private def box17503_11_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram381_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram383_run0 : Option (Grid 11) := box17503_11_gram383_run0Rows.map Grid.ofRows
private theorem box17503_11_gram383_run0_eq : (box17503_11_gram381_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031)) = box17503_11_gram383_run0 := by decide +kernel

private def box17503_11_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram383_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419041))).map Grid.toRows)
private def box17503_11_gram383_run8 : Option (Grid 11) := box17503_11_gram383_run8Rows.map Grid.ofRows
private theorem box17503_11_gram383_run8_eq : (box17503_11_gram383_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419041)) = box17503_11_gram383_run8 := by decide +kernel

private def box17503_11_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram383_run8.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a285725182a021a097a1))).map Grid.toRows)
private def box17503_11_gram383_run16 : Option (Grid 11) := box17503_11_gram383_run16Rows.map Grid.ofRows
private theorem box17503_11_gram383_run16_eq : (box17503_11_gram383_run8.bind (run row17503Orientation.signs 8 0xa2515120a21021a99276a285725182a021a097a1)) = box17503_11_gram383_run16 := by decide +kernel

private def box17503_11_gram383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram383_run16.bind (run row17503Orientation.signs 2 0xa2515120))).map Grid.toRows)
private def box17503_11_gram383_run24 : Option (Grid 11) := box17503_11_gram383_run24Rows.map Grid.ofRows
private theorem box17503_11_gram383_run24_eq : (box17503_11_gram383_run16.bind (run row17503Orientation.signs 2 0xa2515120)) = box17503_11_gram383_run24 := by decide +kernel

private theorem box17503_11_gram383_run : box17503_11_gram381_right.bind (run row17503Orientation.signs 26 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031) = box17503_11_gram383_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031 box17503_11_gram383_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419041 box17503_11_gram383_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa2515120a21021a99276a285725182a021a097a1 box17503_11_gram383_run16_eq (box17503_11_gram383_run24_eq)))

def box17503_11_gram383 : Tree 11 := .close 26 0xa2515120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031
private theorem box17503_11_gram383_checked : box17503_11_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram381_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram383_run (by decide +kernel)

def box17503_11_gram381 : Tree 11 := .split 2 0xa031a381 1 8 (163049309957412) box17503_11_gram382 box17503_11_gram383
private theorem box17503_11_gram381_checked : box17503_11_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram375_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram381_run box17503_11_gram381_left_eq box17503_11_gram381_right_eq box17503_11_gram382_checked box17503_11_gram383_checked

def box17503_11_gram375 : Tree 11 := .split 0 0x0 8 10 (-136994537865101) box17503_11_gram376 box17503_11_gram381
private theorem box17503_11_gram375_checked : box17503_11_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram374_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram375_run box17503_11_gram375_left_eq box17503_11_gram375_right_eq box17503_11_gram376_checked box17503_11_gram381_checked

private def box17503_11_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram374_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_11_gram384_run0 : Option (Grid 11) := box17503_11_gram384_run0Rows.map Grid.ofRows
private theorem box17503_11_gram384_run0_eq : (box17503_11_gram374_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram384_run0 := by decide +kernel

private theorem box17503_11_gram384_run : box17503_11_gram374_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram384_run0 :=
  box17503_11_gram384_run0_eq

private def box17503_11_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram384_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram384_left : Option (Grid 11) := box17503_11_gram384_leftRows.map Grid.ofRows
private theorem box17503_11_gram384_left_eq : splitChild? row17503Orientation.signs box17503_11_gram384_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram384_left := by decide +kernel

private def box17503_11_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram384_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram384_right : Option (Grid 11) := box17503_11_gram384_rightRows.map Grid.ofRows
private theorem box17503_11_gram384_right_eq : splitChild? row17503Orientation.signs box17503_11_gram384_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram384_right := by decide +kernel

private def box17503_11_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram384_left.bind (run row17503Orientation.signs 4 0x91a882a5a28584a1))).map Grid.toRows)
private def box17503_11_gram385_run0 : Option (Grid 11) := box17503_11_gram385_run0Rows.map Grid.ofRows
private theorem box17503_11_gram385_run0_eq : (box17503_11_gram384_left.bind (run row17503Orientation.signs 4 0x91a882a5a28584a1)) = box17503_11_gram385_run0 := by decide +kernel

private theorem box17503_11_gram385_run : box17503_11_gram384_left.bind (run row17503Orientation.signs 4 0x91a882a5a28584a1) = box17503_11_gram385_run0 :=
  box17503_11_gram385_run0_eq

private def box17503_11_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram385_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram385_left : Option (Grid 11) := box17503_11_gram385_leftRows.map Grid.ofRows
private theorem box17503_11_gram385_left_eq : splitChild? row17503Orientation.signs box17503_11_gram385_run0 0 0 1 8 (163049309957412) false = box17503_11_gram385_left := by decide +kernel

private def box17503_11_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram385_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram385_right : Option (Grid 11) := box17503_11_gram385_rightRows.map Grid.ofRows
private theorem box17503_11_gram385_right_eq : splitChild? row17503Orientation.signs box17503_11_gram385_run0 0 0 1 8 (163049309957412) true = box17503_11_gram385_right := by decide +kernel

private def box17503_11_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram385_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1a3814381a34151a884a1938143818031))).map Grid.toRows)
private def box17503_11_gram386_run0 : Option (Grid 11) := box17503_11_gram386_run0Rows.map Grid.ofRows
private theorem box17503_11_gram386_run0_eq : (box17503_11_gram385_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1a3814381a34151a884a1938143818031)) = box17503_11_gram386_run0 := by decide +kernel

private def box17503_11_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram386_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1))).map Grid.toRows)
private def box17503_11_gram386_run8 : Option (Grid 11) := box17503_11_gram386_run8Rows.map Grid.ofRows
private theorem box17503_11_gram386_run8_eq : (box17503_11_gram386_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1)) = box17503_11_gram386_run8 := by decide +kernel

private def box17503_11_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram386_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_11_gram386_run16 : Option (Grid 11) := box17503_11_gram386_run16Rows.map Grid.ofRows
private theorem box17503_11_gram386_run16_eq : (box17503_11_gram386_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151989543)) = box17503_11_gram386_run16 := by decide +kernel

private def box17503_11_gram386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram386_run16.bind (run row17503Orientation.signs 6 0x5198954354a15198954354a1))).map Grid.toRows)
private def box17503_11_gram386_run24 : Option (Grid 11) := box17503_11_gram386_run24Rows.map Grid.ofRows
private theorem box17503_11_gram386_run24_eq : (box17503_11_gram386_run16.bind (run row17503Orientation.signs 6 0x5198954354a15198954354a1)) = box17503_11_gram386_run24 := by decide +kernel

private theorem box17503_11_gram386_run : box17503_11_gram385_left.bind (run row17503Orientation.signs 30 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1a3814381a34151a884a1938143818031) = box17503_11_gram386_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1a3814381a34151a884a1938143818031 box17503_11_gram386_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1 box17503_11_gram386_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x5198954354a15198954354a15198954354a15198954354a151989543 box17503_11_gram386_run16_eq (box17503_11_gram386_run24_eq)))

private def box17503_11_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram386_run24 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram386_left : Option (Grid 11) := box17503_11_gram386_leftRows.map Grid.ofRows
private theorem box17503_11_gram386_left_eq : splitChild? row17503Orientation.signs box17503_11_gram386_run24 0 0 1 10 (93327434065063) false = box17503_11_gram386_left := by decide +kernel

private def box17503_11_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram386_run24 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram386_right : Option (Grid 11) := box17503_11_gram386_rightRows.map Grid.ofRows
private theorem box17503_11_gram386_right_eq : splitChild? row17503Orientation.signs box17503_11_gram386_run24 0 0 1 10 (93327434065063) true = box17503_11_gram386_right := by decide +kernel

private def box17503_11_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram386_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927697a172a1a25121a051a850a8718387a1a081a941a031))).map Grid.toRows)
private def box17503_11_gram387_run0 : Option (Grid 11) := box17503_11_gram387_run0Rows.map Grid.ofRows
private theorem box17503_11_gram387_run0_eq : (box17503_11_gram386_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927697a172a1a25121a051a850a8718387a1a081a941a031)) = box17503_11_gram387_run0 := by decide +kernel

private def box17503_11_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram387_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927697a172a1a251))).map Grid.toRows)
private def box17503_11_gram387_run8 : Option (Grid 11) := box17503_11_gram387_run8Rows.map Grid.ofRows
private theorem box17503_11_gram387_run8_eq : (box17503_11_gram387_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a932a8927697a172a1a251)) = box17503_11_gram387_run8 := by decide +kernel

private def box17503_11_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram387_run8.bind (run row17503Orientation.signs 3 0xa52121305120))).map Grid.toRows)
private def box17503_11_gram387_run16 : Option (Grid 11) := box17503_11_gram387_run16Rows.map Grid.ofRows
private theorem box17503_11_gram387_run16_eq : (box17503_11_gram387_run8.bind (run row17503Orientation.signs 3 0xa52121305120)) = box17503_11_gram387_run16 := by decide +kernel

private theorem box17503_11_gram387_run : box17503_11_gram386_left.bind (run row17503Orientation.signs 19 0xa52121305120a210321021a932a8927697a172a1a25121a051a850a8718387a1a081a941a031) = box17503_11_gram387_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa52121305120a210321021a932a8927697a172a1a25121a051a850a8718387a1a081a941a031 box17503_11_gram387_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121305120a210321021a932a8927697a172a1a251 box17503_11_gram387_run8_eq (box17503_11_gram387_run16_eq))

def box17503_11_gram387 : Tree 11 := .close 19 0xa52121305120a210321021a932a8927697a172a1a25121a051a850a8718387a1a081a941a031
private theorem box17503_11_gram387_checked : box17503_11_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram386_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram387_run (by decide +kernel)

private def box17503_11_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram386_right.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a8519891a47183954387a154a1a081a941a031))).map Grid.toRows)
private def box17503_11_gram388_run0 : Option (Grid 11) := box17503_11_gram388_run0Rows.map Grid.ofRows
private theorem box17503_11_gram388_run0_eq : (box17503_11_gram386_right.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a8519891a47183954387a154a1a081a941a031)) = box17503_11_gram388_run0 := by decide +kernel

private def box17503_11_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram388_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a85198))).map Grid.toRows)
private def box17503_11_gram388_run8 : Option (Grid 11) := box17503_11_gram388_run8Rows.map Grid.ofRows
private theorem box17503_11_gram388_run8_eq : (box17503_11_gram388_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a85198)) = box17503_11_gram388_run8 := by decide +kernel

private def box17503_11_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram388_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927697a175a1))).map Grid.toRows)
private def box17503_11_gram388_run16 : Option (Grid 11) := box17503_11_gram388_run16Rows.map Grid.ofRows
private theorem box17503_11_gram388_run16_eq : (box17503_11_gram388_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927697a175a1)) = box17503_11_gram388_run16 := by decide +kernel

private def box17503_11_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram388_run16.bind (run row17503Orientation.signs 2 0x75212130))).map Grid.toRows)
private def box17503_11_gram388_run24 : Option (Grid 11) := box17503_11_gram388_run24Rows.map Grid.ofRows
private theorem box17503_11_gram388_run24_eq : (box17503_11_gram388_run16.bind (run row17503Orientation.signs 2 0x75212130)) = box17503_11_gram388_run24 := by decide +kernel

private theorem box17503_11_gram388_run : box17503_11_gram386_right.bind (run row17503Orientation.signs 26 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a8519891a47183954387a154a1a081a941a031) = box17503_11_gram388_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a8519891a47183954387a154a1a081a941a031 box17503_11_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a85198 box17503_11_gram388_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x752121305120321021a932a87296927697a175a1 box17503_11_gram388_run16_eq (box17503_11_gram388_run24_eq)))

def box17503_11_gram388 : Tree 11 := .close 26 0x752121305120321021a932a87296927697a175a192a172a1a25121a091a851a850a8519891a47183954387a154a1a081a941a031
private theorem box17503_11_gram388_checked : box17503_11_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram386_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram388_run (by decide +kernel)

def box17503_11_gram386 : Tree 11 := .split 30 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954353a854a1a3814381a34151a884a1938143818031 1 10 (93327434065063) box17503_11_gram387 box17503_11_gram388
private theorem box17503_11_gram386_checked : box17503_11_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram385_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram386_run box17503_11_gram386_left_eq box17503_11_gram386_right_eq box17503_11_gram387_checked box17503_11_gram388_checked

private def box17503_11_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram385_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram389_run0 : Option (Grid 11) := box17503_11_gram389_run0Rows.map Grid.ofRows
private theorem box17503_11_gram389_run0_eq : (box17503_11_gram385_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031)) = box17503_11_gram389_run0 := by decide +kernel

private def box17503_11_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a874837183))).map Grid.toRows)
private def box17503_11_gram389_run8 : Option (Grid 11) := box17503_11_gram389_run8Rows.map Grid.ofRows
private theorem box17503_11_gram389_run8_eq : (box17503_11_gram389_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a874837183)) = box17503_11_gram389_run8 := by decide +kernel

private def box17503_11_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a19381))).map Grid.toRows)
private def box17503_11_gram389_run16 : Option (Grid 11) := box17503_11_gram389_run16Rows.map Grid.ofRows
private theorem box17503_11_gram389_run16_eq : (box17503_11_gram389_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a19381)) = box17503_11_gram389_run16 := by decide +kernel

private def box17503_11_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a0414031))).map Grid.toRows)
private def box17503_11_gram389_run24 : Option (Grid 11) := box17503_11_gram389_run24Rows.map Grid.ofRows
private theorem box17503_11_gram389_run24_eq : (box17503_11_gram389_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a0414031)) = box17503_11_gram389_run24 := by decide +kernel

private def box17503_11_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a251))).map Grid.toRows)
private def box17503_11_gram389_run32 : Option (Grid 11) := box17503_11_gram389_run32Rows.map Grid.ofRows
private theorem box17503_11_gram389_run32_eq : (box17503_11_gram389_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a251)) = box17503_11_gram389_run32 := by decide +kernel

private def box17503_11_gram389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a1))).map Grid.toRows)
private def box17503_11_gram389_run40 : Option (Grid 11) := box17503_11_gram389_run40Rows.map Grid.ofRows
private theorem box17503_11_gram389_run40_eq : (box17503_11_gram389_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a1)) = box17503_11_gram389_run40 := by decide +kernel

private def box17503_11_gram389_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run40.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a251))).map Grid.toRows)
private def box17503_11_gram389_run48 : Option (Grid 11) := box17503_11_gram389_run48Rows.map Grid.ofRows
private theorem box17503_11_gram389_run48_eq : (box17503_11_gram389_run40.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a251)) = box17503_11_gram389_run48 := by decide +kernel

private def box17503_11_gram389_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run48.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251))).map Grid.toRows)
private def box17503_11_gram389_run56 : Option (Grid 11) := box17503_11_gram389_run56Rows.map Grid.ofRows
private theorem box17503_11_gram389_run56_eq : (box17503_11_gram389_run48.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a121a0428032104276a285824342a17251)) = box17503_11_gram389_run56 := by decide +kernel

private def box17503_11_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram389_run56.bind (run row17503Orientation.signs 6 0xa21021a99276a285824372a1))).map Grid.toRows)
private def box17503_11_gram389_run64 : Option (Grid 11) := box17503_11_gram389_run64Rows.map Grid.ofRows
private theorem box17503_11_gram389_run64_eq : (box17503_11_gram389_run56.bind (run row17503Orientation.signs 6 0xa21021a99276a285824372a1)) = box17503_11_gram389_run64 := by decide +kernel

private theorem box17503_11_gram389_run : box17503_11_gram385_right.bind (run row17503Orientation.signs 70 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031) = box17503_11_gram389_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031 box17503_11_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 54 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a874837183 box17503_11_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 46 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a19381 box17503_11_gram389_run16_eq (run_from_eq row17503Orientation.signs 8 38 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a0414031 box17503_11_gram389_run24_eq (run_from_eq row17503Orientation.signs 8 30 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a251 box17503_11_gram389_run32_eq (run_from_eq row17503Orientation.signs 8 22 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a1 box17503_11_gram389_run40_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a251 box17503_11_gram389_run48_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a285824372a121a0428032104276a285824342a17251 box17503_11_gram389_run56_eq (box17503_11_gram389_run64_eq))))))))

def box17503_11_gram389 : Tree 11 := .close 70 0xa21021a99276a285824372a121a0428032104276a285824342a17251425121a0321072964276a28592a1a2517251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a140a1a3814381a08184318031
private theorem box17503_11_gram389_checked : box17503_11_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram385_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram389_run (by decide +kernel)

def box17503_11_gram385 : Tree 11 := .split 4 0x91a882a5a28584a1 1 8 (163049309957412) box17503_11_gram386 box17503_11_gram389
private theorem box17503_11_gram385_checked : box17503_11_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram384_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram385_run box17503_11_gram385_left_eq box17503_11_gram385_right_eq box17503_11_gram386_checked box17503_11_gram389_checked

private def box17503_11_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram384_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1))).map Grid.toRows)
private def box17503_11_gram390_run0 : Option (Grid 11) := box17503_11_gram390_run0Rows.map Grid.ofRows
private theorem box17503_11_gram390_run0_eq : (box17503_11_gram384_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1)) = box17503_11_gram390_run0 := by decide +kernel

private theorem box17503_11_gram390_run : box17503_11_gram384_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1) = box17503_11_gram390_run0 :=
  box17503_11_gram390_run0_eq

private def box17503_11_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram390_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram390_left : Option (Grid 11) := box17503_11_gram390_leftRows.map Grid.ofRows
private theorem box17503_11_gram390_left_eq : splitChild? row17503Orientation.signs box17503_11_gram390_run0 0 0 1 8 (163049309957412) false = box17503_11_gram390_left := by decide +kernel

private def box17503_11_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram390_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram390_right : Option (Grid 11) := box17503_11_gram390_rightRows.map Grid.ofRows
private theorem box17503_11_gram390_right_eq : splitChild? row17503Orientation.signs box17503_11_gram390_run0 0 0 1 8 (163049309957412) true = box17503_11_gram390_right := by decide +kernel

private def box17503_11_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram390_left.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0512053a850a884a190a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram391_run0 : Option (Grid 11) := box17503_11_gram391_run0Rows.map Grid.ofRows
private theorem box17503_11_gram391_run0_eq : (box17503_11_gram390_left.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0512053a850a884a190a140a1a0818031)) = box17503_11_gram391_run0 := by decide +kernel

private def box17503_11_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram391_run0.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0))).map Grid.toRows)
private def box17503_11_gram391_run8 : Option (Grid 11) := box17503_11_gram391_run8Rows.map Grid.ofRows
private theorem box17503_11_gram391_run8_eq : (box17503_11_gram391_run0.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0)) = box17503_11_gram391_run8 := by decide +kernel

private def box17503_11_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram391_run8.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a251))).map Grid.toRows)
private def box17503_11_gram391_run16 : Option (Grid 11) := box17503_11_gram391_run16Rows.map Grid.ofRows
private theorem box17503_11_gram391_run16_eq : (box17503_11_gram391_run8.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a251)) = box17503_11_gram391_run16 := by decide +kernel

private def box17503_11_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram391_run16.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a07296))).map Grid.toRows)
private def box17503_11_gram391_run24 : Option (Grid 11) := box17503_11_gram391_run24Rows.map Grid.ofRows
private theorem box17503_11_gram391_run24_eq : (box17503_11_gram391_run16.bind (run row17503Orientation.signs 8 0xa9419180a9209276a28590a2905292a172a182a021a07296)) = box17503_11_gram391_run24 := by decide +kernel

private def box17503_11_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram391_run24.bind (run row17503Orientation.signs 4 0xa9419180a9209276))).map Grid.toRows)
private def box17503_11_gram391_run32 : Option (Grid 11) := box17503_11_gram391_run32Rows.map Grid.ofRows
private theorem box17503_11_gram391_run32_eq : (box17503_11_gram391_run24.bind (run row17503Orientation.signs 4 0xa9419180a9209276)) = box17503_11_gram391_run32 := by decide +kernel

private theorem box17503_11_gram391_run : box17503_11_gram390_left.bind (run row17503Orientation.signs 36 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0512053a850a884a190a140a1a0818031) = box17503_11_gram391_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0512053a850a884a190a140a1a0818031 box17503_11_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0 box17503_11_gram391_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a251 box17503_11_gram391_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa9419180a9209276a28590a2905292a172a182a021a07296 box17503_11_gram391_run24_eq (box17503_11_gram391_run32_eq))))

def box17503_11_gram391 : Tree 11 := .close 36 0xa9419180a9209276a28590a2905292a172a182a021a072969276a285954397a154a192a172a1a25182a021a0a98051a8a2859084408182a0512053a850a884a190a140a1a0818031
private theorem box17503_11_gram391_checked : box17503_11_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram391_run (by decide +kernel)

private def box17503_11_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram390_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a19381438153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_11_gram392_run0 : Option (Grid 11) := box17503_11_gram392_run0Rows.map Grid.ofRows
private theorem box17503_11_gram392_run0_eq : (box17503_11_gram390_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a19381438153a891a851a884a1a3818031)) = box17503_11_gram392_run0 := by decide +kernel

private def box17503_11_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram392_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a1))).map Grid.toRows)
private def box17503_11_gram392_run8 : Option (Grid 11) := box17503_11_gram392_run8Rows.map Grid.ofRows
private theorem box17503_11_gram392_run8_eq : (box17503_11_gram392_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a1)) = box17503_11_gram392_run8 := by decide +kernel

private def box17503_11_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram392_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_11_gram392_run16 : Option (Grid 11) := box17503_11_gram392_run16Rows.map Grid.ofRows
private theorem box17503_11_gram392_run16_eq : (box17503_11_gram392_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198)) = box17503_11_gram392_run16 := by decide +kernel

private def box17503_11_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram392_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_11_gram392_run24 : Option (Grid 11) := box17503_11_gram392_run24Rows.map Grid.ofRows
private theorem box17503_11_gram392_run24_eq : (box17503_11_gram392_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a151989543)) = box17503_11_gram392_run24 := by decide +kernel

private def box17503_11_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram392_run24.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a8))).map Grid.toRows)
private def box17503_11_gram392_run32 : Option (Grid 11) := box17503_11_gram392_run32Rows.map Grid.ofRows
private theorem box17503_11_gram392_run32_eq : (box17503_11_gram392_run24.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25151a8)) = box17503_11_gram392_run32 := by decide +kernel

private def box17503_11_gram392_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram392_run32.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_11_gram392_run40 : Option (Grid 11) := box17503_11_gram392_run40Rows.map Grid.ofRows
private theorem box17503_11_gram392_run40_eq : (box17503_11_gram392_run32.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_11_gram392_run40 := by decide +kernel

private theorem box17503_11_gram392_run : box17503_11_gram390_right.bind (run row17503Orientation.signs 42 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a19381438153a891a851a884a1a3818031) = box17503_11_gram392_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a19381438153a891a851a884a1a3818031 box17503_11_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a1 box17503_11_gram392_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198 box17503_11_gram392_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a151989543 box17503_11_gram392_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a25121a087a575a1a25151a8 box17503_11_gram392_run32_eq (box17503_11_gram392_run40_eq)))))

private def box17503_11_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram392_run40 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram392_left : Option (Grid 11) := box17503_11_gram392_leftRows.map Grid.ofRows
private theorem box17503_11_gram392_left_eq : splitChild? row17503Orientation.signs box17503_11_gram392_run40 0 0 1 10 (93327434065063) false = box17503_11_gram392_left := by decide +kernel

private def box17503_11_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram392_run40 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram392_right : Option (Grid 11) := box17503_11_gram392_rightRows.map Grid.ofRows
private theorem box17503_11_gram392_right_eq : splitChild? row17503Orientation.signs box17503_11_gram392_run40 0 0 1 10 (93327434065063) true = box17503_11_gram392_right := by decide +kernel

private def box17503_11_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram392_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a051a8729697a175a192a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram393_run0 : Option (Grid 11) := box17503_11_gram393_run0Rows.map Grid.ofRows
private theorem box17503_11_gram393_run0_eq : (box17503_11_gram392_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a051a8729697a175a192a1a381a081a251a94121a0)) = box17503_11_gram393_run0 := by decide +kernel

private def box17503_11_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram393_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a051a87296))).map Grid.toRows)
private def box17503_11_gram393_run8 : Option (Grid 11) := box17503_11_gram393_run8Rows.map Grid.ofRows
private theorem box17503_11_gram393_run8_eq : (box17503_11_gram393_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a271a251725121a051a87296)) = box17503_11_gram393_run8 := by decide +kernel

private def box17503_11_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram393_run8.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_11_gram393_run16 : Option (Grid 11) := box17503_11_gram393_run16Rows.map Grid.ofRows
private theorem box17503_11_gram393_run16_eq : (box17503_11_gram393_run8.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_11_gram393_run16 := by decide +kernel

private theorem box17503_11_gram393_run : box17503_11_gram392_left.bind (run row17503Orientation.signs 19 0x321021a932a8927682a5a271a251725121a051a8729697a175a192a1a381a081a251a94121a0) = box17503_11_gram393_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321021a932a8927682a5a271a251725121a051a8729697a175a192a1a381a081a251a94121a0 box17503_11_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a932a8927682a5a271a251725121a051a87296 box17503_11_gram393_run8_eq (box17503_11_gram393_run16_eq))

def box17503_11_gram393 : Tree 11 := .close 19 0x321021a932a8927682a5a271a251725121a051a8729697a175a192a1a381a081a251a94121a0
private theorem box17503_11_gram393_checked : box17503_11_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram392_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram393_run (by decide +kernel)

private def box17503_11_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram392_right.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram394_run0 : Option (Grid 11) := box17503_11_gram394_run0Rows.map Grid.ofRows
private theorem box17503_11_gram394_run0_eq : (box17503_11_gram392_right.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4718387a184a140a1a381a081a25121a0)) = box17503_11_gram394_run0 := by decide +kernel

private def box17503_11_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram394_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4))).map Grid.toRows)
private def box17503_11_gram394_run8 : Option (Grid 11) := box17503_11_gram394_run8Rows.map Grid.ofRows
private theorem box17503_11_gram394_run8_eq : (box17503_11_gram394_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4)) = box17503_11_gram394_run8 := by decide +kernel

private def box17503_11_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram394_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251))).map Grid.toRows)
private def box17503_11_gram394_run16 : Option (Grid 11) := box17503_11_gram394_run16Rows.map Grid.ofRows
private theorem box17503_11_gram394_run16_eq : (box17503_11_gram394_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251)) = box17503_11_gram394_run16 := by decide +kernel

private def box17503_11_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram394_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276))).map Grid.toRows)
private def box17503_11_gram394_run24 : Option (Grid 11) := box17503_11_gram394_run24Rows.map Grid.ofRows
private theorem box17503_11_gram394_run24_eq : (box17503_11_gram394_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276)) = box17503_11_gram394_run24 := by decide +kernel

private def box17503_11_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram394_run24.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a051))).map Grid.toRows)
private def box17503_11_gram394_run32 : Option (Grid 11) := box17503_11_gram394_run32Rows.map Grid.ofRows
private theorem box17503_11_gram394_run32_eq : (box17503_11_gram394_run24.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a2513251a051)) = box17503_11_gram394_run32 := by decide +kernel

private theorem box17503_11_gram394_run : box17503_11_gram392_right.bind (run row17503Orientation.signs 40 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4718387a184a140a1a381a081a25121a0) = box17503_11_gram394_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4718387a184a140a1a381a081a25121a0 box17503_11_gram394_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4 box17503_11_gram394_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251 box17503_11_gram394_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276 box17503_11_gram394_run24_eq (box17503_11_gram394_run32_eq))))

def box17503_11_gram394 : Tree 11 := .close 40 0x9052953292a190a150a1a2513251a0515321502121305120a210321021a99276a2859543504397a154a1438172513251a941823121a0321053a891a851a891a4718387a184a140a1a381a081a25121a0
private theorem box17503_11_gram394_checked : box17503_11_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram392_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram394_run (by decide +kernel)

def box17503_11_gram392 : Tree 11 := .split 42 0xa25121a0a25121a0a25121a087a575a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a1a081a04140315198954354a19381438153a891a851a884a1a3818031 1 10 (93327434065063) box17503_11_gram393 box17503_11_gram394
private theorem box17503_11_gram392_checked : box17503_11_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram390_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram392_run box17503_11_gram392_left_eq box17503_11_gram392_right_eq box17503_11_gram393_checked box17503_11_gram394_checked

def box17503_11_gram390 : Tree 11 := .split 8 0xa0414031908393814381a94191a884a1 1 8 (163049309957412) box17503_11_gram391 box17503_11_gram392
private theorem box17503_11_gram390_checked : box17503_11_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram384_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram390_run box17503_11_gram390_left_eq box17503_11_gram390_right_eq box17503_11_gram391_checked box17503_11_gram392_checked

def box17503_11_gram384 : Tree 11 := .split 2 0x91a451a4 8 10 (-136994537865101) box17503_11_gram385 box17503_11_gram390
private theorem box17503_11_gram384_checked : box17503_11_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram374_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram384_run box17503_11_gram384_left_eq box17503_11_gram384_right_eq box17503_11_gram385_checked box17503_11_gram390_checked

def box17503_11_gram374 : Tree 11 := .split 0 0x0 1 10 (87089276379343) box17503_11_gram375 box17503_11_gram384
theorem box17503_11_gram374_checked : box17503_11_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram373_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram374_run box17503_11_gram374_left_eq box17503_11_gram374_right_eq box17503_11_gram375_checked box17503_11_gram384_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
