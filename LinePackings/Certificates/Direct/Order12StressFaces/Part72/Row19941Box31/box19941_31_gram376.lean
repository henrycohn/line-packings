module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram296_right.bind (run row19941Orientation.signs 3 0x435154b1b251))).map Grid.toRows)
private def box19941_31_gram376_run0 : Option (Grid 12) := box19941_31_gram376_run0Rows.map Grid.ofRows
private theorem box19941_31_gram376_run0_eq : (box19941_31_gram296_right.bind (run row19941Orientation.signs 3 0x435154b1b251)) = box19941_31_gram376_run0 := by decide +kernel

private theorem box19941_31_gram376_run : box19941_31_gram296_right.bind (run row19941Orientation.signs 3 0x435154b1b251) = box19941_31_gram376_run0 :=
  box19941_31_gram376_run0_eq

private def box19941_31_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram376_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram376_left : Option (Grid 12) := box19941_31_gram376_leftRows.map Grid.ofRows
private theorem box19941_31_gram376_left_eq : splitChild? row19941Orientation.signs box19941_31_gram376_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram376_left := by decide +kernel

private def box19941_31_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram376_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram376_right : Option (Grid 12) := box19941_31_gram376_rightRows.map Grid.ofRows
private theorem box19941_31_gram376_right_eq : splitChild? row19941Orientation.signs box19941_31_gram376_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram376_right := by decide +kernel

private def box19941_31_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram376_left.bind (run row19941Orientation.signs 1 0xa1b3))).map Grid.toRows)
private def box19941_31_gram377_run0 : Option (Grid 12) := box19941_31_gram377_run0Rows.map Grid.ofRows
private theorem box19941_31_gram377_run0_eq : (box19941_31_gram376_left.bind (run row19941Orientation.signs 1 0xa1b3)) = box19941_31_gram377_run0 := by decide +kernel

private theorem box19941_31_gram377_run : box19941_31_gram376_left.bind (run row19941Orientation.signs 1 0xa1b3) = box19941_31_gram377_run0 :=
  box19941_31_gram377_run0_eq

private def box19941_31_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram377_run0 0 0 4 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram377_left : Option (Grid 12) := box19941_31_gram377_leftRows.map Grid.ofRows
private theorem box19941_31_gram377_left_eq : splitChild? row19941Orientation.signs box19941_31_gram377_run0 0 0 4 11 (52835198318171) false = box19941_31_gram377_left := by decide +kernel

private def box19941_31_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram377_run0 0 0 4 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram377_right : Option (Grid 12) := box19941_31_gram377_rightRows.map Grid.ofRows
private theorem box19941_31_gram377_right_eq : splitChild? row19941Orientation.signs box19941_31_gram377_run0 0 0 4 11 (52835198318171) true = box19941_31_gram377_right := by decide +kernel

private def box19941_31_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram377_left.bind (run row19941Orientation.signs 25 0x5362653232a053ba63b8b6a763a7a5b3b7a3a673a253a043a5b1a251b341a3415341a531a031403143baa3b4a1b454b143b1))).map Grid.toRows)
private def box19941_31_gram378_run0 : Option (Grid 12) := box19941_31_gram378_run0Rows.map Grid.ofRows
private theorem box19941_31_gram378_run0_eq : (box19941_31_gram377_left.bind (run row19941Orientation.signs 25 0x5362653232a053ba63b8b6a763a7a5b3b7a3a673a253a043a5b1a251b341a3415341a531a031403143baa3b4a1b454b143b1)) = box19941_31_gram378_run0 := by decide +kernel

private theorem box19941_31_gram378_run : box19941_31_gram377_left.bind (run row19941Orientation.signs 25 0x5362653232a053ba63b8b6a763a7a5b3b7a3a673a253a043a5b1a251b341a3415341a531a031403143baa3b4a1b454b143b1) = box19941_31_gram378_run0 :=
  box19941_31_gram378_run0_eq

def box19941_31_gram378 : Tree 12 := .close 25 0x5362653232a053ba63b8b6a763a7a5b3b7a3a673a253a043a5b1a251b341a3415341a531a031403143baa3b4a1b454b143b1
private theorem box19941_31_gram378_checked : box19941_31_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram377_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram378_run (by decide +kernel)

private def box19941_31_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram377_right.bind (run row19941Orientation.signs 7 0x7081a251a5b4a1b495a487b381b3))).map Grid.toRows)
private def box19941_31_gram379_run0 : Option (Grid 12) := box19941_31_gram379_run0Rows.map Grid.ofRows
private theorem box19941_31_gram379_run0_eq : (box19941_31_gram377_right.bind (run row19941Orientation.signs 7 0x7081a251a5b4a1b495a487b381b3)) = box19941_31_gram379_run0 := by decide +kernel

private theorem box19941_31_gram379_run : box19941_31_gram377_right.bind (run row19941Orientation.signs 7 0x7081a251a5b4a1b495a487b381b3) = box19941_31_gram379_run0 :=
  box19941_31_gram379_run0_eq

private def box19941_31_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram379_run0 0 0 1 11 (108857933793623) false).map Grid.toRows)
private def box19941_31_gram379_left : Option (Grid 12) := box19941_31_gram379_leftRows.map Grid.ofRows
private theorem box19941_31_gram379_left_eq : splitChild? row19941Orientation.signs box19941_31_gram379_run0 0 0 1 11 (108857933793623) false = box19941_31_gram379_left := by decide +kernel

private def box19941_31_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram379_run0 0 0 1 11 (108857933793623) true).map Grid.toRows)
private def box19941_31_gram379_right : Option (Grid 12) := box19941_31_gram379_rightRows.map Grid.ofRows
private theorem box19941_31_gram379_right_eq : splitChild? row19941Orientation.signs box19941_31_gram379_run0 0 0 1 11 (108857933793623) true = box19941_31_gram379_right := by decide +kernel

private def box19941_31_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram379_left.bind (run row19941Orientation.signs 13 0x8073403143ba87b3b34143ba70b3b07343b16571b051b341b731))).map Grid.toRows)
private def box19941_31_gram380_run0 : Option (Grid 12) := box19941_31_gram380_run0Rows.map Grid.ofRows
private theorem box19941_31_gram380_run0_eq : (box19941_31_gram379_left.bind (run row19941Orientation.signs 13 0x8073403143ba87b3b34143ba70b3b07343b16571b051b341b731)) = box19941_31_gram380_run0 := by decide +kernel

private theorem box19941_31_gram380_run : box19941_31_gram379_left.bind (run row19941Orientation.signs 13 0x8073403143ba87b3b34143ba70b3b07343b16571b051b341b731) = box19941_31_gram380_run0 :=
  box19941_31_gram380_run0_eq

private def box19941_31_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram380_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram380_left : Option (Grid 12) := box19941_31_gram380_leftRows.map Grid.ofRows
private theorem box19941_31_gram380_left_eq : splitChild? row19941Orientation.signs box19941_31_gram380_run0 0 0 4 11 (64039745413261) false = box19941_31_gram380_left := by decide +kernel

private def box19941_31_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram380_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram380_right : Option (Grid 12) := box19941_31_gram380_rightRows.map Grid.ofRows
private theorem box19941_31_gram380_right_eq : splitChild? row19941Orientation.signs box19941_31_gram380_run0 0 0 4 11 (64039745413261) true = box19941_31_gram380_right := by decide +kernel

private def box19941_31_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram380_left.bind (run row19941Orientation.signs 32 0x1053536250b132a0a0b3b0a3a263a06363b0b630b6a760b460526532b671b3415341b0415041403164b0a63063206120321043bab6a7a0b3a653a253215360526532a051b341a34153415041403143ba63b8a5b4a1b454b143b1b671b341))).map Grid.toRows)
private def box19941_31_gram381_run0 : Option (Grid 12) := box19941_31_gram381_run0Rows.map Grid.ofRows
private theorem box19941_31_gram381_run0_eq : (box19941_31_gram380_left.bind (run row19941Orientation.signs 32 0x1053536250b132a0a0b3b0a3a263a06363b0b630b6a760b460526532b671b3415341b0415041403164b0a63063206120321043bab6a7a0b3a653a253215360526532a051b341a34153415041403143ba63b8a5b4a1b454b143b1b671b341)) = box19941_31_gram381_run0 := by decide +kernel

private def box19941_31_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram381_run0.bind (run row19941Orientation.signs 15 0x1053536250b132a0a0b3b0a3a263a06363b0b630b6a760b460526532b671))).map Grid.toRows)
private def box19941_31_gram381_run32 : Option (Grid 12) := box19941_31_gram381_run32Rows.map Grid.ofRows
private theorem box19941_31_gram381_run32_eq : (box19941_31_gram381_run0.bind (run row19941Orientation.signs 15 0x1053536250b132a0a0b3b0a3a263a06363b0b630b6a760b460526532b671)) = box19941_31_gram381_run32 := by decide +kernel

private theorem box19941_31_gram381_run : box19941_31_gram380_left.bind (run row19941Orientation.signs 47 0x1053536250b132a0a0b3b0a3a263a06363b0b630b6a760b460526532b671b3415341b0415041403164b0a63063206120321043bab6a7a0b3a653a253215360526532a051b341a34153415041403143ba63b8a5b4a1b454b143b1b671b341) = box19941_31_gram381_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x1053536250b132a0a0b3b0a3a263a06363b0b630b6a760b460526532b671b3415341b0415041403164b0a63063206120321043bab6a7a0b3a653a253215360526532a051b341a34153415041403143ba63b8a5b4a1b454b143b1b671b341 box19941_31_gram381_run0_eq (box19941_31_gram381_run32_eq)

def box19941_31_gram381 : Tree 12 := .close 47 0x1053536250b132a0a0b3b0a3a263a06363b0b630b6a760b460526532b671b3415341b0415041403164b0a63063206120321043bab6a7a0b3a653a253215360526532a051b341a34153415041403143ba63b8a5b4a1b454b143b1b671b341
private theorem box19941_31_gram381_checked : box19941_31_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram380_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram381_run (by decide +kernel)

private def box19941_31_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram380_right.bind (run row19941Orientation.signs 32 0xb6a760b4b6719041a630213063206120321060b49174215360529781b671b251a3415341b041504140316120321043bab6a7918487b381b3a6532153605265324351a051b341a34153415041403184b074ba43ba63b8a5b4a1b4b07354b1b671b341))).map Grid.toRows)
private def box19941_31_gram382_run0 : Option (Grid 12) := box19941_31_gram382_run0Rows.map Grid.ofRows
private theorem box19941_31_gram382_run0_eq : (box19941_31_gram380_right.bind (run row19941Orientation.signs 32 0xb6a760b4b6719041a630213063206120321060b49174215360529781b671b251a3415341b041504140316120321043bab6a7918487b381b3a6532153605265324351a051b341a34153415041403184b074ba43ba63b8a5b4a1b4b07354b1b671b341)) = box19941_31_gram382_run0 := by decide +kernel

private def box19941_31_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram382_run0.bind (run row19941Orientation.signs 17 0xb6a760b4b6719041a630213063206120321060b49174215360529781b671b251a341))).map Grid.toRows)
private def box19941_31_gram382_run32 : Option (Grid 12) := box19941_31_gram382_run32Rows.map Grid.ofRows
private theorem box19941_31_gram382_run32_eq : (box19941_31_gram382_run0.bind (run row19941Orientation.signs 17 0xb6a760b4b6719041a630213063206120321060b49174215360529781b671b251a341)) = box19941_31_gram382_run32 := by decide +kernel

private theorem box19941_31_gram382_run : box19941_31_gram380_right.bind (run row19941Orientation.signs 49 0xb6a760b4b6719041a630213063206120321060b49174215360529781b671b251a3415341b041504140316120321043bab6a7918487b381b3a6532153605265324351a051b341a34153415041403184b074ba43ba63b8a5b4a1b4b07354b1b671b341) = box19941_31_gram382_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb6a760b4b6719041a630213063206120321060b49174215360529781b671b251a3415341b041504140316120321043bab6a7918487b381b3a6532153605265324351a051b341a34153415041403184b074ba43ba63b8a5b4a1b4b07354b1b671b341 box19941_31_gram382_run0_eq (box19941_31_gram382_run32_eq)

private def box19941_31_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram382_run32 0 0 4 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram382_left : Option (Grid 12) := box19941_31_gram382_leftRows.map Grid.ofRows
private theorem box19941_31_gram382_left_eq : splitChild? row19941Orientation.signs box19941_31_gram382_run32 0 0 4 11 (69642018960806) false = box19941_31_gram382_left := by decide +kernel

private def box19941_31_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram382_run32 0 0 4 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram382_right : Option (Grid 12) := box19941_31_gram382_rightRows.map Grid.ofRows
private theorem box19941_31_gram382_right_eq : splitChild? row19941Orientation.signs box19941_31_gram382_run32 0 0 4 11 (69642018960806) true = box19941_31_gram382_right := by decide +kernel

private def box19941_31_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram382_left.bind (run row19941Orientation.signs 32 0x312021ba32a663a5b265b654b6a365a3a263a653a2536532a341534164b063b0b630321043ba21536052b63265326381b6714351b341a3415341b0415041403121306120321043ba71baa5b4a1b461b460b4b253215354b143b1b671b341b04164b061203210))).map Grid.toRows)
private def box19941_31_gram383_run0 : Option (Grid 12) := box19941_31_gram383_run0Rows.map Grid.ofRows
private theorem box19941_31_gram383_run0_eq : (box19941_31_gram382_left.bind (run row19941Orientation.signs 32 0x312021ba32a663a5b265b654b6a365a3a263a653a2536532a341534164b063b0b630321043ba21536052b63265326381b6714351b341a3415341b0415041403121306120321043ba71baa5b4a1b461b460b4b253215354b143b1b671b341b04164b061203210)) = box19941_31_gram383_run0 := by decide +kernel

private def box19941_31_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram383_run0.bind (run row19941Orientation.signs 19 0x312021ba32a663a5b265b654b6a365a3a263a653a2536532a341534164b063b0b630321043ba))).map Grid.toRows)
private def box19941_31_gram383_run32 : Option (Grid 12) := box19941_31_gram383_run32Rows.map Grid.ofRows
private theorem box19941_31_gram383_run32_eq : (box19941_31_gram383_run0.bind (run row19941Orientation.signs 19 0x312021ba32a663a5b265b654b6a365a3a263a653a2536532a341534164b063b0b630321043ba)) = box19941_31_gram383_run32 := by decide +kernel

private theorem box19941_31_gram383_run : box19941_31_gram382_left.bind (run row19941Orientation.signs 51 0x312021ba32a663a5b265b654b6a365a3a263a653a2536532a341534164b063b0b630321043ba21536052b63265326381b6714351b341a3415341b0415041403121306120321043ba71baa5b4a1b461b460b4b253215354b143b1b671b341b04164b061203210) = box19941_31_gram383_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x312021ba32a663a5b265b654b6a365a3a263a653a2536532a341534164b063b0b630321043ba21536052b63265326381b6714351b341a3415341b0415041403121306120321043ba71baa5b4a1b461b460b4b253215354b143b1b671b341b04164b061203210 box19941_31_gram383_run0_eq (box19941_31_gram383_run32_eq)

def box19941_31_gram383 : Tree 12 := .close 51 0x312021ba32a663a5b265b654b6a365a3a263a653a2536532a341534164b063b0b630321043ba21536052b63265326381b6714351b341a3415341b0415041403121306120321043ba71baa5b4a1b461b460b4b253215354b143b1b671b341b04164b061203210
private theorem box19941_31_gram383_checked : box19941_31_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram382_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram383_run (by decide +kernel)

private def box19941_31_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram382_right.bind (run row19941Orientation.signs 32 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b460b49084725321536052b6326381b6714351a051b3415341504140316120321075ba74ba43ba71baa5b4a1b461b460b481b3b25354b1b671b34184b064b06120))).map Grid.toRows)
private def box19941_31_gram384_run0 : Option (Grid 12) := box19941_31_gram384_run0Rows.map Grid.ofRows
private theorem box19941_31_gram384_run0_eq : (box19941_31_gram382_right.bind (run row19941Orientation.signs 32 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b460b49084725321536052b6326381b6714351a051b3415341504140316120321075ba74ba43ba71baa5b4a1b461b460b481b3b25354b1b671b34184b064b06120)) = box19941_31_gram384_run0 := by decide +kernel

private def box19941_31_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram384_run0.bind (run row19941Orientation.signs 32 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b4))).map Grid.toRows)
private def box19941_31_gram384_run32 : Option (Grid 12) := box19941_31_gram384_run32Rows.map Grid.ofRows
private theorem box19941_31_gram384_run32_eq : (box19941_31_gram384_run0.bind (run row19941Orientation.signs 32 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b4)) = box19941_31_gram384_run32 := by decide +kernel

private def box19941_31_gram384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram384_run32.bind (run row19941Orientation.signs 10 0x96429261423192a0a94061302130321032a64296))).map Grid.toRows)
private def box19941_31_gram384_run64 : Option (Grid 12) := box19941_31_gram384_run64Rows.map Grid.ofRows
private theorem box19941_31_gram384_run64_eq : (box19941_31_gram384_run32.bind (run row19941Orientation.signs 10 0x96429261423192a0a94061302130321032a64296)) = box19941_31_gram384_run64 := by decide +kernel

private theorem box19941_31_gram384_run : box19941_31_gram382_right.bind (run row19941Orientation.signs 74 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b460b49084725321536052b6326381b6714351a051b3415341504140316120321075ba74ba43ba71baa5b4a1b461b460b481b3b25354b1b671b34184b064b06120) = box19941_31_gram384_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b460b49084725321536052b6326381b6714351a051b3415341504140316120321075ba74ba43ba71baa5b4a1b461b460b481b3b25354b1b671b34184b064b06120 box19941_31_gram384_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b4 box19941_31_gram384_run32_eq (box19941_31_gram384_run64_eq))

def box19941_31_gram384 : Tree 12 := .close 74 0x96429261423192a0a94061302130321032a6429664b521b563a521a5a365b265926561b460b495749174b6a365a3a563a263b063a063b653a653a2539062653292719761a341403164b063b0b6306120321061b460b49084725321536052b6326381b6714351a051b3415341504140316120321075ba74ba43ba71baa5b4a1b461b460b481b3b25354b1b671b34184b064b06120
private theorem box19941_31_gram384_checked : box19941_31_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram382_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram384_run (by decide +kernel)

def box19941_31_gram382 : Tree 12 := .split 49 0xb6a760b4b6719041a630213063206120321060b49174215360529781b671b251a3415341b041504140316120321043bab6a7918487b381b3a6532153605265324351a051b341a34153415041403184b074ba43ba63b8a5b4a1b4b07354b1b671b341 4 11 (69642018960806) box19941_31_gram383 box19941_31_gram384
private theorem box19941_31_gram382_checked : box19941_31_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram380_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram382_run box19941_31_gram382_left_eq box19941_31_gram382_right_eq box19941_31_gram383_checked box19941_31_gram384_checked

def box19941_31_gram380 : Tree 12 := .split 13 0x8073403143ba87b3b34143ba70b3b07343b16571b051b341b731 4 11 (64039745413261) box19941_31_gram381 box19941_31_gram382
private theorem box19941_31_gram380_checked : box19941_31_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram379_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram380_run box19941_31_gram380_left_eq box19941_31_gram380_right_eq box19941_31_gram381_checked box19941_31_gram382_checked

private def box19941_31_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram379_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram385_run0 : Option (Grid 12) := box19941_31_gram385_run0Rows.map Grid.ofRows
private theorem box19941_31_gram385_run0_eq : (box19941_31_gram379_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram385_run0 := by decide +kernel

private theorem box19941_31_gram385_run : box19941_31_gram379_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram385_run0 :=
  box19941_31_gram385_run0_eq

def box19941_31_gram385 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram385_checked : box19941_31_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram379_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram385_run (by decide +kernel)

def box19941_31_gram379 : Tree 12 := .split 7 0x7081a251a5b4a1b495a487b381b3 1 11 (108857933793623) box19941_31_gram380 box19941_31_gram385
private theorem box19941_31_gram379_checked : box19941_31_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram377_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram379_run box19941_31_gram379_left_eq box19941_31_gram379_right_eq box19941_31_gram380_checked box19941_31_gram385_checked

def box19941_31_gram377 : Tree 12 := .split 1 0xa1b3 4 11 (52835198318171) box19941_31_gram378 box19941_31_gram379
private theorem box19941_31_gram377_checked : box19941_31_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram376_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram377_run box19941_31_gram377_left_eq box19941_31_gram377_right_eq box19941_31_gram378_checked box19941_31_gram379_checked

private def box19941_31_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram376_right.bind (run row19941Orientation.signs 2 0xa2b5b253))).map Grid.toRows)
private def box19941_31_gram386_run0 : Option (Grid 12) := box19941_31_gram386_run0Rows.map Grid.ofRows
private theorem box19941_31_gram386_run0_eq : (box19941_31_gram376_right.bind (run row19941Orientation.signs 2 0xa2b5b253)) = box19941_31_gram386_run0 := by decide +kernel

private theorem box19941_31_gram386_run : box19941_31_gram376_right.bind (run row19941Orientation.signs 2 0xa2b5b253) = box19941_31_gram386_run0 :=
  box19941_31_gram386_run0_eq

private def box19941_31_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram386_run0 0 0 4 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram386_left : Option (Grid 12) := box19941_31_gram386_leftRows.map Grid.ofRows
private theorem box19941_31_gram386_left_eq : splitChild? row19941Orientation.signs box19941_31_gram386_run0 0 0 4 11 (52835198318171) false = box19941_31_gram386_left := by decide +kernel

private def box19941_31_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram386_run0 0 0 4 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram386_right : Option (Grid 12) := box19941_31_gram386_rightRows.map Grid.ofRows
private theorem box19941_31_gram386_right_eq : splitChild? row19941Orientation.signs box19941_31_gram386_run0 0 0 4 11 (52835198318171) true = box19941_31_gram386_right := by decide +kernel

private def box19941_31_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram386_left.bind (run row19941Orientation.signs 8 0xa5b3a3415341a53143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram387_run0 : Option (Grid 12) := box19941_31_gram387_run0Rows.map Grid.ofRows
private theorem box19941_31_gram387_run0_eq : (box19941_31_gram386_left.bind (run row19941Orientation.signs 8 0xa5b3a3415341a53143baa5b4a1b454b1)) = box19941_31_gram387_run0 := by decide +kernel

private theorem box19941_31_gram387_run : box19941_31_gram386_left.bind (run row19941Orientation.signs 8 0xa5b3a3415341a53143baa5b4a1b454b1) = box19941_31_gram387_run0 :=
  box19941_31_gram387_run0_eq

def box19941_31_gram387 : Tree 12 := .close 8 0xa5b3a3415341a53143baa5b4a1b454b1
private theorem box19941_31_gram387_checked : box19941_31_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram386_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram387_run (by decide +kernel)

private def box19941_31_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram386_right.bind (run row19941Orientation.signs 10 0x6571a054a5b3a0517541a341403143baa5b4a1b4))).map Grid.toRows)
private def box19941_31_gram388_run0 : Option (Grid 12) := box19941_31_gram388_run0Rows.map Grid.ofRows
private theorem box19941_31_gram388_run0_eq : (box19941_31_gram386_right.bind (run row19941Orientation.signs 10 0x6571a054a5b3a0517541a341403143baa5b4a1b4)) = box19941_31_gram388_run0 := by decide +kernel

private theorem box19941_31_gram388_run : box19941_31_gram386_right.bind (run row19941Orientation.signs 10 0x6571a054a5b3a0517541a341403143baa5b4a1b4) = box19941_31_gram388_run0 :=
  box19941_31_gram388_run0_eq

private def box19941_31_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram388_run0 0 0 1 11 (108857933793623) false).map Grid.toRows)
private def box19941_31_gram388_left : Option (Grid 12) := box19941_31_gram388_leftRows.map Grid.ofRows
private theorem box19941_31_gram388_left_eq : splitChild? row19941Orientation.signs box19941_31_gram388_run0 0 0 1 11 (108857933793623) false = box19941_31_gram388_left := by decide +kernel

private def box19941_31_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram388_run0 0 0 1 11 (108857933793623) true).map Grid.toRows)
private def box19941_31_gram388_right : Option (Grid 12) := box19941_31_gram388_rightRows.map Grid.ofRows
private theorem box19941_31_gram388_right_eq : splitChild? row19941Orientation.signs box19941_31_gram388_run0 0 0 1 11 (108857933793623) true = box19941_31_gram388_right := by decide +kernel

private def box19941_31_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram388_left.bind (run row19941Orientation.signs 32 0xa26121306120321061bab6a7a1b5b754a5b3a2b360b3a263b653a6537453b253615321535362b6326532213063203210b6a721b5b7547453b253a25353626052a632b051a3415041403121306320321075ba21b5b754a2b3a6537453b253a2535362605265326571435153415041213063206120321021b5a5b454b1))).map Grid.toRows)
private def box19941_31_gram389_run0 : Option (Grid 12) := box19941_31_gram389_run0Rows.map Grid.ofRows
private theorem box19941_31_gram389_run0_eq : (box19941_31_gram388_left.bind (run row19941Orientation.signs 32 0xa26121306120321061bab6a7a1b5b754a5b3a2b360b3a263b653a6537453b253615321535362b6326532213063203210b6a721b5b7547453b253a25353626052a632b051a3415041403121306320321075ba21b5b754a2b3a6537453b253a2535362605265326571435153415041213063206120321021b5a5b454b1)) = box19941_31_gram389_run0 := by decide +kernel

private def box19941_31_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram389_run0.bind (run row19941Orientation.signs 30 0xa26121306120321061bab6a7a1b5b754a5b3a2b360b3a263b653a6537453b253615321535362b6326532213063203210b6a721b5b7547453b253a253))).map Grid.toRows)
private def box19941_31_gram389_run32 : Option (Grid 12) := box19941_31_gram389_run32Rows.map Grid.ofRows
private theorem box19941_31_gram389_run32_eq : (box19941_31_gram389_run0.bind (run row19941Orientation.signs 30 0xa26121306120321061bab6a7a1b5b754a5b3a2b360b3a263b653a6537453b253615321535362b6326532213063203210b6a721b5b7547453b253a253)) = box19941_31_gram389_run32 := by decide +kernel

private theorem box19941_31_gram389_run : box19941_31_gram388_left.bind (run row19941Orientation.signs 62 0xa26121306120321061bab6a7a1b5b754a5b3a2b360b3a263b653a6537453b253615321535362b6326532213063203210b6a721b5b7547453b253a25353626052a632b051a3415041403121306320321075ba21b5b754a2b3a6537453b253a2535362605265326571435153415041213063206120321021b5a5b454b1) = box19941_31_gram389_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0xa26121306120321061bab6a7a1b5b754a5b3a2b360b3a263b653a6537453b253615321535362b6326532213063203210b6a721b5b7547453b253a25353626052a632b051a3415041403121306320321075ba21b5b754a2b3a6537453b253a2535362605265326571435153415041213063206120321021b5a5b454b1 box19941_31_gram389_run0_eq (box19941_31_gram389_run32_eq)

def box19941_31_gram389 : Tree 12 := .close 62 0xa26121306120321061bab6a7a1b5b754a5b3a2b360b3a263b653a6537453b253615321535362b6326532213063203210b6a721b5b7547453b253a25353626052a632b051a3415041403121306320321075ba21b5b754a2b3a6537453b253a2535362605265326571435153415041213063206120321021b5a5b454b1
private theorem box19941_31_gram389_checked : box19941_31_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram388_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram389_run (by decide +kernel)

private def box19941_31_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram388_right.bind (run row19941Orientation.signs 32 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b470b47453a253215360526532a341b0415041403121306320321075baa5b321536052653243515341504165206320a5b4a1b4a0b3605254b150b1b051b041b731))).map Grid.toRows)
private def box19941_31_gram390_run0 : Option (Grid 12) := box19941_31_gram390_run0Rows.map Grid.ofRows
private theorem box19941_31_gram390_run0_eq : (box19941_31_gram388_right.bind (run row19941Orientation.signs 32 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b470b47453a253215360526532a341b0415041403121306320321075baa5b321536052653243515341504165206320a5b4a1b4a0b3605254b150b1b051b041b731)) = box19941_31_gram390_run0 := by decide +kernel

private def box19941_31_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram390_run0.bind (run row19941Orientation.signs 32 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b4))).map Grid.toRows)
private def box19941_31_gram390_run32 : Option (Grid 12) := box19941_31_gram390_run32Rows.map Grid.ofRows
private theorem box19941_31_gram390_run32_eq : (box19941_31_gram390_run0.bind (run row19941Orientation.signs 32 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b4)) = box19941_31_gram390_run32 := by decide +kernel

private def box19941_31_gram390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram390_run32.bind (run row19941Orientation.signs 9 0x32a6a2b5b2a532a5b26565a3b2a3a563a263))).map Grid.toRows)
private def box19941_31_gram390_run64 : Option (Grid 12) := box19941_31_gram390_run64Rows.map Grid.ofRows
private theorem box19941_31_gram390_run64_eq : (box19941_31_gram390_run32.bind (run row19941Orientation.signs 9 0x32a6a2b5b2a532a5b26565a3b2a3a563a263)) = box19941_31_gram390_run64 := by decide +kernel

private theorem box19941_31_gram390_run : box19941_31_gram388_right.bind (run row19941Orientation.signs 73 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b470b47453a253215360526532a341b0415041403121306320321075baa5b321536052653243515341504165206320a5b4a1b4a0b3605254b150b1b051b041b731) = box19941_31_gram390_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b470b47453a253215360526532a341b0415041403121306320321075baa5b321536052653243515341504165206320a5b4a1b4a0b3605254b150b1b051b041b731 box19941_31_gram390_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b4 box19941_31_gram390_run32_eq (box19941_31_gram390_run64_eq))

def box19941_31_gram390 : Tree 12 := .close 73 0x32a6a2b5b2a532a5b26565a3b2a3a563a263b653a653653263b0b630b632b6a7a63060b363203210b6a760b421536052a6326532213063203210b6a7a25321536052a6326532b730a630213063203210a0b470b47453a253215360526532a341b0415041403121306320321075baa5b321536052653243515341504165206320a5b4a1b4a0b3605254b150b1b051b041b731
private theorem box19941_31_gram390_checked : box19941_31_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram388_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram390_run (by decide +kernel)

def box19941_31_gram388 : Tree 12 := .split 10 0x6571a054a5b3a0517541a341403143baa5b4a1b4 1 11 (108857933793623) box19941_31_gram389 box19941_31_gram390
private theorem box19941_31_gram388_checked : box19941_31_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram386_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram388_run box19941_31_gram388_left_eq box19941_31_gram388_right_eq box19941_31_gram389_checked box19941_31_gram390_checked

def box19941_31_gram386 : Tree 12 := .split 2 0xa2b5b253 4 11 (52835198318171) box19941_31_gram387 box19941_31_gram388
private theorem box19941_31_gram386_checked : box19941_31_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram376_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram386_run box19941_31_gram386_left_eq box19941_31_gram386_right_eq box19941_31_gram387_checked box19941_31_gram388_checked

def box19941_31_gram376 : Tree 12 := .split 3 0x435154b1b251 3 11 (-97653386698534) box19941_31_gram377 box19941_31_gram386
theorem box19941_31_gram376_checked : box19941_31_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram296_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram376_run box19941_31_gram376_left_eq box19941_31_gram376_right_eq box19941_31_gram377_checked box19941_31_gram386_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
