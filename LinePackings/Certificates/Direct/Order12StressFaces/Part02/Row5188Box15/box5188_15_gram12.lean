module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.Bounds

/-! # Gram checks for row 5188 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_15_gram12_run : box5188_15_gram11_left.bind (run row5188Orientation.signs 0 0x0) = box5188_15_gram11_left :=
  run_from_zero row5188Orientation.signs 0 box5188_15_gram11_left

private def box5188_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram11_left 0 0 3 9 (-70103727813815) false).map Grid.toRows)
private def box5188_15_gram12_left : Option (Grid 12) := box5188_15_gram12_leftRows.map Grid.ofRows
private theorem box5188_15_gram12_left_eq : splitChild? row5188Orientation.signs box5188_15_gram11_left 0 0 3 9 (-70103727813815) false = box5188_15_gram12_left := by decide +kernel

private def box5188_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram11_left 0 0 3 9 (-70103727813815) true).map Grid.toRows)
private def box5188_15_gram12_right : Option (Grid 12) := box5188_15_gram12_rightRows.map Grid.ofRows
private theorem box5188_15_gram12_right_eq : splitChild? row5188Orientation.signs box5188_15_gram11_left 0 0 3 9 (-70103727813815) true = box5188_15_gram12_right := by decide +kernel

private def box5188_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram12_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_15_gram13_run0 : Option (Grid 12) := box5188_15_gram13_run0Rows.map Grid.ofRows
private theorem box5188_15_gram13_run0_eq : (box5188_15_gram12_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_15_gram13_run0 := by decide +kernel

private theorem box5188_15_gram13_run : box5188_15_gram12_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_15_gram13_run0 :=
  box5188_15_gram13_run0_eq

private def box5188_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram13_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5188_15_gram13_left : Option (Grid 12) := box5188_15_gram13_leftRows.map Grid.ofRows
private theorem box5188_15_gram13_left_eq : splitChild? row5188Orientation.signs box5188_15_gram13_run0 0 0 2 3 (88202709844687) false = box5188_15_gram13_left := by decide +kernel

private def box5188_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram13_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5188_15_gram13_right : Option (Grid 12) := box5188_15_gram13_rightRows.map Grid.ofRows
private theorem box5188_15_gram13_right_eq : splitChild? row5188Orientation.signs box5188_15_gram13_run0 0 0 2 3 (88202709844687) true = box5188_15_gram13_right := by decide +kernel

private def box5188_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram13_left.bind (run row5188Orientation.signs 8 0x512050626032326165216130512021635192506260327230))).map Grid.toRows)
private def box5188_15_gram14_run0 : Option (Grid 12) := box5188_15_gram14_run0Rows.map Grid.ofRows
private theorem box5188_15_gram14_run0_eq : (box5188_15_gram13_left.bind (run row5188Orientation.signs 8 0x512050626032326165216130512021635192506260327230)) = box5188_15_gram14_run0 := by decide +kernel

private def box5188_15_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram14_run0.bind (run row5188Orientation.signs 4 0x5120506260323261))).map Grid.toRows)
private def box5188_15_gram14_run8 : Option (Grid 12) := box5188_15_gram14_run8Rows.map Grid.ofRows
private theorem box5188_15_gram14_run8_eq : (box5188_15_gram14_run0.bind (run row5188Orientation.signs 4 0x5120506260323261)) = box5188_15_gram14_run8 := by decide +kernel

private theorem box5188_15_gram14_run : box5188_15_gram13_left.bind (run row5188Orientation.signs 12 0x512050626032326165216130512021635192506260327230) = box5188_15_gram14_run8 :=
  run_from_eq row5188Orientation.signs 8 4 0x512050626032326165216130512021635192506260327230 box5188_15_gram14_run0_eq (box5188_15_gram14_run8_eq)

private def box5188_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram14_run8 0 0 2 9 (51243314361844) false).map Grid.toRows)
private def box5188_15_gram14_left : Option (Grid 12) := box5188_15_gram14_leftRows.map Grid.ofRows
private theorem box5188_15_gram14_left_eq : splitChild? row5188Orientation.signs box5188_15_gram14_run8 0 0 2 9 (51243314361844) false = box5188_15_gram14_left := by decide +kernel

private def box5188_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram14_run8 0 0 2 9 (51243314361844) true).map Grid.toRows)
private def box5188_15_gram14_right : Option (Grid 12) := box5188_15_gram14_rightRows.map Grid.ofRows
private theorem box5188_15_gram14_right_eq : splitChild? row5188Orientation.signs box5188_15_gram14_run8 0 0 2 9 (51243314361844) true = box5188_15_gram14_right := by decide +kernel

private def box5188_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram14_left.bind (run row5188Orientation.signs 8 0x512050626521512050626521729551929132))).map Grid.toRows)
private def box5188_15_gram15_run0 : Option (Grid 12) := box5188_15_gram15_run0Rows.map Grid.ofRows
private theorem box5188_15_gram15_run0_eq : (box5188_15_gram14_left.bind (run row5188Orientation.signs 8 0x512050626521512050626521729551929132)) = box5188_15_gram15_run0 := by decide +kernel

private def box5188_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram15_run0.bind (run row5188Orientation.signs 1 0x5120))).map Grid.toRows)
private def box5188_15_gram15_run8 : Option (Grid 12) := box5188_15_gram15_run8Rows.map Grid.ofRows
private theorem box5188_15_gram15_run8_eq : (box5188_15_gram15_run0.bind (run row5188Orientation.signs 1 0x5120)) = box5188_15_gram15_run8 := by decide +kernel

private theorem box5188_15_gram15_run : box5188_15_gram14_left.bind (run row5188Orientation.signs 9 0x512050626521512050626521729551929132) = box5188_15_gram15_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x512050626521512050626521729551929132 box5188_15_gram15_run0_eq (box5188_15_gram15_run8_eq)

private def box5188_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram15_run8 0 0 3 9 (-90217405743921) false).map Grid.toRows)
private def box5188_15_gram15_left : Option (Grid 12) := box5188_15_gram15_leftRows.map Grid.ofRows
private theorem box5188_15_gram15_left_eq : splitChild? row5188Orientation.signs box5188_15_gram15_run8 0 0 3 9 (-90217405743921) false = box5188_15_gram15_left := by decide +kernel

private def box5188_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram15_run8 0 0 3 9 (-90217405743921) true).map Grid.toRows)
private def box5188_15_gram15_right : Option (Grid 12) := box5188_15_gram15_rightRows.map Grid.ofRows
private theorem box5188_15_gram15_right_eq : splitChild? row5188Orientation.signs box5188_15_gram15_run8 0 0 3 9 (-90217405743921) true = box5188_15_gram15_right := by decide +kernel

private def box5188_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram15_left.bind (run row5188Orientation.signs 7 0x1063615251325397536275217293))).map Grid.toRows)
private def box5188_15_gram16_run0 : Option (Grid 12) := box5188_15_gram16_run0Rows.map Grid.ofRows
private theorem box5188_15_gram16_run0_eq : (box5188_15_gram15_left.bind (run row5188Orientation.signs 7 0x1063615251325397536275217293)) = box5188_15_gram16_run0 := by decide +kernel

private theorem box5188_15_gram16_run : box5188_15_gram15_left.bind (run row5188Orientation.signs 7 0x1063615251325397536275217293) = box5188_15_gram16_run0 :=
  box5188_15_gram16_run0_eq

def box5188_15_gram16 : Tree 12 := .close 7 0x1063615251325397536275217293
private theorem box5188_15_gram16_checked : box5188_15_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram16_run (by decide +kernel)

private def box5188_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram15_right.bind (run row5188Orientation.signs 8 0x513051205397756321635063506261525132652153977693516353629621752165217293519296329132))).map Grid.toRows)
private def box5188_15_gram17_run0 : Option (Grid 12) := box5188_15_gram17_run0Rows.map Grid.ofRows
private theorem box5188_15_gram17_run0_eq : (box5188_15_gram15_right.bind (run row5188Orientation.signs 8 0x513051205397756321635063506261525132652153977693516353629621752165217293519296329132)) = box5188_15_gram17_run0 := by decide +kernel

private def box5188_15_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram17_run0.bind (run row5188Orientation.signs 8 0x5130512053977563216350635062615251326521539776935163))).map Grid.toRows)
private def box5188_15_gram17_run8 : Option (Grid 12) := box5188_15_gram17_run8Rows.map Grid.ofRows
private theorem box5188_15_gram17_run8_eq : (box5188_15_gram17_run0.bind (run row5188Orientation.signs 8 0x5130512053977563216350635062615251326521539776935163)) = box5188_15_gram17_run8 := by decide +kernel

private def box5188_15_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram17_run8.bind (run row5188Orientation.signs 5 0x51305120539775632163))).map Grid.toRows)
private def box5188_15_gram17_run16 : Option (Grid 12) := box5188_15_gram17_run16Rows.map Grid.ofRows
private theorem box5188_15_gram17_run16_eq : (box5188_15_gram17_run8.bind (run row5188Orientation.signs 5 0x51305120539775632163)) = box5188_15_gram17_run16 := by decide +kernel

private theorem box5188_15_gram17_run : box5188_15_gram15_right.bind (run row5188Orientation.signs 21 0x513051205397756321635063506261525132652153977693516353629621752165217293519296329132) = box5188_15_gram17_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x513051205397756321635063506261525132652153977693516353629621752165217293519296329132 box5188_15_gram17_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x5130512053977563216350635062615251326521539776935163 box5188_15_gram17_run8_eq (box5188_15_gram17_run16_eq))

def box5188_15_gram17 : Tree 12 := .close 21 0x513051205397756321635063506261525132652153977693516353629621752165217293519296329132
private theorem box5188_15_gram17_checked : box5188_15_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram17_run (by decide +kernel)

def box5188_15_gram15 : Tree 12 := .split 9 0x512050626521512050626521729551929132 3 9 (-90217405743921) box5188_15_gram16 box5188_15_gram17
private theorem box5188_15_gram15_checked : box5188_15_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram15_run box5188_15_gram15_left_eq box5188_15_gram15_right_eq box5188_15_gram16_checked box5188_15_gram17_checked

private def box5188_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram14_right.bind (run row5188Orientation.signs 8 0x71435132403143214210516353925362962165217295429351929132))).map Grid.toRows)
private def box5188_15_gram18_run0 : Option (Grid 12) := box5188_15_gram18_run0Rows.map Grid.ofRows
private theorem box5188_15_gram18_run0_eq : (box5188_15_gram14_right.bind (run row5188Orientation.signs 8 0x71435132403143214210516353925362962165217295429351929132)) = box5188_15_gram18_run0 := by decide +kernel

private def box5188_15_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram18_run0.bind (run row5188Orientation.signs 6 0x714351324031432142105163))).map Grid.toRows)
private def box5188_15_gram18_run8 : Option (Grid 12) := box5188_15_gram18_run8Rows.map Grid.ofRows
private theorem box5188_15_gram18_run8_eq : (box5188_15_gram18_run0.bind (run row5188Orientation.signs 6 0x714351324031432142105163)) = box5188_15_gram18_run8 := by decide +kernel

private theorem box5188_15_gram18_run : box5188_15_gram14_right.bind (run row5188Orientation.signs 14 0x71435132403143214210516353925362962165217295429351929132) = box5188_15_gram18_run8 :=
  run_from_eq row5188Orientation.signs 8 6 0x71435132403143214210516353925362962165217295429351929132 box5188_15_gram18_run0_eq (box5188_15_gram18_run8_eq)

private def box5188_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram18_run8 0 0 3 9 (-90217405743921) false).map Grid.toRows)
private def box5188_15_gram18_left : Option (Grid 12) := box5188_15_gram18_leftRows.map Grid.ofRows
private theorem box5188_15_gram18_left_eq : splitChild? row5188Orientation.signs box5188_15_gram18_run8 0 0 3 9 (-90217405743921) false = box5188_15_gram18_left := by decide +kernel

private def box5188_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram18_run8 0 0 3 9 (-90217405743921) true).map Grid.toRows)
private def box5188_15_gram18_right : Option (Grid 12) := box5188_15_gram18_rightRows.map Grid.ofRows
private theorem box5188_15_gram18_right_eq : splitChild? row5188Orientation.signs box5188_15_gram18_run8 0 0 3 9 (-90217405743921) true = box5188_15_gram18_right := by decide +kernel

private def box5188_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram18_left.bind (run row5188Orientation.signs 6 0x729572939273752132977293))).map Grid.toRows)
private def box5188_15_gram19_run0 : Option (Grid 12) := box5188_15_gram19_run0Rows.map Grid.ofRows
private theorem box5188_15_gram19_run0_eq : (box5188_15_gram18_left.bind (run row5188Orientation.signs 6 0x729572939273752132977293)) = box5188_15_gram19_run0 := by decide +kernel

private theorem box5188_15_gram19_run : box5188_15_gram18_left.bind (run row5188Orientation.signs 6 0x729572939273752132977293) = box5188_15_gram19_run0 :=
  box5188_15_gram19_run0_eq

def box5188_15_gram19 : Tree 12 := .close 6 0x729572939273752132977293
private theorem box5188_15_gram19_checked : box5188_15_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram19_run (by decide +kernel)

private def box5188_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram18_right.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b36572935132756172614031652143214290539776934293906353925192963291329032))).map Grid.toRows)
private def box5188_15_gram20_run0 : Option (Grid 12) := box5188_15_gram20_run0Rows.map Grid.ofRows
private theorem box5188_15_gram20_run0_eq : (box5188_15_gram18_right.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b36572935132756172614031652143214290539776934293906353925192963291329032)) = box5188_15_gram20_run0 := by decide +kernel

private def box5188_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram20_run0.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b365729351327561726140316521432142905397))).map Grid.toRows)
private def box5188_15_gram20_run8 : Option (Grid 12) := box5188_15_gram20_run8Rows.map Grid.ofRows
private theorem box5188_15_gram20_run8_eq : (box5188_15_gram20_run0.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b365729351327561726140316521432142905397)) = box5188_15_gram20_run8 := by decide +kernel

private def box5188_15_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram20_run8.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b3657293))).map Grid.toRows)
private def box5188_15_gram20_run16 : Option (Grid 12) := box5188_15_gram20_run16Rows.map Grid.ofRows
private theorem box5188_15_gram20_run16_eq : (box5188_15_gram20_run8.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b3657293)) = box5188_15_gram20_run16 := by decide +kernel

private def box5188_15_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram20_run16.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521))).map Grid.toRows)
private def box5188_15_gram20_run24 : Option (Grid 12) := box5188_15_gram20_run24Rows.map Grid.ofRows
private theorem box5188_15_gram20_run24_eq : (box5188_15_gram20_run16.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521)) = box5188_15_gram20_run24 := by decide +kernel

private def box5188_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram20_run24.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362))).map Grid.toRows)
private def box5188_15_gram20_run32 : Option (Grid 12) := box5188_15_gram20_run32Rows.map Grid.ofRows
private theorem box5188_15_gram20_run32_eq : (box5188_15_gram20_run24.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b4535492519291725362)) = box5188_15_gram20_run32 := by decide +kernel

private def box5188_15_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram20_run32.bind (run row5188Orientation.signs 1 0x91b6))).map Grid.toRows)
private def box5188_15_gram20_run40 : Option (Grid 12) := box5188_15_gram20_run40Rows.map Grid.ofRows
private theorem box5188_15_gram20_run40_eq : (box5188_15_gram20_run32.bind (run row5188Orientation.signs 1 0x91b6)) = box5188_15_gram20_run40 := by decide +kernel

private theorem box5188_15_gram20_run : box5188_15_gram18_right.bind (run row5188Orientation.signs 41 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b36572935132756172614031652143214290539776934293906353925192963291329032) = box5188_15_gram20_run40 :=
  run_from_eq row5188Orientation.signs 8 33 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b36572935132756172614031652143214290539776934293906353925192963291329032 box5188_15_gram20_run0_eq (run_from_eq row5188Orientation.signs 8 25 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b365729351327561726140316521432142905397 box5188_15_gram20_run8_eq (run_from_eq row5188Orientation.signs 8 17 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b3657293 box5188_15_gram20_run16_eq (run_from_eq row5188Orientation.signs 8 9 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521 box5188_15_gram20_run24_eq (run_from_eq row5188Orientation.signs 8 1 0x91b661b5b165b194b4535492519291725362 box5188_15_gram20_run32_eq (box5188_15_gram20_run40_eq)))))

def box5188_15_gram20 : Tree 12 := .close 41 0x91b661b5b165b194b4535492519291725362b1526152963291327132513242916521432142702130539732977295b36572935132756172614031652143214290539776934293906353925192963291329032
private theorem box5188_15_gram20_checked : box5188_15_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram20_run (by decide +kernel)

def box5188_15_gram18 : Tree 12 := .split 14 0x71435132403143214210516353925362962165217295429351929132 3 9 (-90217405743921) box5188_15_gram19 box5188_15_gram20
private theorem box5188_15_gram18_checked : box5188_15_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram18_run box5188_15_gram18_left_eq box5188_15_gram18_right_eq box5188_15_gram19_checked box5188_15_gram20_checked

def box5188_15_gram14 : Tree 12 := .split 12 0x512050626032326165216130512021635192506260327230 2 9 (51243314361844) box5188_15_gram15 box5188_15_gram18
private theorem box5188_15_gram14_checked : box5188_15_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram14_run box5188_15_gram14_left_eq box5188_15_gram14_right_eq box5188_15_gram15_checked box5188_15_gram18_checked

private def box5188_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram13_right.bind (run row5188Orientation.signs 8 0x53625062432142306132603240316521432142302130512032105192506261326032403165214321423021303210403143212130512042103210902172302130321042935192506260322130))).map Grid.toRows)
private def box5188_15_gram21_run0 : Option (Grid 12) := box5188_15_gram21_run0Rows.map Grid.ofRows
private theorem box5188_15_gram21_run0_eq : (box5188_15_gram13_right.bind (run row5188Orientation.signs 8 0x53625062432142306132603240316521432142302130512032105192506261326032403165214321423021303210403143212130512042103210902172302130321042935192506260322130)) = box5188_15_gram21_run0 := by decide +kernel

private def box5188_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram21_run0.bind (run row5188Orientation.signs 8 0x536250624321423061326032403165214321423021305120321051925062613260324031652143214230213032104031432121305120421032109021))).map Grid.toRows)
private def box5188_15_gram21_run8 : Option (Grid 12) := box5188_15_gram21_run8Rows.map Grid.ofRows
private theorem box5188_15_gram21_run8_eq : (box5188_15_gram21_run0.bind (run row5188Orientation.signs 8 0x536250624321423061326032403165214321423021305120321051925062613260324031652143214230213032104031432121305120421032109021)) = box5188_15_gram21_run8 := by decide +kernel

private def box5188_15_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram21_run8.bind (run row5188Orientation.signs 8 0x5362506243214230613260324031652143214230213051203210519250626132603240316521432142302130))).map Grid.toRows)
private def box5188_15_gram21_run16 : Option (Grid 12) := box5188_15_gram21_run16Rows.map Grid.ofRows
private theorem box5188_15_gram21_run16_eq : (box5188_15_gram21_run8.bind (run row5188Orientation.signs 8 0x5362506243214230613260324031652143214230213051203210519250626132603240316521432142302130)) = box5188_15_gram21_run16 := by decide +kernel

private def box5188_15_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram21_run16.bind (run row5188Orientation.signs 8 0x53625062432142306132603240316521432142302130512032105192))).map Grid.toRows)
private def box5188_15_gram21_run24 : Option (Grid 12) := box5188_15_gram21_run24Rows.map Grid.ofRows
private theorem box5188_15_gram21_run24_eq : (box5188_15_gram21_run16.bind (run row5188Orientation.signs 8 0x53625062432142306132603240316521432142302130512032105192)) = box5188_15_gram21_run24 := by decide +kernel

private def box5188_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram21_run24.bind (run row5188Orientation.signs 6 0x536250624321423061326032))).map Grid.toRows)
private def box5188_15_gram21_run32 : Option (Grid 12) := box5188_15_gram21_run32Rows.map Grid.ofRows
private theorem box5188_15_gram21_run32_eq : (box5188_15_gram21_run24.bind (run row5188Orientation.signs 6 0x536250624321423061326032)) = box5188_15_gram21_run32 := by decide +kernel

private theorem box5188_15_gram21_run : box5188_15_gram13_right.bind (run row5188Orientation.signs 38 0x53625062432142306132603240316521432142302130512032105192506261326032403165214321423021303210403143212130512042103210902172302130321042935192506260322130) = box5188_15_gram21_run32 :=
  run_from_eq row5188Orientation.signs 8 30 0x53625062432142306132603240316521432142302130512032105192506261326032403165214321423021303210403143212130512042103210902172302130321042935192506260322130 box5188_15_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 22 0x536250624321423061326032403165214321423021305120321051925062613260324031652143214230213032104031432121305120421032109021 box5188_15_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 14 0x5362506243214230613260324031652143214230213051203210519250626132603240316521432142302130 box5188_15_gram21_run16_eq (run_from_eq row5188Orientation.signs 8 6 0x53625062432142306132603240316521432142302130512032105192 box5188_15_gram21_run24_eq (box5188_15_gram21_run32_eq))))

private def box5188_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram21_run32 0 0 2 9 (51243314361844) false).map Grid.toRows)
private def box5188_15_gram21_left : Option (Grid 12) := box5188_15_gram21_leftRows.map Grid.ofRows
private theorem box5188_15_gram21_left_eq : splitChild? row5188Orientation.signs box5188_15_gram21_run32 0 0 2 9 (51243314361844) false = box5188_15_gram21_left := by decide +kernel

private def box5188_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram21_run32 0 0 2 9 (51243314361844) true).map Grid.toRows)
private def box5188_15_gram21_right : Option (Grid 12) := box5188_15_gram21_rightRows.map Grid.ofRows
private theorem box5188_15_gram21_right_eq : splitChild? row5188Orientation.signs box5188_15_gram21_run32 0 0 2 9 (51243314361844) true = box5188_15_gram21_right := by decide +kernel

private def box5188_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram21_left.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b265506265217540532054925192509291329032))).map Grid.toRows)
private def box5188_15_gram22_run0 : Option (Grid 12) := box5188_15_gram22_run0Rows.map Grid.ofRows
private theorem box5188_15_gram22_run0_eq : (box5188_15_gram21_left.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b265506265217540532054925192509291329032)) = box5188_15_gram22_run0 := by decide +kernel

private def box5188_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram22_run0.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b2655062))).map Grid.toRows)
private def box5188_15_gram22_run8 : Option (Grid 12) := box5188_15_gram22_run8Rows.map Grid.ofRows
private theorem box5188_15_gram22_run8_eq : (box5188_15_gram22_run0.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b2655062)) = box5188_15_gram22_run8 := by decide +kernel

private def box5188_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram22_run8.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453))).map Grid.toRows)
private def box5188_15_gram22_run16 : Option (Grid 12) := box5188_15_gram22_run16Rows.map Grid.ofRows
private theorem box5188_15_gram22_run16_eq : (box5188_15_gram22_run8.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453)) = box5188_15_gram22_run16 := by decide +kernel

private def box5188_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram22_run16.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453))).map Grid.toRows)
private def box5188_15_gram22_run24 : Option (Grid 12) := box5188_15_gram22_run24Rows.map Grid.ofRows
private theorem box5188_15_gram22_run24_eq : (box5188_15_gram22_run16.bind (run row5188Orientation.signs 8 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453)) = box5188_15_gram22_run24 := by decide +kernel

private def box5188_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram22_run24.bind (run row5188Orientation.signs 6 0x21b3219391b2b392b192b362))).map Grid.toRows)
private def box5188_15_gram22_run32 : Option (Grid 12) := box5188_15_gram22_run32Rows.map Grid.ofRows
private theorem box5188_15_gram22_run32_eq : (box5188_15_gram22_run24.bind (run row5188Orientation.signs 6 0x21b3219391b2b392b192b362)) = box5188_15_gram22_run32 := by decide +kernel

private theorem box5188_15_gram22_run : box5188_15_gram21_left.bind (run row5188Orientation.signs 38 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b265506265217540532054925192509291329032) = box5188_15_gram22_run32 :=
  run_from_eq row5188Orientation.signs 8 30 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b265506265217540532054925192509291329032 box5188_15_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 22 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b2655062 box5188_15_gram22_run8_eq (run_from_eq row5188Orientation.signs 8 14 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453 box5188_15_gram22_run16_eq (run_from_eq row5188Orientation.signs 8 6 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453 box5188_15_gram22_run24_eq (box5188_15_gram22_run32_eq))))

def box5188_15_gram22 : Tree 12 := .close 38 0x21b3219391b2b392b192b362b291b261b321b265b165b194b293b453b132b32153205397b365b194b293b453b1526521754051205397b365b265506265217540532054925192509291329032
private theorem box5188_15_gram22_checked : box5188_15_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram22_run (by decide +kernel)

private def box5188_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram21_right.bind (run row5188Orientation.signs 8 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b396429354925392519250929142963291329032))).map Grid.toRows)
private def box5188_15_gram23_run0 : Option (Grid 12) := box5188_15_gram23_run0Rows.map Grid.ofRows
private theorem box5188_15_gram23_run0_eq : (box5188_15_gram21_right.bind (run row5188Orientation.signs 8 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b396429354925392519250929142963291329032)) = box5188_15_gram23_run0 := by decide +kernel

private def box5188_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram23_run0.bind (run row5188Orientation.signs 8 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b3964293))).map Grid.toRows)
private def box5188_15_gram23_run8 : Option (Grid 12) := box5188_15_gram23_run8Rows.map Grid.ofRows
private theorem box5188_15_gram23_run8_eq : (box5188_15_gram23_run0.bind (run row5188Orientation.signs 8 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b3964293)) = box5188_15_gram23_run8 := by decide +kernel

private def box5188_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram23_run8.bind (run row5188Orientation.signs 8 0x6052503265b1b165b194b4539172b1527132513253977295b365))).map Grid.toRows)
private def box5188_15_gram23_run16 : Option (Grid 12) := box5188_15_gram23_run16Rows.map Grid.ofRows
private theorem box5188_15_gram23_run16_eq : (box5188_15_gram23_run8.bind (run row5188Orientation.signs 8 0x6052503265b1b165b194b4539172b1527132513253977295b365)) = box5188_15_gram23_run16 := by decide +kernel

private def box5188_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram23_run16.bind (run row5188Orientation.signs 5 0x6052503265b1b165b194))).map Grid.toRows)
private def box5188_15_gram23_run24 : Option (Grid 12) := box5188_15_gram23_run24Rows.map Grid.ofRows
private theorem box5188_15_gram23_run24_eq : (box5188_15_gram23_run16.bind (run row5188Orientation.signs 5 0x6052503265b1b165b194)) = box5188_15_gram23_run24 := by decide +kernel

private theorem box5188_15_gram23_run : box5188_15_gram21_right.bind (run row5188Orientation.signs 29 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b396429354925392519250929142963291329032) = box5188_15_gram23_run24 :=
  run_from_eq row5188Orientation.signs 8 21 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b396429354925392519250929142963291329032 box5188_15_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 13 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b3964293 box5188_15_gram23_run8_eq (run_from_eq row5188Orientation.signs 8 5 0x6052503265b1b165b194b4539172b1527132513253977295b365 box5188_15_gram23_run16_eq (box5188_15_gram23_run24_eq)))

def box5188_15_gram23 : Tree 12 := .close 29 0x6052503265b1b165b194b4539172b1527132513253977295b365b26572937543724365214321b396429354925392519250929142963291329032
private theorem box5188_15_gram23_checked : box5188_15_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram23_run (by decide +kernel)

def box5188_15_gram21 : Tree 12 := .split 38 0x53625062432142306132603240316521432142302130512032105192506261326032403165214321423021303210403143212130512042103210902172302130321042935192506260322130 2 9 (51243314361844) box5188_15_gram22 box5188_15_gram23
private theorem box5188_15_gram21_checked : box5188_15_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram21_run box5188_15_gram21_left_eq box5188_15_gram21_right_eq box5188_15_gram22_checked box5188_15_gram23_checked

def box5188_15_gram13 : Tree 12 := .split 1 0x5397 2 3 (88202709844687) box5188_15_gram14 box5188_15_gram21
private theorem box5188_15_gram13_checked : box5188_15_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram13_run box5188_15_gram13_left_eq box5188_15_gram13_right_eq box5188_15_gram14_checked box5188_15_gram21_checked

private theorem box5188_15_gram24_run : box5188_15_gram12_right.bind (run row5188Orientation.signs 0 0x0) = box5188_15_gram12_right :=
  run_from_zero row5188Orientation.signs 0 box5188_15_gram12_right

private def box5188_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram12_right 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5188_15_gram24_left : Option (Grid 12) := box5188_15_gram24_leftRows.map Grid.ofRows
private theorem box5188_15_gram24_left_eq : splitChild? row5188Orientation.signs box5188_15_gram12_right 0 0 2 3 (88202709844687) false = box5188_15_gram24_left := by decide +kernel

private def box5188_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram12_right 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5188_15_gram24_right : Option (Grid 12) := box5188_15_gram24_rightRows.map Grid.ofRows
private theorem box5188_15_gram24_right_eq : splitChild? row5188Orientation.signs box5188_15_gram12_right 0 0 2 3 (88202709844687) true = box5188_15_gram24_right := by decide +kernel

private def box5188_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram24_left.bind (run row5188Orientation.signs 8 0x506260323261652161305120b2655192506260323261652161305120216390635192506296329132603232612130))).map Grid.toRows)
private def box5188_15_gram25_run0 : Option (Grid 12) := box5188_15_gram25_run0Rows.map Grid.ofRows
private theorem box5188_15_gram25_run0_eq : (box5188_15_gram24_left.bind (run row5188Orientation.signs 8 0x506260323261652161305120b2655192506260323261652161305120216390635192506296329132603232612130)) = box5188_15_gram25_run0 := by decide +kernel

private def box5188_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram25_run0.bind (run row5188Orientation.signs 8 0x506260323261652161305120b26551925062603232616521613051202163))).map Grid.toRows)
private def box5188_15_gram25_run8 : Option (Grid 12) := box5188_15_gram25_run8Rows.map Grid.ofRows
private theorem box5188_15_gram25_run8_eq : (box5188_15_gram25_run0.bind (run row5188Orientation.signs 8 0x506260323261652161305120b26551925062603232616521613051202163)) = box5188_15_gram25_run8 := by decide +kernel

private def box5188_15_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram25_run8.bind (run row5188Orientation.signs 7 0x506260323261652161305120b265))).map Grid.toRows)
private def box5188_15_gram25_run16 : Option (Grid 12) := box5188_15_gram25_run16Rows.map Grid.ofRows
private theorem box5188_15_gram25_run16_eq : (box5188_15_gram25_run8.bind (run row5188Orientation.signs 7 0x506260323261652161305120b265)) = box5188_15_gram25_run16 := by decide +kernel

private theorem box5188_15_gram25_run : box5188_15_gram24_left.bind (run row5188Orientation.signs 23 0x506260323261652161305120b2655192506260323261652161305120216390635192506296329132603232612130) = box5188_15_gram25_run16 :=
  run_from_eq row5188Orientation.signs 8 15 0x506260323261652161305120b2655192506260323261652161305120216390635192506296329132603232612130 box5188_15_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 7 0x506260323261652161305120b26551925062603232616521613051202163 box5188_15_gram25_run8_eq (box5188_15_gram25_run16_eq))

private def box5188_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram25_run16 0 0 2 9 (51243314361844) false).map Grid.toRows)
private def box5188_15_gram25_left : Option (Grid 12) := box5188_15_gram25_leftRows.map Grid.ofRows
private theorem box5188_15_gram25_left_eq : splitChild? row5188Orientation.signs box5188_15_gram25_run16 0 0 2 9 (51243314361844) false = box5188_15_gram25_left := by decide +kernel

private def box5188_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram25_run16 0 0 2 9 (51243314361844) true).map Grid.toRows)
private def box5188_15_gram25_right : Option (Grid 12) := box5188_15_gram25_rightRows.map Grid.ofRows
private theorem box5188_15_gram25_right_eq : splitChild? row5188Orientation.signs box5188_15_gram25_run16 0 0 2 9 (51243314361844) true = box5188_15_gram25_right := by decide +kernel

private def box5188_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram25_left.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b15265215160b39653925192509291329032))).map Grid.toRows)
private def box5188_15_gram26_run0 : Option (Grid 12) := box5188_15_gram26_run0Rows.map Grid.ofRows
private theorem box5188_15_gram26_run0_eq : (box5188_15_gram25_left.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b15265215160b39653925192509291329032)) = box5188_15_gram26_run0 := by decide +kernel

private def box5188_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram26_run0.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b152))).map Grid.toRows)
private def box5188_15_gram26_run8 : Option (Grid 12) := box5188_15_gram26_run8Rows.map Grid.ofRows
private theorem box5188_15_gram26_run8_eq : (box5188_15_gram26_run0.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b152)) = box5188_15_gram26_run8 := by decide +kernel

private def box5188_15_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram26_run8.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b3655163))).map Grid.toRows)
private def box5188_15_gram26_run16 : Option (Grid 12) := box5188_15_gram26_run16Rows.map Grid.ofRows
private theorem box5188_15_gram26_run16_eq : (box5188_15_gram26_run8.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b3655163)) = box5188_15_gram26_run16 := by decide +kernel

private def box5188_15_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram26_run16.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163))).map Grid.toRows)
private def box5188_15_gram26_run24 : Option (Grid 12) := box5188_15_gram26_run24Rows.map Grid.ofRows
private theorem box5188_15_gram26_run24_eq : (box5188_15_gram26_run16.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163)) = box5188_15_gram26_run24 := by decide +kernel

private def box5188_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram26_run24.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062))).map Grid.toRows)
private def box5188_15_gram26_run32 : Option (Grid 12) := box5188_15_gram26_run32Rows.map Grid.ofRows
private theorem box5188_15_gram26_run32_eq : (box5188_15_gram26_run24.bind (run row5188Orientation.signs 8 0x605265b151b6b194b4515490b487b165b194b793516353625062)) = box5188_15_gram26_run32 := by decide +kernel

private def box5188_15_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram26_run32.bind (run row5188Orientation.signs 5 0x605265b151b6b194b451))).map Grid.toRows)
private def box5188_15_gram26_run40 : Option (Grid 12) := box5188_15_gram26_run40Rows.map Grid.ofRows
private theorem box5188_15_gram26_run40_eq : (box5188_15_gram26_run32.bind (run row5188Orientation.signs 5 0x605265b151b6b194b451)) = box5188_15_gram26_run40 := by decide +kernel

private theorem box5188_15_gram26_run : box5188_15_gram25_left.bind (run row5188Orientation.signs 45 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b15265215160b39653925192509291329032) = box5188_15_gram26_run40 :=
  run_from_eq row5188Orientation.signs 8 37 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b15265215160b39653925192509291329032 box5188_15_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 29 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b152 box5188_15_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 21 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b3655163 box5188_15_gram26_run16_eq (run_from_eq row5188Orientation.signs 8 13 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163 box5188_15_gram26_run24_eq (run_from_eq row5188Orientation.signs 8 5 0x605265b151b6b194b4515490b487b165b194b793516353625062 box5188_15_gram26_run32_eq (box5188_15_gram26_run40_eq)))))

def box5188_15_gram26 : Tree 12 := .close 45 0x605265b151b6b194b4515490b487b165b194b793516353625062905240916521b487b396b365b7935163965353625062905265219620b36551635362506290526521516353625062b15265215160b39653925192509291329032
private theorem box5188_15_gram26_checked : box5188_15_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram26_run (by decide +kernel)

private def box5188_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram25_right.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b396429350629621652143214290429551925092963291329032))).map Grid.toRows)
private def box5188_15_gram27_run0 : Option (Grid 12) := box5188_15_gram27_run0Rows.map Grid.ofRows
private theorem box5188_15_gram27_run0_eq : (box5188_15_gram25_right.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b396429350629621652143214290429551925092963291329032)) = box5188_15_gram27_run0 := by decide +kernel

private def box5188_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram27_run0.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b3964293506296216521))).map Grid.toRows)
private def box5188_15_gram27_run8 : Option (Grid 12) := box5188_15_gram27_run8Rows.map Grid.ofRows
private theorem box5188_15_gram27_run8_eq : (box5188_15_gram27_run0.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b3964293506296216521)) = box5188_15_gram27_run8 := by decide +kernel

private def box5188_15_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram27_run8.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321))).map Grid.toRows)
private def box5188_15_gram27_run16 : Option (Grid 12) := box5188_15_gram27_run16Rows.map Grid.ofRows
private theorem box5188_15_gram27_run16_eq : (box5188_15_gram27_run8.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321)) = box5188_15_gram27_run16 := by decide +kernel

private def box5188_15_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram27_run16.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b36542935362))).map Grid.toRows)
private def box5188_15_gram27_run24 : Option (Grid 12) := box5188_15_gram27_run24Rows.map Grid.ofRows
private theorem box5188_15_gram27_run24_eq : (box5188_15_gram27_run16.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b79342935362652143215120b36542935362)) = box5188_15_gram27_run24 := by decide +kernel

private def box5188_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram27_run24.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b793))).map Grid.toRows)
private def box5188_15_gram27_run32 : Option (Grid 12) := box5188_15_gram27_run32Rows.map Grid.ofRows
private theorem box5188_15_gram27_run32_eq : (box5188_15_gram27_run24.bind (run row5188Orientation.signs 8 0x5492403143214293432142934321b487b365b265b793)) = box5188_15_gram27_run32 := by decide +kernel

private def box5188_15_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram27_run32.bind (run row5188Orientation.signs 3 0x549240314321))).map Grid.toRows)
private def box5188_15_gram27_run40 : Option (Grid 12) := box5188_15_gram27_run40Rows.map Grid.ofRows
private theorem box5188_15_gram27_run40_eq : (box5188_15_gram27_run32.bind (run row5188Orientation.signs 3 0x549240314321)) = box5188_15_gram27_run40 := by decide +kernel

private theorem box5188_15_gram27_run : box5188_15_gram25_right.bind (run row5188Orientation.signs 43 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b396429350629621652143214290429551925092963291329032) = box5188_15_gram27_run40 :=
  run_from_eq row5188Orientation.signs 8 35 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b396429350629621652143214290429551925092963291329032 box5188_15_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 27 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b3964293506296216521 box5188_15_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 19 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321 box5188_15_gram27_run16_eq (run_from_eq row5188Orientation.signs 8 11 0x5492403143214293432142934321b487b365b265b79342935362652143215120b36542935362 box5188_15_gram27_run24_eq (run_from_eq row5188Orientation.signs 8 3 0x5492403143214293432142934321b487b365b265b793 box5188_15_gram27_run32_eq (box5188_15_gram27_run40_eq)))))

private def box5188_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram27_run40 0 0 3 9 (-49990049883709) false).map Grid.toRows)
private def box5188_15_gram27_left : Option (Grid 12) := box5188_15_gram27_leftRows.map Grid.ofRows
private theorem box5188_15_gram27_left_eq : splitChild? row5188Orientation.signs box5188_15_gram27_run40 0 0 3 9 (-49990049883709) false = box5188_15_gram27_left := by decide +kernel

private def box5188_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram27_run40 0 0 3 9 (-49990049883709) true).map Grid.toRows)
private def box5188_15_gram27_right : Option (Grid 12) := box5188_15_gram27_rightRows.map Grid.ofRows
private theorem box5188_15_gram27_right_eq : splitChild? row5188Orientation.signs box5188_15_gram27_run40 0 0 3 9 (-49990049883709) true = box5188_15_gram27_right := by decide +kernel

private def box5188_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram27_left.bind (run row5188Orientation.signs 8 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b26165215397b487b195b194b793519291327540))).map Grid.toRows)
private def box5188_15_gram28_run0 : Option (Grid 12) := box5188_15_gram28_run0Rows.map Grid.ofRows
private theorem box5188_15_gram28_run0_eq : (box5188_15_gram27_left.bind (run row5188Orientation.signs 8 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b26165215397b487b195b194b793519291327540)) = box5188_15_gram28_run0 := by decide +kernel

private def box5188_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram28_run0.bind (run row5188Orientation.signs 8 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b2616521))).map Grid.toRows)
private def box5188_15_gram28_run8 : Option (Grid 12) := box5188_15_gram28_run8Rows.map Grid.ofRows
private theorem box5188_15_gram28_run8_eq : (box5188_15_gram28_run0.bind (run row5188Orientation.signs 8 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b2616521)) = box5188_15_gram28_run8 := by decide +kernel

private def box5188_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram28_run8.bind (run row5188Orientation.signs 8 0x6152513265b1539751b6b165b194b4535362b132b261b321))).map Grid.toRows)
private def box5188_15_gram28_run16 : Option (Grid 12) := box5188_15_gram28_run16Rows.map Grid.ofRows
private theorem box5188_15_gram28_run16_eq : (box5188_15_gram28_run8.bind (run row5188Orientation.signs 8 0x6152513265b1539751b6b165b194b4535362b132b261b321)) = box5188_15_gram28_run16 := by decide +kernel

private def box5188_15_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram28_run16.bind (run row5188Orientation.signs 4 0x6152513265b15397))).map Grid.toRows)
private def box5188_15_gram28_run24 : Option (Grid 12) := box5188_15_gram28_run24Rows.map Grid.ofRows
private theorem box5188_15_gram28_run24_eq : (box5188_15_gram28_run16.bind (run row5188Orientation.signs 4 0x6152513265b15397)) = box5188_15_gram28_run24 := by decide +kernel

private theorem box5188_15_gram28_run : box5188_15_gram27_left.bind (run row5188Orientation.signs 28 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b26165215397b487b195b194b793519291327540) = box5188_15_gram28_run24 :=
  run_from_eq row5188Orientation.signs 8 20 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b26165215397b487b195b194b793519291327540 box5188_15_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 12 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b2616521 box5188_15_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 4 0x6152513265b1539751b6b165b194b4535362b132b261b321 box5188_15_gram28_run16_eq (box5188_15_gram28_run24_eq)))

def box5188_15_gram28 : Tree 12 := .close 28 0x6152513265b1539751b6b165b194b4535362b132b261b3217540b365b1945493b1525132b26165215397b487b195b194b793519291327540
private theorem box5188_15_gram28_checked : box5188_15_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram28_run (by decide +kernel)

private def box5188_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram27_right.bind (run row5188Orientation.signs 8 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396b495b195b19451945493429353929132))).map Grid.toRows)
private def box5188_15_gram29_run0 : Option (Grid 12) := box5188_15_gram29_run0Rows.map Grid.ofRows
private theorem box5188_15_gram29_run0_eq : (box5188_15_gram27_right.bind (run row5188Orientation.signs 8 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396b495b195b19451945493429353929132)) = box5188_15_gram29_run0 := by decide +kernel

private def box5188_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram29_run0.bind (run row5188Orientation.signs 8 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396))).map Grid.toRows)
private def box5188_15_gram29_run8 : Option (Grid 12) := box5188_15_gram29_run8Rows.map Grid.ofRows
private theorem box5188_15_gram29_run8_eq : (box5188_15_gram29_run0.bind (run row5188Orientation.signs 8 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396)) = box5188_15_gram29_run8 := by decide +kernel

private def box5188_15_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram29_run8.bind (run row5188Orientation.signs 8 0xb165b1945194915491b251b2b192b162b261b451b2516521))).map Grid.toRows)
private def box5188_15_gram29_run16 : Option (Grid 12) := box5188_15_gram29_run16Rows.map Grid.ofRows
private theorem box5188_15_gram29_run16_eq : (box5188_15_gram29_run8.bind (run row5188Orientation.signs 8 0xb165b1945194915491b251b2b192b162b261b451b2516521)) = box5188_15_gram29_run16 := by decide +kernel

private def box5188_15_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram29_run16.bind (run row5188Orientation.signs 4 0xb165b19451949154))).map Grid.toRows)
private def box5188_15_gram29_run24 : Option (Grid 12) := box5188_15_gram29_run24Rows.map Grid.ofRows
private theorem box5188_15_gram29_run24_eq : (box5188_15_gram29_run16.bind (run row5188Orientation.signs 4 0xb165b19451949154)) = box5188_15_gram29_run24 := by decide +kernel

private theorem box5188_15_gram29_run : box5188_15_gram27_right.bind (run row5188Orientation.signs 28 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396b495b195b19451945493429353929132) = box5188_15_gram29_run24 :=
  run_from_eq row5188Orientation.signs 8 20 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396b495b195b19451945493429353929132 box5188_15_gram29_run0_eq (run_from_eq row5188Orientation.signs 8 12 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396 box5188_15_gram29_run8_eq (run_from_eq row5188Orientation.signs 8 4 0xb165b1945194915491b251b2b192b162b261b451b2516521 box5188_15_gram29_run16_eq (box5188_15_gram29_run24_eq)))

def box5188_15_gram29 : Tree 12 := .close 28 0xb165b1945194915491b251b2b192b162b261b451b251652151b6b165b1545493b13265214321b396b495b195b19451945493429353929132
private theorem box5188_15_gram29_checked : box5188_15_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram29_run (by decide +kernel)

def box5188_15_gram27 : Tree 12 := .split 43 0x5492403143214293432142934321b487b365b265b79342935362652143215120b3654293536250626521432151204293506265214321429343215120b396429350629621652143214290429551925092963291329032 3 9 (-49990049883709) box5188_15_gram28 box5188_15_gram29
private theorem box5188_15_gram27_checked : box5188_15_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram27_run box5188_15_gram27_left_eq box5188_15_gram27_right_eq box5188_15_gram28_checked box5188_15_gram29_checked

def box5188_15_gram25 : Tree 12 := .split 23 0x506260323261652161305120b2655192506260323261652161305120216390635192506296329132603232612130 2 9 (51243314361844) box5188_15_gram26 box5188_15_gram27
private theorem box5188_15_gram25_checked : box5188_15_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram25_run box5188_15_gram25_left_eq box5188_15_gram25_right_eq box5188_15_gram26_checked box5188_15_gram27_checked

private def box5188_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram24_right.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b36596329032603240316521432121305320512042103210519250925062913261329032403143212130421032109063603296212130321042932130))).map Grid.toRows)
private def box5188_15_gram30_run0 : Option (Grid 12) := box5188_15_gram30_run0Rows.map Grid.ofRows
private theorem box5188_15_gram30_run0_eq : (box5188_15_gram24_right.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b36596329032603240316521432121305320512042103210519250925062913261329032403143212130421032109063603296212130321042932130)) = box5188_15_gram30_run0 := by decide +kernel

private def box5188_15_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram30_run0.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b365963290326032403165214321213053205120421032105192509250629132613290324031432121304210))).map Grid.toRows)
private def box5188_15_gram30_run8 : Option (Grid 12) := box5188_15_gram30_run8Rows.map Grid.ofRows
private theorem box5188_15_gram30_run8_eq : (box5188_15_gram30_run0.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b365963290326032403165214321213053205120421032105192509250629132613290324031432121304210)) = box5188_15_gram30_run8 := by decide +kernel

private def box5188_15_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram30_run8.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b3659632903260324031652143212130532051204210321051925092))).map Grid.toRows)
private def box5188_15_gram30_run16 : Option (Grid 12) := box5188_15_gram30_run16Rows.map Grid.ofRows
private theorem box5188_15_gram30_run16_eq : (box5188_15_gram30_run8.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b3659632903260324031652143212130532051204210321051925092)) = box5188_15_gram30_run16 := by decide +kernel

private def box5188_15_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram30_run16.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b36596329032603240316521))).map Grid.toRows)
private def box5188_15_gram30_run24 : Option (Grid 12) := box5188_15_gram30_run24Rows.map Grid.ofRows
private theorem box5188_15_gram30_run24_eq : (box5188_15_gram30_run16.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b79350925062b396b36596329032603240316521)) = box5188_15_gram30_run24 := by decide +kernel

private def box5188_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram30_run24.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b7935092))).map Grid.toRows)
private def box5188_15_gram30_run32 : Option (Grid 12) := box5188_15_gram30_run32Rows.map Grid.ofRows
private theorem box5188_15_gram30_run32_eq : (box5188_15_gram30_run24.bind (run row5188Orientation.signs 8 0x65214321423053205120b487b7935092)) = box5188_15_gram30_run32 := by decide +kernel

private theorem box5188_15_gram30_run : box5188_15_gram24_right.bind (run row5188Orientation.signs 40 0x65214321423053205120b487b79350925062b396b36596329032603240316521432121305320512042103210519250925062913261329032403143212130421032109063603296212130321042932130) = box5188_15_gram30_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x65214321423053205120b487b79350925062b396b36596329032603240316521432121305320512042103210519250925062913261329032403143212130421032109063603296212130321042932130 box5188_15_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x65214321423053205120b487b79350925062b396b365963290326032403165214321213053205120421032105192509250629132613290324031432121304210 box5188_15_gram30_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x65214321423053205120b487b79350925062b396b3659632903260324031652143212130532051204210321051925092 box5188_15_gram30_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x65214321423053205120b487b79350925062b396b36596329032603240316521 box5188_15_gram30_run24_eq (box5188_15_gram30_run32_eq))))

private def box5188_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram30_run32 0 0 2 9 (51243314361844) false).map Grid.toRows)
private def box5188_15_gram30_left : Option (Grid 12) := box5188_15_gram30_leftRows.map Grid.ofRows
private theorem box5188_15_gram30_left_eq : splitChild? row5188Orientation.signs box5188_15_gram30_run32 0 0 2 9 (51243314361844) false = box5188_15_gram30_left := by decide +kernel

private def box5188_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram30_run32 0 0 2 9 (51243314361844) true).map Grid.toRows)
private def box5188_15_gram30_right : Option (Grid 12) := box5188_15_gram30_rightRows.map Grid.ofRows
private theorem box5188_15_gram30_right_eq : splitChild? row5188Orientation.signs box5188_15_gram30_run32 0 0 2 9 (51243314361844) true = box5188_15_gram30_right := by decide +kernel

private def box5188_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram30_left.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b365965342535392519250929052963291329032403143214230))).map Grid.toRows)
private def box5188_15_gram31_run0 : Option (Grid 12) := box5188_15_gram31_run0Rows.map Grid.ofRows
private theorem box5188_15_gram31_run0_eq : (box5188_15_gram30_left.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b365965342535392519250929052963291329032403143214230)) = box5188_15_gram31_run0 := by decide +kernel

private def box5188_15_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram31_run0.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b3659653425353925192))).map Grid.toRows)
private def box5188_15_gram31_run8 : Option (Grid 12) := box5188_15_gram31_run8Rows.map Grid.ofRows
private theorem box5188_15_gram31_run8_eq : (box5188_15_gram31_run0.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b3659653425353925192)) = box5188_15_gram31_run8 := by decide +kernel

private def box5188_15_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram31_run8.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320))).map Grid.toRows)
private def box5188_15_gram31_run16 : Option (Grid 12) := box5188_15_gram31_run16Rows.map Grid.ofRows
private theorem box5188_15_gram31_run16_eq : (box5188_15_gram31_run8.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320)) = box5188_15_gram31_run16 := by decide +kernel

private def box5188_15_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram31_run16.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b4539652))).map Grid.toRows)
private def box5188_15_gram31_run24 : Option (Grid 12) := box5188_15_gram31_run24Rows.map Grid.ofRows
private theorem box5188_15_gram31_run24_eq : (box5188_15_gram31_run16.bind (run row5188Orientation.signs 8 0x41b991b661b5b465b165b194549351639653b4539652)) = box5188_15_gram31_run24 := by decide +kernel

private def box5188_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram31_run24.bind (run row5188Orientation.signs 3 0x41b991b661b5))).map Grid.toRows)
private def box5188_15_gram31_run32 : Option (Grid 12) := box5188_15_gram31_run32Rows.map Grid.ofRows
private theorem box5188_15_gram31_run32_eq : (box5188_15_gram31_run24.bind (run row5188Orientation.signs 3 0x41b991b661b5)) = box5188_15_gram31_run32 := by decide +kernel

private theorem box5188_15_gram31_run : box5188_15_gram30_left.bind (run row5188Orientation.signs 35 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b365965342535392519250929052963291329032403143214230) = box5188_15_gram31_run32 :=
  run_from_eq row5188Orientation.signs 8 27 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b365965342535392519250929052963291329032403143214230 box5188_15_gram31_run0_eq (run_from_eq row5188Orientation.signs 8 19 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b3659653425353925192 box5188_15_gram31_run8_eq (run_from_eq row5188Orientation.signs 8 11 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320 box5188_15_gram31_run16_eq (run_from_eq row5188Orientation.signs 8 3 0x41b991b661b5b465b165b194549351639653b4539652 box5188_15_gram31_run24_eq (box5188_15_gram31_run32_eq))))

def box5188_15_gram31 : Tree 12 := .close 35 0x41b991b661b5b465b165b194549351639653b453965264526152913265214321549042909320532064b9b195b365965342535392519250929052963291329032403143214230
private theorem box5188_15_gram31_checked : box5188_15_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram31_run (by decide +kernel)

private def box5188_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram30_right.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321b3964295539251925092963291329032))).map Grid.toRows)
private def box5188_15_gram32_run0 : Option (Grid 12) := box5188_15_gram32_run0Rows.map Grid.ofRows
private theorem box5188_15_gram32_run0_eq : (box5188_15_gram30_right.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321b3964295539251925092963291329032)) = box5188_15_gram32_run0 := by decide +kernel

private def box5188_15_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram32_run0.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321))).map Grid.toRows)
private def box5188_15_gram32_run8 : Option (Grid 12) := box5188_15_gram32_run8Rows.map Grid.ofRows
private theorem box5188_15_gram32_run8_eq : (box5188_15_gram32_run0.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321)) = box5188_15_gram32_run8 := by decide +kernel

private def box5188_15_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram32_run8.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b2655493506264524031))).map Grid.toRows)
private def box5188_15_gram32_run16 : Option (Grid 12) := box5188_15_gram32_run16Rows.map Grid.ofRows
private theorem box5188_15_gram32_run16_eq : (box5188_15_gram32_run8.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b2655493506264524031)) = box5188_15_gram32_run16 := by decide +kernel

private def box5188_15_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram32_run16.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230))).map Grid.toRows)
private def box5188_15_gram32_run24 : Option (Grid 12) := box5188_15_gram32_run24Rows.map Grid.ofRows
private theorem box5188_15_gram32_run24_eq : (box5188_15_gram32_run16.bind (run row5188Orientation.signs 8 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230)) = box5188_15_gram32_run24 := by decide +kernel

private def box5188_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram32_run24.bind (run row5188Orientation.signs 6 0xb192b162b261b25151b6b165))).map Grid.toRows)
private def box5188_15_gram32_run32 : Option (Grid 12) := box5188_15_gram32_run32Rows.map Grid.ofRows
private theorem box5188_15_gram32_run32_eq : (box5188_15_gram32_run24.bind (run row5188Orientation.signs 6 0xb192b162b261b25151b6b165)) = box5188_15_gram32_run32 := by decide +kernel

private theorem box5188_15_gram32_run : box5188_15_gram30_right.bind (run row5188Orientation.signs 38 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321b3964295539251925092963291329032) = box5188_15_gram32_run32 :=
  run_from_eq row5188Orientation.signs 8 30 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321b3964295539251925092963291329032 box5188_15_gram32_run0_eq (run_from_eq row5188Orientation.signs 8 22 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321 box5188_15_gram32_run8_eq (run_from_eq row5188Orientation.signs 8 14 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b2655493506264524031 box5188_15_gram32_run16_eq (run_from_eq row5188Orientation.signs 8 6 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230 box5188_15_gram32_run24_eq (box5188_15_gram32_run32_eq))))

def box5188_15_gram32 : Tree 12 := .close 38 0xb192b162b261b25151b6b165b152b261b194b4655493b45343214230532064b9b495b265549350626452403165214321423053205492403196214321b3964295539251925092963291329032
private theorem box5188_15_gram32_checked : box5188_15_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram32_run (by decide +kernel)

def box5188_15_gram30 : Tree 12 := .split 40 0x65214321423053205120b487b79350925062b396b36596329032603240316521432121305320512042103210519250925062913261329032403143212130421032109063603296212130321042932130 2 9 (51243314361844) box5188_15_gram31 box5188_15_gram32
private theorem box5188_15_gram30_checked : box5188_15_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram30_run box5188_15_gram30_left_eq box5188_15_gram30_right_eq box5188_15_gram31_checked box5188_15_gram32_checked

def box5188_15_gram24 : Tree 12 := .split 0 0x0 2 3 (88202709844687) box5188_15_gram25 box5188_15_gram30
private theorem box5188_15_gram24_checked : box5188_15_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram24_run box5188_15_gram24_left_eq box5188_15_gram24_right_eq box5188_15_gram25_checked box5188_15_gram30_checked

def box5188_15_gram12 : Tree 12 := .split 0 0x0 3 9 (-70103727813815) box5188_15_gram13 box5188_15_gram24
theorem box5188_15_gram12_checked : box5188_15_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram12_run box5188_15_gram12_left_eq box5188_15_gram12_right_eq box5188_15_gram13_checked box5188_15_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
