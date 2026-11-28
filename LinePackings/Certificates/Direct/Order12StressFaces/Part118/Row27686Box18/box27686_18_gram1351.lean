module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1350_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_18_gram1351_run0 : Option (Grid 12) := box27686_18_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1351_run0_eq : (box27686_18_gram1350_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_18_gram1351_run0 := by decide +kernel

private theorem box27686_18_gram1351_run : box27686_18_gram1350_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_18_gram1351_run0 :=
  box27686_18_gram1351_run0_eq

private def box27686_18_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1351_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram1351_left : Option (Grid 12) := box27686_18_gram1351_leftRows.map Grid.ofRows
private theorem box27686_18_gram1351_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1351_run0 0 0 3 7 (76300079227523) false = box27686_18_gram1351_left := by decide +kernel

private def box27686_18_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1351_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram1351_right : Option (Grid 12) := box27686_18_gram1351_rightRows.map Grid.ofRows
private theorem box27686_18_gram1351_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1351_run0 0 0 3 7 (76300079227523) true = box27686_18_gram1351_right := by decide +kernel

private def box27686_18_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1351_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_18_gram1352_run0 : Option (Grid 12) := box27686_18_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1352_run0_eq : (box27686_18_gram1351_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_18_gram1352_run0 := by decide +kernel

private theorem box27686_18_gram1352_run : box27686_18_gram1351_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_18_gram1352_run0 :=
  box27686_18_gram1352_run0_eq

private def box27686_18_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1352_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1352_left : Option (Grid 12) := box27686_18_gram1352_leftRows.map Grid.ofRows
private theorem box27686_18_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1352_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1352_left := by decide +kernel

private def box27686_18_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1352_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1352_right : Option (Grid 12) := box27686_18_gram1352_rightRows.map Grid.ofRows
private theorem box27686_18_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1352_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1352_right := by decide +kernel

private def box27686_18_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1352_left.bind (run row27686Orientation.signs 25 0x87418193984084a08493807398a0a940984084a787a38493a983a07380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1353_run0 : Option (Grid 12) := box27686_18_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1353_run0_eq : (box27686_18_gram1352_left.bind (run row27686Orientation.signs 25 0x87418193984084a08493807398a0a940984084a787a38493a983a07380739871a3414031974087a39143a471a37143717031)) = box27686_18_gram1353_run0 := by decide +kernel

private theorem box27686_18_gram1353_run : box27686_18_gram1352_left.bind (run row27686Orientation.signs 25 0x87418193984084a08493807398a0a940984084a787a38493a983a07380739871a3414031974087a39143a471a37143717031) = box27686_18_gram1353_run0 :=
  box27686_18_gram1353_run0_eq

private def box27686_18_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1353_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1353_left : Option (Grid 12) := box27686_18_gram1353_leftRows.map Grid.ofRows
private theorem box27686_18_gram1353_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1353_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1353_left := by decide +kernel

private def box27686_18_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1353_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1353_right : Option (Grid 12) := box27686_18_gram1353_rightRows.map Grid.ofRows
private theorem box27686_18_gram1353_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1353_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1353_right := by decide +kernel

private def box27686_18_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1353_left.bind (run row27686Orientation.signs 8 0xa0949074a983978387a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1354_run0 : Option (Grid 12) := box27686_18_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1354_run0_eq : (box27686_18_gram1353_left.bind (run row27686Orientation.signs 8 0xa0949074a983978387a1a471a051a341)) = box27686_18_gram1354_run0 := by decide +kernel

private theorem box27686_18_gram1354_run : box27686_18_gram1353_left.bind (run row27686Orientation.signs 8 0xa0949074a983978387a1a471a051a341) = box27686_18_gram1354_run0 :=
  box27686_18_gram1354_run0_eq

def box27686_18_gram1354 : Tree 12 := .close 8 0xa0949074a983978387a1a471a051a341
private theorem box27686_18_gram1354_checked : box27686_18_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1353_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1354_run (by decide +kernel)

private def box27686_18_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1353_right.bind (run row27686Orientation.signs 19 0x93a8a398a983a34198a0a490a980a94090a880a4a084807387a1a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_18_gram1355_run0 : Option (Grid 12) := box27686_18_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1355_run0_eq : (box27686_18_gram1353_right.bind (run row27686Orientation.signs 19 0x93a8a398a983a34198a0a490a980a94090a880a4a084807387a1a94087a3a073a471a051a341)) = box27686_18_gram1355_run0 := by decide +kernel

private theorem box27686_18_gram1355_run : box27686_18_gram1353_right.bind (run row27686Orientation.signs 19 0x93a8a398a983a34198a0a490a980a94090a880a4a084807387a1a94087a3a073a471a051a341) = box27686_18_gram1355_run0 :=
  box27686_18_gram1355_run0_eq

def box27686_18_gram1355 : Tree 12 := .close 19 0x93a8a398a983a34198a0a490a980a94090a880a4a084807387a1a94087a3a073a471a051a341
private theorem box27686_18_gram1355_checked : box27686_18_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1353_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1355_run (by decide +kernel)

def box27686_18_gram1353 : Tree 12 := .split 25 0x87418193984084a08493807398a0a940984084a787a38493a983a07380739871a3414031974087a39143a471a37143717031 1 10 (126806222895172) box27686_18_gram1354 box27686_18_gram1355
private theorem box27686_18_gram1353_checked : box27686_18_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1352_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1353_run box27686_18_gram1353_left_eq box27686_18_gram1353_right_eq box27686_18_gram1354_checked box27686_18_gram1355_checked

private def box27686_18_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1352_right.bind (run row27686Orientation.signs 21 0x81939840849398a084a0a9409840974084308493217380734031327087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1356_run0 : Option (Grid 12) := box27686_18_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1356_run0_eq : (box27686_18_gram1352_right.bind (run row27686Orientation.signs 21 0x81939840849398a084a0a9409840974084308493217380734031327087a3a0739143a471a37143717031)) = box27686_18_gram1356_run0 := by decide +kernel

private theorem box27686_18_gram1356_run : box27686_18_gram1352_right.bind (run row27686Orientation.signs 21 0x81939840849398a084a0a9409840974084308493217380734031327087a3a0739143a471a37143717031) = box27686_18_gram1356_run0 :=
  box27686_18_gram1356_run0_eq

private def box27686_18_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1356_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1356_left : Option (Grid 12) := box27686_18_gram1356_leftRows.map Grid.ofRows
private theorem box27686_18_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1356_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1356_left := by decide +kernel

private def box27686_18_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1356_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1356_right : Option (Grid 12) := box27686_18_gram1356_rightRows.map Grid.ofRows
private theorem box27686_18_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1356_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1356_right := by decide +kernel

private def box27686_18_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1356_left.bind (run row27686Orientation.signs 14 0x7193978387a1917481939783917387a18741917481939783987387a1))).map Grid.toRows)
private def box27686_18_gram1357_run0 : Option (Grid 12) := box27686_18_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1357_run0_eq : (box27686_18_gram1356_left.bind (run row27686Orientation.signs 14 0x7193978387a1917481939783917387a18741917481939783987387a1)) = box27686_18_gram1357_run0 := by decide +kernel

private theorem box27686_18_gram1357_run : box27686_18_gram1356_left.bind (run row27686Orientation.signs 14 0x7193978387a1917481939783917387a18741917481939783987387a1) = box27686_18_gram1357_run0 :=
  box27686_18_gram1357_run0_eq

def box27686_18_gram1357 : Tree 12 := .close 14 0x7193978387a1917481939783917387a18741917481939783987387a1
private theorem box27686_18_gram1357_checked : box27686_18_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1356_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1357_run (by decide +kernel)

private def box27686_18_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1356_right.bind (run row27686Orientation.signs 32 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a09174819397839173807387a181939783917387a181939783917387a181939783a2735273917387a18193978387a1a05150319840819398738471537187a375a1a471a341))).map Grid.toRows)
private def box27686_18_gram1358_run0 : Option (Grid 12) := box27686_18_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1358_run0_eq : (box27686_18_gram1356_right.bind (run row27686Orientation.signs 32 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a09174819397839173807387a181939783917387a181939783917387a181939783a2735273917387a18193978387a1a05150319840819398738471537187a375a1a471a341)) = box27686_18_gram1358_run0 := by decide +kernel

private def box27686_18_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1358_run0.bind (run row27686Orientation.signs 32 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a091748193))).map Grid.toRows)
private def box27686_18_gram1358_run32 : Option (Grid 12) := box27686_18_gram1358_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1358_run32_eq : (box27686_18_gram1358_run0.bind (run row27686Orientation.signs 32 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a091748193)) = box27686_18_gram1358_run32 := by decide +kernel

private def box27686_18_gram1358_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1358_run32.bind (run row27686Orientation.signs 27 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783))).map Grid.toRows)
private def box27686_18_gram1358_run64 : Option (Grid 12) := box27686_18_gram1358_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1358_run64_eq : (box27686_18_gram1358_run32.bind (run row27686Orientation.signs 27 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783)) = box27686_18_gram1358_run64 := by decide +kernel

private theorem box27686_18_gram1358_run : box27686_18_gram1356_right.bind (run row27686Orientation.signs 91 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a09174819397839173807387a181939783917387a181939783917387a181939783a2735273917387a18193978387a1a05150319840819398738471537187a375a1a471a341) = box27686_18_gram1358_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a09174819397839173807387a181939783917387a181939783917387a181939783a2735273917387a18193978387a1a05150319840819398738471537187a375a1a471a341 box27686_18_gram1358_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a091748193 box27686_18_gram1358_run32_eq (box27686_18_gram1358_run64_eq))

private def box27686_18_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1358_run64 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1358_left : Option (Grid 12) := box27686_18_gram1358_leftRows.map Grid.ofRows
private theorem box27686_18_gram1358_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1358_run64 0 0 3 7 (70345649908121) false = box27686_18_gram1358_left := by decide +kernel

private def box27686_18_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1358_run64 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1358_right : Option (Grid 12) := box27686_18_gram1358_rightRows.map Grid.ofRows
private theorem box27686_18_gram1358_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1358_run64 0 0 3 7 (70345649908121) true = box27686_18_gram1358_right := by decide +kernel

private def box27686_18_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1358_left.bind (run row27686Orientation.signs 3 0x52b6b281b571))).map Grid.toRows)
private def box27686_18_gram1359_run0 : Option (Grid 12) := box27686_18_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1359_run0_eq : (box27686_18_gram1358_left.bind (run row27686Orientation.signs 3 0x52b6b281b571)) = box27686_18_gram1359_run0 := by decide +kernel

private theorem box27686_18_gram1359_run : box27686_18_gram1358_left.bind (run row27686Orientation.signs 3 0x52b6b281b571) = box27686_18_gram1359_run0 :=
  box27686_18_gram1359_run0_eq

def box27686_18_gram1359 : Tree 12 := .close 3 0x52b6b281b571
private theorem box27686_18_gram1359_checked : box27686_18_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1358_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1359_run (by decide +kernel)

private def box27686_18_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1358_right.bind (run row27686Orientation.signs 15 0x97b5b79597839573b753b56287a1b781b281b57195715371874197318490))).map Grid.toRows)
private def box27686_18_gram1360_run0 : Option (Grid 12) := box27686_18_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1360_run0_eq : (box27686_18_gram1358_right.bind (run row27686Orientation.signs 15 0x97b5b79597839573b753b56287a1b781b281b57195715371874197318490)) = box27686_18_gram1360_run0 := by decide +kernel

private theorem box27686_18_gram1360_run : box27686_18_gram1358_right.bind (run row27686Orientation.signs 15 0x97b5b79597839573b753b56287a1b781b281b57195715371874197318490) = box27686_18_gram1360_run0 :=
  box27686_18_gram1360_run0_eq

def box27686_18_gram1360 : Tree 12 := .close 15 0x97b5b79597839573b753b56287a1b781b281b57195715371874197318490
private theorem box27686_18_gram1360_checked : box27686_18_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1358_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1360_run (by decide +kernel)

def box27686_18_gram1358 : Tree 12 := .split 91 0xb7a8b2a8b398b19882a7b265b184917481939783b57382739173807387a1ba81b781874190319840b398b19884a79174b79381939783b1839173807387a1874190319840b3989174819397839173807387a18741903184a098409174819397839173807387a1917481939783917387a184a09174819397839173807387a181939783917387a181939783917387a181939783a2735273917387a18193978387a1a05150319840819398738471537187a375a1a471a341 3 7 (70345649908121) box27686_18_gram1359 box27686_18_gram1360
private theorem box27686_18_gram1358_checked : box27686_18_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1356_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1358_run box27686_18_gram1358_left_eq box27686_18_gram1358_right_eq box27686_18_gram1359_checked box27686_18_gram1360_checked

def box27686_18_gram1356 : Tree 12 := .split 21 0x81939840849398a084a0a9409840974084308493217380734031327087a3a0739143a471a37143717031 1 10 (126806222895172) box27686_18_gram1357 box27686_18_gram1358
private theorem box27686_18_gram1356_checked : box27686_18_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1352_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1356_run box27686_18_gram1356_left_eq box27686_18_gram1356_right_eq box27686_18_gram1357_checked box27686_18_gram1358_checked

def box27686_18_gram1352 : Tree 12 := .split 2 0x40314371 1 7 (-80811193547058) box27686_18_gram1353 box27686_18_gram1356
private theorem box27686_18_gram1352_checked : box27686_18_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1351_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1352_run box27686_18_gram1352_left_eq box27686_18_gram1352_right_eq box27686_18_gram1353_checked box27686_18_gram1356_checked

private def box27686_18_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1351_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_18_gram1361_run0 : Option (Grid 12) := box27686_18_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1361_run0_eq : (box27686_18_gram1351_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_18_gram1361_run0 := by decide +kernel

private theorem box27686_18_gram1361_run : box27686_18_gram1351_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_18_gram1361_run0 :=
  box27686_18_gram1361_run0_eq

private def box27686_18_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1361_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1361_left : Option (Grid 12) := box27686_18_gram1361_leftRows.map Grid.ofRows
private theorem box27686_18_gram1361_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1361_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1361_left := by decide +kernel

private def box27686_18_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1361_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1361_right : Option (Grid 12) := box27686_18_gram1361_rightRows.map Grid.ofRows
private theorem box27686_18_gram1361_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1361_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1361_right := by decide +kernel

private def box27686_18_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1361_left.bind (run row27686Orientation.signs 32 0x738587a485a475a48573874187a084a0a4908490a980984090a880a4a084807387a1403187a084a0a490a980a940a0848493819380739143435198a084a0a940984087a38493a073807354715431403184a7a375917375a1a471a37153714371873175317031))).map Grid.toRows)
private def box27686_18_gram1362_run0 : Option (Grid 12) := box27686_18_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1362_run0_eq : (box27686_18_gram1361_left.bind (run row27686Orientation.signs 32 0x738587a485a475a48573874187a084a0a4908490a980984090a880a4a084807387a1403187a084a0a490a980a940a0848493819380739143435198a084a0a940984087a38493a073807354715431403184a7a375917375a1a471a37153714371873175317031)) = box27686_18_gram1362_run0 := by decide +kernel

private def box27686_18_gram1362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1362_run0.bind (run row27686Orientation.signs 19 0x738587a485a475a48573874187a084a0a4908490a980984090a880a4a084807387a1403187a0))).map Grid.toRows)
private def box27686_18_gram1362_run32 : Option (Grid 12) := box27686_18_gram1362_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1362_run32_eq : (box27686_18_gram1362_run0.bind (run row27686Orientation.signs 19 0x738587a485a475a48573874187a084a0a4908490a980984090a880a4a084807387a1403187a0)) = box27686_18_gram1362_run32 := by decide +kernel

private theorem box27686_18_gram1362_run : box27686_18_gram1361_left.bind (run row27686Orientation.signs 51 0x738587a485a475a48573874187a084a0a4908490a980984090a880a4a084807387a1403187a084a0a490a980a940a0848493819380739143435198a084a0a940984087a38493a073807354715431403184a7a375917375a1a471a37153714371873175317031) = box27686_18_gram1362_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x738587a485a475a48573874187a084a0a4908490a980984090a880a4a084807387a1403187a084a0a490a980a940a0848493819380739143435198a084a0a940984087a38493a073807354715431403184a7a375917375a1a471a37153714371873175317031 box27686_18_gram1362_run0_eq (box27686_18_gram1362_run32_eq)

def box27686_18_gram1362 : Tree 12 := .close 51 0x738587a485a475a48573874187a084a0a4908490a980984090a880a4a084807387a1403187a084a0a490a980a940a0848493819380739143435198a084a0a940984087a38493a073807354715431403184a7a375917375a1a471a37153714371873175317031
private theorem box27686_18_gram1362_checked : box27686_18_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1361_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1362_run (by decide +kernel)

private def box27686_18_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1361_right.bind (run row27686Orientation.signs 22 0x81939840849384a0984084938073403184a0984084a787a38493a073807350739143a471a371637143717031))).map Grid.toRows)
private def box27686_18_gram1363_run0 : Option (Grid 12) := box27686_18_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1363_run0_eq : (box27686_18_gram1361_right.bind (run row27686Orientation.signs 22 0x81939840849384a0984084938073403184a0984084a787a38493a073807350739143a471a371637143717031)) = box27686_18_gram1363_run0 := by decide +kernel

private theorem box27686_18_gram1363_run : box27686_18_gram1361_right.bind (run row27686Orientation.signs 22 0x81939840849384a0984084938073403184a0984084a787a38493a073807350739143a471a371637143717031) = box27686_18_gram1363_run0 :=
  box27686_18_gram1363_run0_eq

private def box27686_18_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1363_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1363_left : Option (Grid 12) := box27686_18_gram1363_leftRows.map Grid.ofRows
private theorem box27686_18_gram1363_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1363_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1363_left := by decide +kernel

private def box27686_18_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1363_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1363_right : Option (Grid 12) := box27686_18_gram1363_rightRows.map Grid.ofRows
private theorem box27686_18_gram1363_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1363_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1363_right := by decide +kernel

private def box27686_18_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1363_left.bind (run row27686Orientation.signs 21 0x9174917397a191a0a980984090a884a7a084917497838073984387a1874184a0a94087a3a471a371a051))).map Grid.toRows)
private def box27686_18_gram1364_run0 : Option (Grid 12) := box27686_18_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1364_run0_eq : (box27686_18_gram1363_left.bind (run row27686Orientation.signs 21 0x9174917397a191a0a980984090a884a7a084917497838073984387a1874184a0a94087a3a471a371a051)) = box27686_18_gram1364_run0 := by decide +kernel

private theorem box27686_18_gram1364_run : box27686_18_gram1363_left.bind (run row27686Orientation.signs 21 0x9174917397a191a0a980984090a884a7a084917497838073984387a1874184a0a94087a3a471a371a051) = box27686_18_gram1364_run0 :=
  box27686_18_gram1364_run0_eq

def box27686_18_gram1364 : Tree 12 := .close 21 0x9174917397a191a0a980984090a884a7a084917497838073984387a1874184a0a94087a3a471a371a051
private theorem box27686_18_gram1364_checked : box27686_18_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1363_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1364_run (by decide +kernel)

private def box27686_18_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1363_right.bind (run row27686Orientation.signs 14 0x76536372984084a03270807353717051a67587a375a1a471a371a051))).map Grid.toRows)
private def box27686_18_gram1365_run0 : Option (Grid 12) := box27686_18_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1365_run0_eq : (box27686_18_gram1363_right.bind (run row27686Orientation.signs 14 0x76536372984084a03270807353717051a67587a375a1a471a371a051)) = box27686_18_gram1365_run0 := by decide +kernel

private theorem box27686_18_gram1365_run : box27686_18_gram1363_right.bind (run row27686Orientation.signs 14 0x76536372984084a03270807353717051a67587a375a1a471a371a051) = box27686_18_gram1365_run0 :=
  box27686_18_gram1365_run0_eq

private def box27686_18_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1365_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1365_left : Option (Grid 12) := box27686_18_gram1365_leftRows.map Grid.ofRows
private theorem box27686_18_gram1365_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1365_run0 0 0 3 7 (82254508546925) false = box27686_18_gram1365_left := by decide +kernel

private def box27686_18_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1365_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1365_right : Option (Grid 12) := box27686_18_gram1365_rightRows.map Grid.ofRows
private theorem box27686_18_gram1365_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1365_run0 0 0 3 7 (82254508546925) true = box27686_18_gram1365_right := by decide +kernel

private def box27686_18_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1365_left.bind (run row27686Orientation.signs 32 0x409898b696a59573957197319031a621862184a0a98086b982a761a5917498a396a39783a273827321738073a653635287a1a051874150313270a94084938193a983527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1366_run0 : Option (Grid 12) := box27686_18_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1366_run0_eq : (box27686_18_gram1365_left.bind (run row27686Orientation.signs 32 0x409898b696a59573957197319031a621862184a0a98086b982a761a5917498a396a39783a273827321738073a653635287a1a051874150313270a94084938193a983527391436372a3715371437170313270)) = box27686_18_gram1366_run0 := by decide +kernel

private def box27686_18_gram1366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1366_run0.bind (run row27686Orientation.signs 9 0x409898b696a59573957197319031a6218621))).map Grid.toRows)
private def box27686_18_gram1366_run32 : Option (Grid 12) := box27686_18_gram1366_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1366_run32_eq : (box27686_18_gram1366_run0.bind (run row27686Orientation.signs 9 0x409898b696a59573957197319031a6218621)) = box27686_18_gram1366_run32 := by decide +kernel

private theorem box27686_18_gram1366_run : box27686_18_gram1365_left.bind (run row27686Orientation.signs 41 0x409898b696a59573957197319031a621862184a0a98086b982a761a5917498a396a39783a273827321738073a653635287a1a051874150313270a94084938193a983527391436372a3715371437170313270) = box27686_18_gram1366_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409898b696a59573957197319031a621862184a0a98086b982a761a5917498a396a39783a273827321738073a653635287a1a051874150313270a94084938193a983527391436372a3715371437170313270 box27686_18_gram1366_run0_eq (box27686_18_gram1366_run32_eq)

def box27686_18_gram1366 : Tree 12 := .close 41 0x409898b696a59573957197319031a621862184a0a98086b982a761a5917498a396a39783a273827321738073a653635287a1a051874150313270a94084938193a983527391436372a3715371437170313270
private theorem box27686_18_gram1366_checked : box27686_18_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1365_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1366_run (by decide +kernel)

private def box27686_18_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1365_right.bind (run row27686Orientation.signs 32 0x98b69675978387a195718621762182a09740213086b961a596a38193a983a273a6537653984391436352403184a03270a9405273a0738073a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_18_gram1367_run0 : Option (Grid 12) := box27686_18_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1367_run0_eq : (box27686_18_gram1365_right.bind (run row27686Orientation.signs 32 0x98b69675978387a195718621762182a09740213086b961a596a38193a983a273a6537653984391436352403184a03270a9405273a0738073a37163715371437132717051753170313270)) = box27686_18_gram1367_run0 := by decide +kernel

private def box27686_18_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1367_run0.bind (run row27686Orientation.signs 5 0x98b69675978387a19571))).map Grid.toRows)
private def box27686_18_gram1367_run32 : Option (Grid 12) := box27686_18_gram1367_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1367_run32_eq : (box27686_18_gram1367_run0.bind (run row27686Orientation.signs 5 0x98b69675978387a19571)) = box27686_18_gram1367_run32 := by decide +kernel

private theorem box27686_18_gram1367_run : box27686_18_gram1365_right.bind (run row27686Orientation.signs 37 0x98b69675978387a195718621762182a09740213086b961a596a38193a983a273a6537653984391436352403184a03270a9405273a0738073a37163715371437132717051753170313270) = box27686_18_gram1367_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69675978387a195718621762182a09740213086b961a596a38193a983a273a6537653984391436352403184a03270a9405273a0738073a37163715371437132717051753170313270 box27686_18_gram1367_run0_eq (box27686_18_gram1367_run32_eq)

def box27686_18_gram1367 : Tree 12 := .close 37 0x98b69675978387a195718621762182a09740213086b961a596a38193a983a273a6537653984391436352403184a03270a9405273a0738073a37163715371437132717051753170313270
private theorem box27686_18_gram1367_checked : box27686_18_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1365_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1367_run (by decide +kernel)

def box27686_18_gram1365 : Tree 12 := .split 14 0x76536372984084a03270807353717051a67587a375a1a471a371a051 3 7 (82254508546925) box27686_18_gram1366 box27686_18_gram1367
private theorem box27686_18_gram1365_checked : box27686_18_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1363_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1365_run box27686_18_gram1365_left_eq box27686_18_gram1365_right_eq box27686_18_gram1366_checked box27686_18_gram1367_checked

def box27686_18_gram1363 : Tree 12 := .split 22 0x81939840849384a0984084938073403184a0984084a787a38493a073807350739143a471a371637143717031 1 10 (126806222895172) box27686_18_gram1364 box27686_18_gram1365
private theorem box27686_18_gram1363_checked : box27686_18_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1361_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1363_run box27686_18_gram1363_left_eq box27686_18_gram1363_right_eq box27686_18_gram1364_checked box27686_18_gram1365_checked

def box27686_18_gram1361 : Tree 12 := .split 2 0x32717531 1 7 (-80811193547058) box27686_18_gram1362 box27686_18_gram1363
private theorem box27686_18_gram1361_checked : box27686_18_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1351_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1361_run box27686_18_gram1361_left_eq box27686_18_gram1361_right_eq box27686_18_gram1362_checked box27686_18_gram1363_checked

def box27686_18_gram1351 : Tree 12 := .split 3 0xa051507375a1 3 7 (76300079227523) box27686_18_gram1352 box27686_18_gram1361
theorem box27686_18_gram1351_checked : box27686_18_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1350_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1351_run box27686_18_gram1351_left_eq box27686_18_gram1351_right_eq box27686_18_gram1352_checked box27686_18_gram1361_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
