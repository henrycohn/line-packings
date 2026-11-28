module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram385_left.bind (run row12112Orientation.signs 4 0x6130867365326032))).map Grid.toRows)
private def box12112_29_gram386_run0 : Option (Grid 12) := box12112_29_gram386_run0Rows.map Grid.ofRows
private theorem box12112_29_gram386_run0_eq : (box12112_29_gram385_left.bind (run row12112Orientation.signs 4 0x6130867365326032)) = box12112_29_gram386_run0 := by decide +kernel

private theorem box12112_29_gram386_run : box12112_29_gram385_left.bind (run row12112Orientation.signs 4 0x6130867365326032) = box12112_29_gram386_run0 :=
  box12112_29_gram386_run0_eq

private def box12112_29_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram386_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram386_left : Option (Grid 12) := box12112_29_gram386_leftRows.map Grid.ofRows
private theorem box12112_29_gram386_left_eq : splitChild? row12112Orientation.signs box12112_29_gram386_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram386_left := by decide +kernel

private def box12112_29_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram386_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram386_right : Option (Grid 12) := box12112_29_gram386_rightRows.map Grid.ofRows
private theorem box12112_29_gram386_right_eq : splitChild? row12112Orientation.signs box12112_29_gram386_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram386_right := by decide +kernel

private theorem box12112_29_gram387_run : box12112_29_gram386_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram386_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram386_left

private def box12112_29_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram386_left 0 0 2 3 (45103512470625) false).map Grid.toRows)
private def box12112_29_gram387_left : Option (Grid 12) := box12112_29_gram387_leftRows.map Grid.ofRows
private theorem box12112_29_gram387_left_eq : splitChild? row12112Orientation.signs box12112_29_gram386_left 0 0 2 3 (45103512470625) false = box12112_29_gram387_left := by decide +kernel

private def box12112_29_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram386_left 0 0 2 3 (45103512470625) true).map Grid.toRows)
private def box12112_29_gram387_right : Option (Grid 12) := box12112_29_gram387_rightRows.map Grid.ofRows
private theorem box12112_29_gram387_right_eq : splitChild? row12112Orientation.signs box12112_29_gram386_left 0 0 2 3 (45103512470625) true = box12112_29_gram387_right := by decide +kernel

private def box12112_29_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram387_left.bind (run row12112Orientation.signs 6 0x438181328163863261322130))).map Grid.toRows)
private def box12112_29_gram388_run0 : Option (Grid 12) := box12112_29_gram388_run0Rows.map Grid.ofRows
private theorem box12112_29_gram388_run0_eq : (box12112_29_gram387_left.bind (run row12112Orientation.signs 6 0x438181328163863261322130)) = box12112_29_gram388_run0 := by decide +kernel

private theorem box12112_29_gram388_run : box12112_29_gram387_left.bind (run row12112Orientation.signs 6 0x438181328163863261322130) = box12112_29_gram388_run0 :=
  box12112_29_gram388_run0_eq

private def box12112_29_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram388_run0 0 0 3 6 (-60845617953395) false).map Grid.toRows)
private def box12112_29_gram388_left : Option (Grid 12) := box12112_29_gram388_leftRows.map Grid.ofRows
private theorem box12112_29_gram388_left_eq : splitChild? row12112Orientation.signs box12112_29_gram388_run0 0 0 3 6 (-60845617953395) false = box12112_29_gram388_left := by decide +kernel

private def box12112_29_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram388_run0 0 0 3 6 (-60845617953395) true).map Grid.toRows)
private def box12112_29_gram388_right : Option (Grid 12) := box12112_29_gram388_rightRows.map Grid.ofRows
private theorem box12112_29_gram388_right_eq : splitChild? row12112Orientation.signs box12112_29_gram388_run0 0 0 3 6 (-60845617953395) true = box12112_29_gram388_right := by decide +kernel

private def box12112_29_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram388_left.bind (run row12112Orientation.signs 7 0x4310403143104031653261326032))).map Grid.toRows)
private def box12112_29_gram389_run0 : Option (Grid 12) := box12112_29_gram389_run0Rows.map Grid.ofRows
private theorem box12112_29_gram389_run0_eq : (box12112_29_gram388_left.bind (run row12112Orientation.signs 7 0x4310403143104031653261326032)) = box12112_29_gram389_run0 := by decide +kernel

private theorem box12112_29_gram389_run : box12112_29_gram388_left.bind (run row12112Orientation.signs 7 0x4310403143104031653261326032) = box12112_29_gram389_run0 :=
  box12112_29_gram389_run0_eq

private def box12112_29_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram389_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram389_left : Option (Grid 12) := box12112_29_gram389_leftRows.map Grid.ofRows
private theorem box12112_29_gram389_left_eq : splitChild? row12112Orientation.signs box12112_29_gram389_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram389_left := by decide +kernel

private def box12112_29_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram389_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram389_right : Option (Grid 12) := box12112_29_gram389_rightRows.map Grid.ofRows
private theorem box12112_29_gram389_right_eq : splitChild? row12112Orientation.signs box12112_29_gram389_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram389_right := by decide +kernel

private def box12112_29_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram389_left.bind (run row12112Orientation.signs 9 0x829692859563958293629286658253828632))).map Grid.toRows)
private def box12112_29_gram390_run0 : Option (Grid 12) := box12112_29_gram390_run0Rows.map Grid.ofRows
private theorem box12112_29_gram390_run0_eq : (box12112_29_gram389_left.bind (run row12112Orientation.signs 9 0x829692859563958293629286658253828632)) = box12112_29_gram390_run0 := by decide +kernel

private theorem box12112_29_gram390_run : box12112_29_gram389_left.bind (run row12112Orientation.signs 9 0x829692859563958293629286658253828632) = box12112_29_gram390_run0 :=
  box12112_29_gram390_run0_eq

def box12112_29_gram390 : Tree 12 := .close 9 0x829692859563958293629286658253828632
private theorem box12112_29_gram390_checked : box12112_29_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram389_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram390_run (by decide +kernel)

private def box12112_29_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram389_right.bind (run row12112Orientation.signs 28 0x8164648384638163614343826481428184314321429661946431648040319285956384539582938291829362438192866582538286328132))).map Grid.toRows)
private def box12112_29_gram391_run0 : Option (Grid 12) := box12112_29_gram391_run0Rows.map Grid.ofRows
private theorem box12112_29_gram391_run0_eq : (box12112_29_gram389_right.bind (run row12112Orientation.signs 28 0x8164648384638163614343826481428184314321429661946431648040319285956384539582938291829362438192866582538286328132)) = box12112_29_gram391_run0 := by decide +kernel

private theorem box12112_29_gram391_run : box12112_29_gram389_right.bind (run row12112Orientation.signs 28 0x8164648384638163614343826481428184314321429661946431648040319285956384539582938291829362438192866582538286328132) = box12112_29_gram391_run0 :=
  box12112_29_gram391_run0_eq

def box12112_29_gram391 : Tree 12 := .close 28 0x8164648384638163614343826481428184314321429661946431648040319285956384539582938291829362438192866582538286328132
private theorem box12112_29_gram391_checked : box12112_29_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram391_run (by decide +kernel)

def box12112_29_gram389 : Tree 12 := .split 7 0x4310403143104031653261326032 2 8 (-108078129635757) box12112_29_gram390 box12112_29_gram391
private theorem box12112_29_gram389_checked : box12112_29_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram388_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram389_run box12112_29_gram389_left_eq box12112_29_gram389_right_eq box12112_29_gram390_checked box12112_29_gram391_checked

private def box12112_29_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram388_right.bind (run row12112Orientation.signs 15 0x431040314310926392839362403143109286b37676838632613260324031))).map Grid.toRows)
private def box12112_29_gram392_run0 : Option (Grid 12) := box12112_29_gram392_run0Rows.map Grid.ofRows
private theorem box12112_29_gram392_run0_eq : (box12112_29_gram388_right.bind (run row12112Orientation.signs 15 0x431040314310926392839362403143109286b37676838632613260324031)) = box12112_29_gram392_run0 := by decide +kernel

private theorem box12112_29_gram392_run : box12112_29_gram388_right.bind (run row12112Orientation.signs 15 0x431040314310926392839362403143109286b37676838632613260324031) = box12112_29_gram392_run0 :=
  box12112_29_gram392_run0_eq

private def box12112_29_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram392_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram392_left : Option (Grid 12) := box12112_29_gram392_leftRows.map Grid.ofRows
private theorem box12112_29_gram392_left_eq : splitChild? row12112Orientation.signs box12112_29_gram392_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram392_left := by decide +kernel

private def box12112_29_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram392_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram392_right : Option (Grid 12) := box12112_29_gram392_rightRows.map Grid.ofRows
private theorem box12112_29_gram392_right_eq : splitChild? row12112Orientation.signs box12112_29_gram392_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram392_right := by decide +kernel

private def box12112_29_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram392_left.bind (run row12112Orientation.signs 24 0x54964296b26364808453b372403143104031431040319563b2639582b37293626532438192867283b263538286328132))).map Grid.toRows)
private def box12112_29_gram393_run0 : Option (Grid 12) := box12112_29_gram393_run0Rows.map Grid.ofRows
private theorem box12112_29_gram393_run0_eq : (box12112_29_gram392_left.bind (run row12112Orientation.signs 24 0x54964296b26364808453b372403143104031431040319563b2639582b37293626532438192867283b263538286328132)) = box12112_29_gram393_run0 := by decide +kernel

private theorem box12112_29_gram393_run : box12112_29_gram392_left.bind (run row12112Orientation.signs 24 0x54964296b26364808453b372403143104031431040319563b2639582b37293626532438192867283b263538286328132) = box12112_29_gram393_run0 :=
  box12112_29_gram393_run0_eq

private def box12112_29_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram393_run0 0 0 2 3 (37215318567232) false).map Grid.toRows)
private def box12112_29_gram393_left : Option (Grid 12) := box12112_29_gram393_leftRows.map Grid.ofRows
private theorem box12112_29_gram393_left_eq : splitChild? row12112Orientation.signs box12112_29_gram393_run0 0 0 2 3 (37215318567232) false = box12112_29_gram393_left := by decide +kernel

private def box12112_29_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram393_run0 0 0 2 3 (37215318567232) true).map Grid.toRows)
private def box12112_29_gram393_right : Option (Grid 12) := box12112_29_gram393_rightRows.map Grid.ofRows
private theorem box12112_29_gram393_right_eq : splitChild? row12112Orientation.signs box12112_29_gram393_run0 0 0 2 3 (37215318567232) true = box12112_29_gram393_right := by decide +kernel

private def box12112_29_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram393_left.bind (run row12112Orientation.signs 25 0x42b34283846342634382b372b43242814361843142314321429692867283b26364535382b372863265328132613221304310))).map Grid.toRows)
private def box12112_29_gram394_run0 : Option (Grid 12) := box12112_29_gram394_run0Rows.map Grid.ofRows
private theorem box12112_29_gram394_run0_eq : (box12112_29_gram393_left.bind (run row12112Orientation.signs 25 0x42b34283846342634382b372b43242814361843142314321429692867283b26364535382b372863265328132613221304310)) = box12112_29_gram394_run0 := by decide +kernel

private theorem box12112_29_gram394_run : box12112_29_gram393_left.bind (run row12112Orientation.signs 25 0x42b34283846342634382b372b43242814361843142314321429692867283b26364535382b372863265328132613221304310) = box12112_29_gram394_run0 :=
  box12112_29_gram394_run0_eq

def box12112_29_gram394 : Tree 12 := .close 25 0x42b34283846342634382b372b43242814361843142314321429692867283b26364535382b372863265328132613221304310
private theorem box12112_29_gram394_checked : box12112_29_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram394_run (by decide +kernel)

private def box12112_29_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram393_right.bind (run row12112Orientation.signs 7 0x8462863284324281843143212130))).map Grid.toRows)
private def box12112_29_gram395_run0 : Option (Grid 12) := box12112_29_gram395_run0Rows.map Grid.ofRows
private theorem box12112_29_gram395_run0_eq : (box12112_29_gram393_right.bind (run row12112Orientation.signs 7 0x8462863284324281843143212130)) = box12112_29_gram395_run0 := by decide +kernel

private theorem box12112_29_gram395_run : box12112_29_gram393_right.bind (run row12112Orientation.signs 7 0x8462863284324281843143212130) = box12112_29_gram395_run0 :=
  box12112_29_gram395_run0_eq

def box12112_29_gram395 : Tree 12 := .close 7 0x8462863284324281843143212130
private theorem box12112_29_gram395_checked : box12112_29_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram395_run (by decide +kernel)

def box12112_29_gram393 : Tree 12 := .split 24 0x54964296b26364808453b372403143104031431040319563b2639582b37293626532438192867283b263538286328132 2 3 (37215318567232) box12112_29_gram394 box12112_29_gram395
private theorem box12112_29_gram393_checked : box12112_29_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram393_run box12112_29_gram393_left_eq box12112_29_gram393_right_eq box12112_29_gram394_checked box12112_29_gram395_checked

private def box12112_29_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram392_right.bind (run row12112Orientation.signs 32 0x21877296928621766184816476b37683648384636453864343b284314231431054bab3874296b873b863b563b26343b2b432648142818431403164804310b387b873b863b26342314031b3874296b873b863b372653243816480b276428576837283b2638453538286328132))).map Grid.toRows)
private def box12112_29_gram396_run0 : Option (Grid 12) := box12112_29_gram396_run0Rows.map Grid.ofRows
private theorem box12112_29_gram396_run0_eq : (box12112_29_gram392_right.bind (run row12112Orientation.signs 32 0x21877296928621766184816476b37683648384636453864343b284314231431054bab3874296b873b863b563b26343b2b432648142818431403164804310b387b873b863b26342314031b3874296b873b863b372653243816480b276428576837283b2638453538286328132)) = box12112_29_gram396_run0 := by decide +kernel

private def box12112_29_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram396_run0.bind (run row12112Orientation.signs 22 0x21877296928621766184816476b37683648384636453864343b284314231431054bab3874296b873b863b563))).map Grid.toRows)
private def box12112_29_gram396_run32 : Option (Grid 12) := box12112_29_gram396_run32Rows.map Grid.ofRows
private theorem box12112_29_gram396_run32_eq : (box12112_29_gram396_run0.bind (run row12112Orientation.signs 22 0x21877296928621766184816476b37683648384636453864343b284314231431054bab3874296b873b863b563)) = box12112_29_gram396_run32 := by decide +kernel

private theorem box12112_29_gram396_run : box12112_29_gram392_right.bind (run row12112Orientation.signs 54 0x21877296928621766184816476b37683648384636453864343b284314231431054bab3874296b873b863b563b26343b2b432648142818431403164804310b387b873b863b26342314031b3874296b873b863b372653243816480b276428576837283b2638453538286328132) = box12112_29_gram396_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x21877296928621766184816476b37683648384636453864343b284314231431054bab3874296b873b863b563b26343b2b432648142818431403164804310b387b873b863b26342314031b3874296b873b863b372653243816480b276428576837283b2638453538286328132 box12112_29_gram396_run0_eq (box12112_29_gram396_run32_eq)

def box12112_29_gram396 : Tree 12 := .close 54 0x21877296928621766184816476b37683648384636453864343b284314231431054bab3874296b873b863b563b26343b2b432648142818431403164804310b387b873b863b26342314031b3874296b873b863b372653243816480b276428576837283b2638453538286328132
private theorem box12112_29_gram396_checked : box12112_29_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram396_run (by decide +kernel)

def box12112_29_gram392 : Tree 12 := .split 15 0x431040314310926392839362403143109286b37676838632613260324031 2 8 (-108078129635757) box12112_29_gram393 box12112_29_gram396
private theorem box12112_29_gram392_checked : box12112_29_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram388_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram392_run box12112_29_gram392_left_eq box12112_29_gram392_right_eq box12112_29_gram393_checked box12112_29_gram396_checked

def box12112_29_gram388 : Tree 12 := .split 6 0x438181328163863261322130 3 6 (-60845617953395) box12112_29_gram389 box12112_29_gram392
private theorem box12112_29_gram388_checked : box12112_29_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram388_run box12112_29_gram388_left_eq box12112_29_gram388_right_eq box12112_29_gram389_checked box12112_29_gram392_checked

private def box12112_29_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram387_right.bind (run row12112Orientation.signs 9 0x927181527132513272835382516261322130))).map Grid.toRows)
private def box12112_29_gram397_run0 : Option (Grid 12) := box12112_29_gram397_run0Rows.map Grid.ofRows
private theorem box12112_29_gram397_run0_eq : (box12112_29_gram387_right.bind (run row12112Orientation.signs 9 0x927181527132513272835382516261322130)) = box12112_29_gram397_run0 := by decide +kernel

private theorem box12112_29_gram397_run : box12112_29_gram387_right.bind (run row12112Orientation.signs 9 0x927181527132513272835382516261322130) = box12112_29_gram397_run0 :=
  box12112_29_gram397_run0_eq

private def box12112_29_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram397_run0 0 0 3 6 (-60845617953395) false).map Grid.toRows)
private def box12112_29_gram397_left : Option (Grid 12) := box12112_29_gram397_leftRows.map Grid.ofRows
private theorem box12112_29_gram397_left_eq : splitChild? row12112Orientation.signs box12112_29_gram397_run0 0 0 3 6 (-60845617953395) false = box12112_29_gram397_left := by decide +kernel

private def box12112_29_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram397_run0 0 0 3 6 (-60845617953395) true).map Grid.toRows)
private def box12112_29_gram397_right : Option (Grid 12) := box12112_29_gram397_rightRows.map Grid.ofRows
private theorem box12112_29_gram397_right_eq : splitChild? row12112Orientation.signs box12112_29_gram397_run0 0 0 3 6 (-60845617953395) true = box12112_29_gram397_right := by decide +kernel

private def box12112_29_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram397_left.bind (run row12112Orientation.signs 5 0x92839362928686326532))).map Grid.toRows)
private def box12112_29_gram398_run0 : Option (Grid 12) := box12112_29_gram398_run0Rows.map Grid.ofRows
private theorem box12112_29_gram398_run0_eq : (box12112_29_gram397_left.bind (run row12112Orientation.signs 5 0x92839362928686326532)) = box12112_29_gram398_run0 := by decide +kernel

private theorem box12112_29_gram398_run : box12112_29_gram397_left.bind (run row12112Orientation.signs 5 0x92839362928686326532) = box12112_29_gram398_run0 :=
  box12112_29_gram398_run0_eq

private def box12112_29_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram398_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram398_left : Option (Grid 12) := box12112_29_gram398_leftRows.map Grid.ofRows
private theorem box12112_29_gram398_left_eq : splitChild? row12112Orientation.signs box12112_29_gram398_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram398_left := by decide +kernel

private def box12112_29_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram398_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram398_right : Option (Grid 12) := box12112_29_gram398_rightRows.map Grid.ofRows
private theorem box12112_29_gram398_right_eq : splitChild? row12112Orientation.signs box12112_29_gram398_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram398_right := by decide +kernel

private def box12112_29_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram398_left.bind (run row12112Orientation.signs 15 0x659395639582956293629271729692867683928372835382918286328132))).map Grid.toRows)
private def box12112_29_gram399_run0 : Option (Grid 12) := box12112_29_gram399_run0Rows.map Grid.ofRows
private theorem box12112_29_gram399_run0_eq : (box12112_29_gram398_left.bind (run row12112Orientation.signs 15 0x659395639582956293629271729692867683928372835382918286328132)) = box12112_29_gram399_run0 := by decide +kernel

private theorem box12112_29_gram399_run : box12112_29_gram398_left.bind (run row12112Orientation.signs 15 0x659395639582956293629271729692867683928372835382918286328132) = box12112_29_gram399_run0 :=
  box12112_29_gram399_run0_eq

def box12112_29_gram399 : Tree 12 := .close 15 0x659395639582956293629271729692867683928372835382918286328132
private theorem box12112_29_gram399_checked : box12112_29_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram399_run (by decide +kernel)

private def box12112_29_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram398_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632))).map Grid.toRows)
private def box12112_29_gram400_run0 : Option (Grid 12) := box12112_29_gram400_run0Rows.map Grid.ofRows
private theorem box12112_29_gram400_run0_eq : (box12112_29_gram398_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632)) = box12112_29_gram400_run0 := by decide +kernel

private theorem box12112_29_gram400_run : box12112_29_gram398_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632) = box12112_29_gram400_run0 :=
  box12112_29_gram400_run0_eq

def box12112_29_gram400 : Tree 12 := .close 10 0x9286927692857683728395639582658253828632
private theorem box12112_29_gram400_checked : box12112_29_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram400_run (by decide +kernel)

def box12112_29_gram398 : Tree 12 := .split 5 0x92839362928686326532 2 8 (-108078129635757) box12112_29_gram399 box12112_29_gram400
private theorem box12112_29_gram398_checked : box12112_29_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram398_run box12112_29_gram398_left_eq box12112_29_gram398_right_eq box12112_29_gram399_checked box12112_29_gram400_checked

private def box12112_29_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram397_right.bind (run row12112Orientation.signs 2 0x93626532))).map Grid.toRows)
private def box12112_29_gram401_run0 : Option (Grid 12) := box12112_29_gram401_run0Rows.map Grid.ofRows
private theorem box12112_29_gram401_run0_eq : (box12112_29_gram397_right.bind (run row12112Orientation.signs 2 0x93626532)) = box12112_29_gram401_run0 := by decide +kernel

private theorem box12112_29_gram401_run : box12112_29_gram397_right.bind (run row12112Orientation.signs 2 0x93626532) = box12112_29_gram401_run0 :=
  box12112_29_gram401_run0_eq

private def box12112_29_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram401_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram401_left : Option (Grid 12) := box12112_29_gram401_leftRows.map Grid.ofRows
private theorem box12112_29_gram401_left_eq : splitChild? row12112Orientation.signs box12112_29_gram401_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram401_left := by decide +kernel

private def box12112_29_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram401_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram401_right : Option (Grid 12) := box12112_29_gram401_rightRows.map Grid.ofRows
private theorem box12112_29_gram401_right_eq : splitChild? row12112Orientation.signs box12112_29_gram401_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram401_right := by decide +kernel

private def box12112_29_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram401_left.bind (run row12112Orientation.signs 18 0x829692859563958292639271936595829182713292719286728365825382918286328132))).map Grid.toRows)
private def box12112_29_gram402_run0 : Option (Grid 12) := box12112_29_gram402_run0Rows.map Grid.ofRows
private theorem box12112_29_gram402_run0_eq : (box12112_29_gram401_left.bind (run row12112Orientation.signs 18 0x829692859563958292639271936595829182713292719286728365825382918286328132)) = box12112_29_gram402_run0 := by decide +kernel

private theorem box12112_29_gram402_run : box12112_29_gram401_left.bind (run row12112Orientation.signs 18 0x829692859563958292639271936595829182713292719286728365825382918286328132) = box12112_29_gram402_run0 :=
  box12112_29_gram402_run0_eq

def box12112_29_gram402 : Tree 12 := .close 18 0x829692859563958292639271936595829182713292719286728365825382918286328132
private theorem box12112_29_gram402_checked : box12112_29_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram401_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram402_run (by decide +kernel)

private def box12112_29_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram401_right.bind (run row12112Orientation.signs 5 0x95829286928365828632))).map Grid.toRows)
private def box12112_29_gram403_run0 : Option (Grid 12) := box12112_29_gram403_run0Rows.map Grid.ofRows
private theorem box12112_29_gram403_run0_eq : (box12112_29_gram401_right.bind (run row12112Orientation.signs 5 0x95829286928365828632)) = box12112_29_gram403_run0 := by decide +kernel

private theorem box12112_29_gram403_run : box12112_29_gram401_right.bind (run row12112Orientation.signs 5 0x95829286928365828632) = box12112_29_gram403_run0 :=
  box12112_29_gram403_run0_eq

private def box12112_29_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram403_run0 0 0 2 3 (52991706374018) false).map Grid.toRows)
private def box12112_29_gram403_left : Option (Grid 12) := box12112_29_gram403_leftRows.map Grid.ofRows
private theorem box12112_29_gram403_left_eq : splitChild? row12112Orientation.signs box12112_29_gram403_run0 0 0 2 3 (52991706374018) false = box12112_29_gram403_left := by decide +kernel

private def box12112_29_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram403_run0 0 0 2 3 (52991706374018) true).map Grid.toRows)
private def box12112_29_gram403_right : Option (Grid 12) := box12112_29_gram403_rightRows.map Grid.ofRows
private theorem box12112_29_gram403_right_eq : splitChild? row12112Orientation.signs box12112_29_gram403_run0 0 0 2 3 (52991706374018) true = box12112_29_gram403_right := by decide +kernel

private def box12112_29_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram403_left.bind (run row12112Orientation.signs 13 0x9184849391829362438184619286926393628632813261322130))).map Grid.toRows)
private def box12112_29_gram404_run0 : Option (Grid 12) := box12112_29_gram404_run0Rows.map Grid.ofRows
private theorem box12112_29_gram404_run0_eq : (box12112_29_gram403_left.bind (run row12112Orientation.signs 13 0x9184849391829362438184619286926393628632813261322130)) = box12112_29_gram404_run0 := by decide +kernel

private theorem box12112_29_gram404_run : box12112_29_gram403_left.bind (run row12112Orientation.signs 13 0x9184849391829362438184619286926393628632813261322130) = box12112_29_gram404_run0 :=
  box12112_29_gram404_run0_eq

def box12112_29_gram404 : Tree 12 := .close 13 0x9184849391829362438184619286926393628632813261322130
private theorem box12112_29_gram404_checked : box12112_29_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram404_run (by decide +kernel)

private def box12112_29_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram403_right.bind (run row12112Orientation.signs 7 0x8296928595635382936286326532))).map Grid.toRows)
private def box12112_29_gram405_run0 : Option (Grid 12) := box12112_29_gram405_run0Rows.map Grid.ofRows
private theorem box12112_29_gram405_run0_eq : (box12112_29_gram403_right.bind (run row12112Orientation.signs 7 0x8296928595635382936286326532)) = box12112_29_gram405_run0 := by decide +kernel

private theorem box12112_29_gram405_run : box12112_29_gram403_right.bind (run row12112Orientation.signs 7 0x8296928595635382936286326532) = box12112_29_gram405_run0 :=
  box12112_29_gram405_run0_eq

def box12112_29_gram405 : Tree 12 := .close 7 0x8296928595635382936286326532
private theorem box12112_29_gram405_checked : box12112_29_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram405_run (by decide +kernel)

def box12112_29_gram403 : Tree 12 := .split 5 0x95829286928365828632 2 3 (52991706374018) box12112_29_gram404 box12112_29_gram405
private theorem box12112_29_gram403_checked : box12112_29_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram403_run box12112_29_gram403_left_eq box12112_29_gram403_right_eq box12112_29_gram404_checked box12112_29_gram405_checked

def box12112_29_gram401 : Tree 12 := .split 2 0x93626532 2 8 (-108078129635757) box12112_29_gram402 box12112_29_gram403
private theorem box12112_29_gram401_checked : box12112_29_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram401_run box12112_29_gram401_left_eq box12112_29_gram401_right_eq box12112_29_gram402_checked box12112_29_gram403_checked

def box12112_29_gram397 : Tree 12 := .split 9 0x927181527132513272835382516261322130 3 6 (-60845617953395) box12112_29_gram398 box12112_29_gram401
private theorem box12112_29_gram397_checked : box12112_29_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram397_run box12112_29_gram397_left_eq box12112_29_gram397_right_eq box12112_29_gram398_checked box12112_29_gram401_checked

def box12112_29_gram387 : Tree 12 := .split 0 0x0 2 3 (45103512470625) box12112_29_gram388 box12112_29_gram397
private theorem box12112_29_gram387_checked : box12112_29_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram387_run box12112_29_gram387_left_eq box12112_29_gram387_right_eq box12112_29_gram388_checked box12112_29_gram397_checked

private def box12112_29_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram386_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_29_gram406_run0 : Option (Grid 12) := box12112_29_gram406_run0Rows.map Grid.ofRows
private theorem box12112_29_gram406_run0_eq : (box12112_29_gram386_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_29_gram406_run0 := by decide +kernel

private theorem box12112_29_gram406_run : box12112_29_gram386_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_29_gram406_run0 :=
  box12112_29_gram406_run0_eq

private def box12112_29_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram406_run0 0 0 2 3 (45103512470625) false).map Grid.toRows)
private def box12112_29_gram406_left : Option (Grid 12) := box12112_29_gram406_leftRows.map Grid.ofRows
private theorem box12112_29_gram406_left_eq : splitChild? row12112Orientation.signs box12112_29_gram406_run0 0 0 2 3 (45103512470625) false = box12112_29_gram406_left := by decide +kernel

private def box12112_29_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram406_run0 0 0 2 3 (45103512470625) true).map Grid.toRows)
private def box12112_29_gram406_right : Option (Grid 12) := box12112_29_gram406_rightRows.map Grid.ofRows
private theorem box12112_29_gram406_right_eq : splitChild? row12112Orientation.signs box12112_29_gram406_run0 0 0 2 3 (45103512470625) true = box12112_29_gram406_right := by decide +kernel

private def box12112_29_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram406_left.bind (run row12112Orientation.signs 32 0x8264648342838463426386436482438284324281843143104296648184314031648043104381403143108132438140312180928380739362813270324381928672838163863261322130))).map Grid.toRows)
private def box12112_29_gram407_run0 : Option (Grid 12) := box12112_29_gram407_run0Rows.map Grid.ofRows
private theorem box12112_29_gram407_run0_eq : (box12112_29_gram406_left.bind (run row12112Orientation.signs 32 0x8264648342838463426386436482438284324281843143104296648184314031648043104381403143108132438140312180928380739362813270324381928672838163863261322130)) = box12112_29_gram407_run0 := by decide +kernel

private def box12112_29_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram407_run0.bind (run row12112Orientation.signs 5 0x82646483428384634263))).map Grid.toRows)
private def box12112_29_gram407_run32 : Option (Grid 12) := box12112_29_gram407_run32Rows.map Grid.ofRows
private theorem box12112_29_gram407_run32_eq : (box12112_29_gram407_run0.bind (run row12112Orientation.signs 5 0x82646483428384634263)) = box12112_29_gram407_run32 := by decide +kernel

private theorem box12112_29_gram407_run : box12112_29_gram406_left.bind (run row12112Orientation.signs 37 0x8264648342838463426386436482438284324281843143104296648184314031648043104381403143108132438140312180928380739362813270324381928672838163863261322130) = box12112_29_gram407_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x8264648342838463426386436482438284324281843143104296648184314031648043104381403143108132438140312180928380739362813270324381928672838163863261322130 box12112_29_gram407_run0_eq (box12112_29_gram407_run32_eq)

def box12112_29_gram407 : Tree 12 := .close 37 0x8264648342838463426386436482438284324281843143104296648184314031648043104381403143108132438140312180928380739362813270324381928672838163863261322130
private theorem box12112_29_gram407_checked : box12112_29_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram407_run (by decide +kernel)

private def box12112_29_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram406_right.bind (run row12112Orientation.signs 12 0x436264324281843143216480431042104031438181322130))).map Grid.toRows)
private def box12112_29_gram408_run0 : Option (Grid 12) := box12112_29_gram408_run0Rows.map Grid.ofRows
private theorem box12112_29_gram408_run0_eq : (box12112_29_gram406_right.bind (run row12112Orientation.signs 12 0x436264324281843143216480431042104031438181322130)) = box12112_29_gram408_run0 := by decide +kernel

private theorem box12112_29_gram408_run : box12112_29_gram406_right.bind (run row12112Orientation.signs 12 0x436264324281843143216480431042104031438181322130) = box12112_29_gram408_run0 :=
  box12112_29_gram408_run0_eq

def box12112_29_gram408 : Tree 12 := .close 12 0x436264324281843143216480431042104031438181322130
private theorem box12112_29_gram408_checked : box12112_29_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram408_run (by decide +kernel)

def box12112_29_gram406 : Tree 12 := .split 3 0x863242858652 2 3 (45103512470625) box12112_29_gram407 box12112_29_gram408
private theorem box12112_29_gram406_checked : box12112_29_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram406_run box12112_29_gram406_left_eq box12112_29_gram406_right_eq box12112_29_gram407_checked box12112_29_gram408_checked

def box12112_29_gram386 : Tree 12 := .split 4 0x6130867365326032 2 8 (-96827986068340) box12112_29_gram387 box12112_29_gram406
theorem box12112_29_gram386_checked : box12112_29_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram386_run box12112_29_gram386_left_eq box12112_29_gram386_right_eq box12112_29_gram387_checked box12112_29_gram406_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
