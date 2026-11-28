module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1095_left.bind (run row27686Orientation.signs 14 0xa341923043a797a387a375a39541a3413270a940a471547143717031))).map Grid.toRows)
private def box27686_17_gram1096_run0 : Option (Grid 12) := box27686_17_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1096_run0_eq : (box27686_17_gram1095_left.bind (run row27686Orientation.signs 14 0xa341923043a797a387a375a39541a3413270a940a471547143717031)) = box27686_17_gram1096_run0 := by decide +kernel

private theorem box27686_17_gram1096_run : box27686_17_gram1095_left.bind (run row27686Orientation.signs 14 0xa341923043a797a387a375a39541a3413270a940a471547143717031) = box27686_17_gram1096_run0 :=
  box27686_17_gram1096_run0_eq

private def box27686_17_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1096_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram1096_left : Option (Grid 12) := box27686_17_gram1096_leftRows.map Grid.ofRows
private theorem box27686_17_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1096_run0 0 0 3 7 (28264891903790) false = box27686_17_gram1096_left := by decide +kernel

private def box27686_17_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1096_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram1096_right : Option (Grid 12) := box27686_17_gram1096_rightRows.map Grid.ofRows
private theorem box27686_17_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1096_run0 0 0 3 7 (28264891903790) true = box27686_17_gram1096_right := by decide +kernel

private def box27686_17_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1096_left.bind (run row27686Orientation.signs 9 0x98408493984080738471403184a787a34371))).map Grid.toRows)
private def box27686_17_gram1097_run0 : Option (Grid 12) := box27686_17_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1097_run0_eq : (box27686_17_gram1096_left.bind (run row27686Orientation.signs 9 0x98408493984080738471403184a787a34371)) = box27686_17_gram1097_run0 := by decide +kernel

private theorem box27686_17_gram1097_run : box27686_17_gram1096_left.bind (run row27686Orientation.signs 9 0x98408493984080738471403184a787a34371) = box27686_17_gram1097_run0 :=
  box27686_17_gram1097_run0_eq

private def box27686_17_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1097_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1097_left : Option (Grid 12) := box27686_17_gram1097_leftRows.map Grid.ofRows
private theorem box27686_17_gram1097_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1097_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram1097_left := by decide +kernel

private def box27686_17_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1097_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1097_right : Option (Grid 12) := box27686_17_gram1097_rightRows.map Grid.ofRows
private theorem box27686_17_gram1097_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1097_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram1097_right := by decide +kernel

private def box27686_17_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1097_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b2a8b397b265ba93a973b5738273b792ba32a9b8b7a852b6b375b2658793b573b792ba32b398b2659873b573527392a09740b7a8ba83b783a973b39875a392a38793987390735371974087a375a3a983a273a051a3415031403132705073a471537143717031))).map Grid.toRows)
private def box27686_17_gram1098_run0 : Option (Grid 12) := box27686_17_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1098_run0_eq : (box27686_17_gram1097_left.bind (run row27686Orientation.signs 32 0x52b6b573b732b2a8b397b265ba93a973b5738273b792ba32a9b8b7a852b6b375b2658793b573b792ba32b398b2659873b573527392a09740b7a8ba83b783a973b39875a392a38793987390735371974087a375a3a983a273a051a3415031403132705073a471537143717031)) = box27686_17_gram1098_run0 := by decide +kernel

private def box27686_17_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1098_run0.bind (run row27686Orientation.signs 22 0x52b6b573b732b2a8b397b265ba93a973b5738273b792ba32a9b8b7a852b6b375b2658793b573b792ba32b398))).map Grid.toRows)
private def box27686_17_gram1098_run32 : Option (Grid 12) := box27686_17_gram1098_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1098_run32_eq : (box27686_17_gram1098_run0.bind (run row27686Orientation.signs 22 0x52b6b573b732b2a8b397b265ba93a973b5738273b792ba32a9b8b7a852b6b375b2658793b573b792ba32b398)) = box27686_17_gram1098_run32 := by decide +kernel

private theorem box27686_17_gram1098_run : box27686_17_gram1097_left.bind (run row27686Orientation.signs 54 0x52b6b573b732b2a8b397b265ba93a973b5738273b792ba32a9b8b7a852b6b375b2658793b573b792ba32b398b2659873b573527392a09740b7a8ba83b783a973b39875a392a38793987390735371974087a375a3a983a273a051a3415031403132705073a471537143717031) = box27686_17_gram1098_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6b573b732b2a8b397b265ba93a973b5738273b792ba32a9b8b7a852b6b375b2658793b573b792ba32b398b2659873b573527392a09740b7a8ba83b783a973b39875a392a38793987390735371974087a375a3a983a273a051a3415031403132705073a471537143717031 box27686_17_gram1098_run0_eq (box27686_17_gram1098_run32_eq)

def box27686_17_gram1098 : Tree 12 := .close 54 0x52b6b573b732b2a8b397b265ba93a973b5738273b792ba32a9b8b7a852b6b375b2658793b573b792ba32b398b2659873b573527392a09740b7a8ba83b783a973b39875a392a38793987390735371974087a375a3a983a273a051a3415031403132705073a471537143717031
private theorem box27686_17_gram1098_checked : box27686_17_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1097_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1098_run (by decide +kernel)

private def box27686_17_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1097_right.bind (run row27686Orientation.signs 4 0x32705073a4717031))).map Grid.toRows)
private def box27686_17_gram1099_run0 : Option (Grid 12) := box27686_17_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1099_run0_eq : (box27686_17_gram1097_right.bind (run row27686Orientation.signs 4 0x32705073a4717031)) = box27686_17_gram1099_run0 := by decide +kernel

private theorem box27686_17_gram1099_run : box27686_17_gram1097_right.bind (run row27686Orientation.signs 4 0x32705073a4717031) = box27686_17_gram1099_run0 :=
  box27686_17_gram1099_run0_eq

private def box27686_17_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1099_run0 0 0 1 10 (172549276029679) false).map Grid.toRows)
private def box27686_17_gram1099_left : Option (Grid 12) := box27686_17_gram1099_leftRows.map Grid.ofRows
private theorem box27686_17_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1099_run0 0 0 1 10 (172549276029679) false = box27686_17_gram1099_left := by decide +kernel

private def box27686_17_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1099_run0 0 0 1 10 (172549276029679) true).map Grid.toRows)
private def box27686_17_gram1099_right : Option (Grid 12) := box27686_17_gram1099_rightRows.map Grid.ofRows
private theorem box27686_17_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1099_run0 0 0 1 10 (172549276029679) true = box27686_17_gram1099_right := by decide +kernel

private def box27686_17_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1099_left.bind (run row27686Orientation.signs 32 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a67587a375a381a390a3a6536352a2735273217363725371a051a3415031403132a0a94043a775a390a3a27354715371a341403132a0a94043a7a273a471a051a341))).map Grid.toRows)
private def box27686_17_gram1100_run0 : Option (Grid 12) := box27686_17_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1100_run0_eq : (box27686_17_gram1099_left.bind (run row27686Orientation.signs 32 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a67587a375a381a390a3a6536352a2735273217363725371a051a3415031403132a0a94043a775a390a3a27354715371a341403132a0a94043a7a273a471a051a341)) = box27686_17_gram1100_run0 := by decide +kernel

private def box27686_17_gram1100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1100_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a675))).map Grid.toRows)
private def box27686_17_gram1100_run32 : Option (Grid 12) := box27686_17_gram1100_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1100_run32_eq : (box27686_17_gram1100_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a675)) = box27686_17_gram1100_run32 := by decide +kernel

private def box27686_17_gram1100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1100_run32.bind (run row27686Orientation.signs 11 0xa09696a5a695a965609490a3a69395736072956264a1))).map Grid.toRows)
private def box27686_17_gram1100_run64 : Option (Grid 12) := box27686_17_gram1100_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1100_run64_eq : (box27686_17_gram1100_run32.bind (run row27686Orientation.signs 11 0xa09696a5a695a965609490a3a69395736072956264a1)) = box27686_17_gram1100_run64 := by decide +kernel

private theorem box27686_17_gram1100_run : box27686_17_gram1099_left.bind (run row27686Orientation.signs 75 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a67587a375a381a390a3a6536352a2735273217363725371a051a3415031403132a0a94043a775a390a3a27354715371a341403132a0a94043a7a273a471a051a341) = box27686_17_gram1100_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a67587a375a381a390a3a6536352a2735273217363725371a051a3415031403132a0a94043a775a390a3a27354715371a341403132a0a94043a7a273a471a051a341 box27686_17_gram1100_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a675 box27686_17_gram1100_run32_eq (box27686_17_gram1100_run64_eq))

def box27686_17_gram1100 : Tree 12 := .close 75 0xa09696a5a695a965609490a3a69395736072956264a1769196717621632192a032a0a9409740914096b861a592a3a621862161a590a39873a273827352732173914376a2a0515031a62132a0a940974064a561a5a67587a375a381a390a3a6536352a2735273217363725371a051a3415031403132a0a94043a775a390a3a27354715371a341403132a0a94043a7a273a471a051a341
private theorem box27686_17_gram1100_checked : box27686_17_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1099_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1100_run (by decide +kernel)

private def box27686_17_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1099_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_17_gram1101_run0 : Option (Grid 12) := box27686_17_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1101_run0_eq : (box27686_17_gram1099_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_17_gram1101_run0 := by decide +kernel

private theorem box27686_17_gram1101_run : box27686_17_gram1099_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_17_gram1101_run0 :=
  box27686_17_gram1101_run0_eq

def box27686_17_gram1101 : Tree 12 := .close 1 0xa531
private theorem box27686_17_gram1101_checked : box27686_17_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1099_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1101_run (by decide +kernel)

def box27686_17_gram1099 : Tree 12 := .split 4 0x32705073a4717031 1 10 (172549276029679) box27686_17_gram1100 box27686_17_gram1101
private theorem box27686_17_gram1099_checked : box27686_17_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1097_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1099_run box27686_17_gram1099_left_eq box27686_17_gram1099_right_eq box27686_17_gram1100_checked box27686_17_gram1101_checked

def box27686_17_gram1097 : Tree 12 := .split 9 0x98408493984080738471403184a787a34371 1 7 (-103422215487223) box27686_17_gram1098 box27686_17_gram1099
private theorem box27686_17_gram1097_checked : box27686_17_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1096_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1097_run box27686_17_gram1097_left_eq box27686_17_gram1097_right_eq box27686_17_gram1098_checked box27686_17_gram1099_checked

private def box27686_17_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1096_right.bind (run row27686Orientation.signs 20 0x403143a7a273a34132a0984043a787a38493a051a3414031984084a743a787a3a273807350737031))).map Grid.toRows)
private def box27686_17_gram1102_run0 : Option (Grid 12) := box27686_17_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1102_run0_eq : (box27686_17_gram1096_right.bind (run row27686Orientation.signs 20 0x403143a7a273a34132a0984043a787a38493a051a3414031984084a743a787a3a273807350737031)) = box27686_17_gram1102_run0 := by decide +kernel

private theorem box27686_17_gram1102_run : box27686_17_gram1096_right.bind (run row27686Orientation.signs 20 0x403143a7a273a34132a0984043a787a38493a051a3414031984084a743a787a3a273807350737031) = box27686_17_gram1102_run0 :=
  box27686_17_gram1102_run0_eq

private def box27686_17_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1102_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1102_left : Option (Grid 12) := box27686_17_gram1102_leftRows.map Grid.ofRows
private theorem box27686_17_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1102_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram1102_left := by decide +kernel

private def box27686_17_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1102_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1102_right : Option (Grid 12) := box27686_17_gram1102_rightRows.map Grid.ofRows
private theorem box27686_17_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1102_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram1102_right := by decide +kernel

private def box27686_17_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1102_left.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a27352739073605254715371705160515431503132a09740b3a8b39887a375a38793a9839873a2735273a073907353717051a3415031403132a0974061a575a3a273a073a471537143717531703132a0))).map Grid.toRows)
private def box27686_17_gram1103_run0 : Option (Grid 12) := box27686_17_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1103_run0_eq : (box27686_17_gram1102_left.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a27352739073605254715371705160515431503132a09740b3a8b39887a375a38793a9839873a2735273a073907353717051a3415031403132a0974061a575a3a273a073a471537143717531703132a0)) = box27686_17_gram1103_run0 := by decide +kernel

private def box27686_17_gram1103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1103_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a2735273907360525471537170516051))).map Grid.toRows)
private def box27686_17_gram1103_run32 : Option (Grid 12) := box27686_17_gram1103_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1103_run32_eq : (box27686_17_gram1103_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a2735273907360525471537170516051)) = box27686_17_gram1103_run32 := by decide +kernel

private def box27686_17_gram1103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1103_run32.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83))).map Grid.toRows)
private def box27686_17_gram1103_run64 : Option (Grid 12) := box27686_17_gram1103_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1103_run64_eq : (box27686_17_gram1103_run32.bind (run row27686Orientation.signs 32 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83)) = box27686_17_gram1103_run64 := by decide +kernel

private def box27686_17_gram1103_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1103_run64.bind (run row27686Orientation.signs 9 0xb753b562b732b26132a0b7a8b2a8b398b198))).map Grid.toRows)
private def box27686_17_gram1103_run96 : Option (Grid 12) := box27686_17_gram1103_run96Rows.map Grid.ofRows
private theorem box27686_17_gram1103_run96_eq : (box27686_17_gram1103_run64.bind (run row27686Orientation.signs 9 0xb753b562b732b26132a0b7a8b2a8b398b198)) = box27686_17_gram1103_run96 := by decide +kernel

private theorem box27686_17_gram1103_run : box27686_17_gram1102_left.bind (run row27686Orientation.signs 105 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a27352739073605254715371705160515431503132a09740b3a8b39887a375a38793a9839873a2735273a073907353717051a3415031403132a0974061a575a3a273a073a471537143717531703132a0) = box27686_17_gram1103_run96 :=
  run_from_eq row27686Orientation.signs 32 73 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a27352739073605254715371705160515431503132a09740b3a8b39887a375a38793a9839873a2735273a073907353717051a3415031403132a0974061a575a3a273a073a471537143717531703132a0 box27686_17_gram1103_run0_eq (run_from_eq row27686Orientation.signs 32 41 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a2735273907360525471537170516051 box27686_17_gram1103_run32_eq (run_from_eq row27686Orientation.signs 32 9 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83 box27686_17_gram1103_run64_eq (box27686_17_gram1103_run96_eq)))

def box27686_17_gram1103 : Tree 12 := .close 105 0xb753b562b732b26132a0b7a8b2a8b398b19852b661a5b175b184b7a38493b19381939873b573a2738273527391732173b792ba328271a62192a032a097409140b7a8b39861a5a675b375b26592a38793ba83b783a9739873b573a273527321739073a653635270515031403132a097406320b7a8b398437575a38793ba83b7839873a27352739073605254715371705160515431503132a09740b3a8b39887a375a38793a9839873a2735273a073907353717051a3415031403132a0974061a575a3a273a073a471537143717531703132a0
private theorem box27686_17_gram1103_checked : box27686_17_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1102_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1103_run (by decide +kernel)

private def box27686_17_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1102_right.bind (run row27686Orientation.signs 11 0x537140313270a94043a775a3a073a471637153717031))).map Grid.toRows)
private def box27686_17_gram1104_run0 : Option (Grid 12) := box27686_17_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1104_run0_eq : (box27686_17_gram1102_right.bind (run row27686Orientation.signs 11 0x537140313270a94043a775a3a073a471637153717031)) = box27686_17_gram1104_run0 := by decide +kernel

private theorem box27686_17_gram1104_run : box27686_17_gram1102_right.bind (run row27686Orientation.signs 11 0x537140313270a94043a775a3a073a471637153717031) = box27686_17_gram1104_run0 :=
  box27686_17_gram1104_run0_eq

private def box27686_17_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1104_run0 0 0 1 10 (172549276029679) false).map Grid.toRows)
private def box27686_17_gram1104_left : Option (Grid 12) := box27686_17_gram1104_leftRows.map Grid.ofRows
private theorem box27686_17_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1104_run0 0 0 1 10 (172549276029679) false = box27686_17_gram1104_left := by decide +kernel

private def box27686_17_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1104_run0 0 0 1 10 (172549276029679) true).map Grid.toRows)
private def box27686_17_gram1104_right : Option (Grid 12) := box27686_17_gram1104_rightRows.map Grid.ofRows
private theorem box27686_17_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1104_run0 0 0 1 10 (172549276029679) true = box27686_17_gram1104_right := by decide +kernel

private def box27686_17_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1104_left.bind (run row27686Orientation.signs 32 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a65391437692967263525371a051a3415031403192a032a0a940974043a787a375a392a381a390a3a273527376a263725371a341403132a0a94043a775a390a3a273a471a051a341))).map Grid.toRows)
private def box27686_17_gram1105_run0 : Option (Grid 12) := box27686_17_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1105_run0_eq : (box27686_17_gram1104_left.bind (run row27686Orientation.signs 32 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a65391437692967263525371a051a3415031403192a032a0a940974043a787a375a392a381a390a3a273527376a263725371a341403132a0a94043a775a390a3a273a471a051a341)) = box27686_17_gram1105_run0 := by decide +kernel

private def box27686_17_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1105_run0.bind (run row27686Orientation.signs 32 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a653914376929672))).map Grid.toRows)
private def box27686_17_gram1105_run32 : Option (Grid 12) := box27686_17_gram1105_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1105_run32_eq : (box27686_17_gram1105_run0.bind (run row27686Orientation.signs 32 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a653914376929672)) = box27686_17_gram1105_run32 := by decide +kernel

private def box27686_17_gram1105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1105_run32.bind (run row27686Orientation.signs 1 0x8062))).map Grid.toRows)
private def box27686_17_gram1105_run64 : Option (Grid 12) := box27686_17_gram1105_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1105_run64_eq : (box27686_17_gram1105_run32.bind (run row27686Orientation.signs 1 0x8062)) = box27686_17_gram1105_run64 := by decide +kernel

private theorem box27686_17_gram1105_run : box27686_17_gram1104_left.bind (run row27686Orientation.signs 65 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a65391437692967263525371a051a3415031403192a032a0a940974043a787a375a392a381a390a3a273527376a263725371a341403132a0a94043a775a390a3a273a471a051a341) = box27686_17_gram1105_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a65391437692967263525371a051a3415031403192a032a0a940974043a787a375a392a381a390a3a273527376a263725371a341403132a0a94043a775a390a3a273a471a051a341 box27686_17_gram1105_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a653914376929672 box27686_17_gram1105_run32_eq (box27686_17_gram1105_run64_eq))

def box27686_17_gram1105 : Tree 12 := .close 65 0x8062605280328261603186b963a996b898b6529661a596759873957396719571a62186217621a9409740914061a5a67575a392a390a382732173a65391437692967263525371a051a3415031403192a032a0a940974043a787a375a392a381a390a3a273527376a263725371a341403132a0a94043a775a390a3a273a471a051a341
private theorem box27686_17_gram1105_checked : box27686_17_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1104_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1105_run (by decide +kernel)

private def box27686_17_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1104_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_17_gram1106_run0 : Option (Grid 12) := box27686_17_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1106_run0_eq : (box27686_17_gram1104_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_17_gram1106_run0 := by decide +kernel

private theorem box27686_17_gram1106_run : box27686_17_gram1104_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_17_gram1106_run0 :=
  box27686_17_gram1106_run0_eq

def box27686_17_gram1106 : Tree 12 := .close 1 0xa531
private theorem box27686_17_gram1106_checked : box27686_17_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1104_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1106_run (by decide +kernel)

def box27686_17_gram1104 : Tree 12 := .split 11 0x537140313270a94043a775a3a073a471637153717031 1 10 (172549276029679) box27686_17_gram1105 box27686_17_gram1106
private theorem box27686_17_gram1104_checked : box27686_17_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1102_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1104_run box27686_17_gram1104_left_eq box27686_17_gram1104_right_eq box27686_17_gram1105_checked box27686_17_gram1106_checked

def box27686_17_gram1102 : Tree 12 := .split 20 0x403143a7a273a34132a0984043a787a38493a051a3414031984084a743a787a3a273807350737031 1 7 (-103422215487223) box27686_17_gram1103 box27686_17_gram1104
private theorem box27686_17_gram1102_checked : box27686_17_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1096_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1102_run box27686_17_gram1102_left_eq box27686_17_gram1102_right_eq box27686_17_gram1103_checked box27686_17_gram1104_checked

def box27686_17_gram1096 : Tree 12 := .split 14 0xa341923043a797a387a375a39541a3413270a940a471547143717031 3 7 (28264891903790) box27686_17_gram1097 box27686_17_gram1102
theorem box27686_17_gram1096_checked : box27686_17_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1095_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1096_run box27686_17_gram1096_left_eq box27686_17_gram1096_right_eq box27686_17_gram1097_checked box27686_17_gram1102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
