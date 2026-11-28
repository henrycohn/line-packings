module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box05.Bounds

/-! # Gram checks for row 12077 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_5_gram17_run : box12077_5_gram16_left.bind (run row12077Orientation.signs 0 0x0) = box12077_5_gram16_left :=
  run_from_zero row12077Orientation.signs 0 box12077_5_gram16_left

private def box12077_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram16_left 0 0 8 10 (-65738790323292) false).map Grid.toRows)
private def box12077_5_gram17_left : Option (Grid 12) := box12077_5_gram17_leftRows.map Grid.ofRows
private theorem box12077_5_gram17_left_eq : splitChild? row12077Orientation.signs box12077_5_gram16_left 0 0 8 10 (-65738790323292) false = box12077_5_gram17_left := by decide +kernel

private def box12077_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram16_left 0 0 8 10 (-65738790323292) true).map Grid.toRows)
private def box12077_5_gram17_right : Option (Grid 12) := box12077_5_gram17_rightRows.map Grid.ofRows
private theorem box12077_5_gram17_right_eq : splitChild? row12077Orientation.signs box12077_5_gram16_left 0 0 8 10 (-65738790323292) true = box12077_5_gram17_right := by decide +kernel

private theorem box12077_5_gram18_run : box12077_5_gram17_left.bind (run row12077Orientation.signs 0 0x0) = box12077_5_gram17_left :=
  run_from_zero row12077Orientation.signs 0 box12077_5_gram17_left

private def box12077_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram17_left 0 0 10 11 (-159249262494504) false).map Grid.toRows)
private def box12077_5_gram18_left : Option (Grid 12) := box12077_5_gram18_leftRows.map Grid.ofRows
private theorem box12077_5_gram18_left_eq : splitChild? row12077Orientation.signs box12077_5_gram17_left 0 0 10 11 (-159249262494504) false = box12077_5_gram18_left := by decide +kernel

private def box12077_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram17_left 0 0 10 11 (-159249262494504) true).map Grid.toRows)
private def box12077_5_gram18_right : Option (Grid 12) := box12077_5_gram18_rightRows.map Grid.ofRows
private theorem box12077_5_gram18_right_eq : splitChild? row12077Orientation.signs box12077_5_gram17_left 0 0 10 11 (-159249262494504) true = box12077_5_gram18_right := by decide +kernel

private def box12077_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram18_left.bind (run row12077Orientation.signs 4 0xa3b7b3a7a3b7b3a7))).map Grid.toRows)
private def box12077_5_gram19_run0 : Option (Grid 12) := box12077_5_gram19_run0Rows.map Grid.ofRows
private theorem box12077_5_gram19_run0_eq : (box12077_5_gram18_left.bind (run row12077Orientation.signs 4 0xa3b7b3a7a3b7b3a7)) = box12077_5_gram19_run0 := by decide +kernel

private theorem box12077_5_gram19_run : box12077_5_gram18_left.bind (run row12077Orientation.signs 4 0xa3b7b3a7a3b7b3a7) = box12077_5_gram19_run0 :=
  box12077_5_gram19_run0_eq

private def box12077_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram19_run0 0 0 8 10 (-89116408366095) false).map Grid.toRows)
private def box12077_5_gram19_left : Option (Grid 12) := box12077_5_gram19_leftRows.map Grid.ofRows
private theorem box12077_5_gram19_left_eq : splitChild? row12077Orientation.signs box12077_5_gram19_run0 0 0 8 10 (-89116408366095) false = box12077_5_gram19_left := by decide +kernel

private def box12077_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram19_run0 0 0 8 10 (-89116408366095) true).map Grid.toRows)
private def box12077_5_gram19_right : Option (Grid 12) := box12077_5_gram19_rightRows.map Grid.ofRows
private theorem box12077_5_gram19_right_eq : splitChild? row12077Orientation.signs box12077_5_gram19_run0 0 0 8 10 (-89116408366095) true = box12077_5_gram19_right := by decide +kernel

private def box12077_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram19_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_5_gram20_run0 : Option (Grid 12) := box12077_5_gram20_run0Rows.map Grid.ofRows
private theorem box12077_5_gram20_run0_eq : (box12077_5_gram19_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_5_gram20_run0 := by decide +kernel

private theorem box12077_5_gram20_run : box12077_5_gram19_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_5_gram20_run0 :=
  box12077_5_gram20_run0_eq

private def box12077_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram20_run0 0 0 10 11 (-182626880537307) false).map Grid.toRows)
private def box12077_5_gram20_left : Option (Grid 12) := box12077_5_gram20_leftRows.map Grid.ofRows
private theorem box12077_5_gram20_left_eq : splitChild? row12077Orientation.signs box12077_5_gram20_run0 0 0 10 11 (-182626880537307) false = box12077_5_gram20_left := by decide +kernel

private def box12077_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram20_run0 0 0 10 11 (-182626880537307) true).map Grid.toRows)
private def box12077_5_gram20_right : Option (Grid 12) := box12077_5_gram20_rightRows.map Grid.ofRows
private theorem box12077_5_gram20_right_eq : splitChild? row12077Orientation.signs box12077_5_gram20_run0 0 0 10 11 (-182626880537307) true = box12077_5_gram20_right := by decide +kernel

private def box12077_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram20_left.bind (run row12077Orientation.signs 4 0x97baa9b8a6b8a9b7))).map Grid.toRows)
private def box12077_5_gram21_run0 : Option (Grid 12) := box12077_5_gram21_run0Rows.map Grid.ofRows
private theorem box12077_5_gram21_run0_eq : (box12077_5_gram20_left.bind (run row12077Orientation.signs 4 0x97baa9b8a6b8a9b7)) = box12077_5_gram21_run0 := by decide +kernel

private theorem box12077_5_gram21_run : box12077_5_gram20_left.bind (run row12077Orientation.signs 4 0x97baa9b8a6b8a9b7) = box12077_5_gram21_run0 :=
  box12077_5_gram21_run0_eq

private def box12077_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram21_run0 0 0 8 10 (-100805217387497) false).map Grid.toRows)
private def box12077_5_gram21_left : Option (Grid 12) := box12077_5_gram21_leftRows.map Grid.ofRows
private theorem box12077_5_gram21_left_eq : splitChild? row12077Orientation.signs box12077_5_gram21_run0 0 0 8 10 (-100805217387497) false = box12077_5_gram21_left := by decide +kernel

private def box12077_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram21_run0 0 0 8 10 (-100805217387497) true).map Grid.toRows)
private def box12077_5_gram21_right : Option (Grid 12) := box12077_5_gram21_rightRows.map Grid.ofRows
private theorem box12077_5_gram21_right_eq : splitChild? row12077Orientation.signs box12077_5_gram21_run0 0 0 8 10 (-100805217387497) true = box12077_5_gram21_right := by decide +kernel

private def box12077_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram21_left.bind (run row12077Orientation.signs 32 0xb098b0a790a780a790a6b085a085a07350626032a320321070a8a3b7b3a790b6a285a08582656084a364706450626032403121304320321065b8a0b8b5a843a642a6b5864286a285b0846084403165a8a3b7b3a7219743a682a665a372a9a6b853a8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285))).map Grid.toRows)
private def box12077_5_gram22_run0 : Option (Grid 12) := box12077_5_gram22_run0Rows.map Grid.ofRows
private theorem box12077_5_gram22_run0_eq : (box12077_5_gram21_left.bind (run row12077Orientation.signs 32 0xb098b0a790a780a790a6b085a085a07350626032a320321070a8a3b7b3a790b6a285a08582656084a364706450626032403121304320321065b8a0b8b5a843a642a6b5864286a285b0846084403165a8a3b7b3a7219743a682a665a372a9a6b853a8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285)) = box12077_5_gram22_run0 := by decide +kernel

private def box12077_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram22_run0.bind (run row12077Orientation.signs 30 0xb098b0a790a780a790a6b085a085a07350626032a320321070a8a3b7b3a790b6a285a08582656084a364706450626032403121304320321065b8a0b8))).map Grid.toRows)
private def box12077_5_gram22_run32 : Option (Grid 12) := box12077_5_gram22_run32Rows.map Grid.ofRows
private theorem box12077_5_gram22_run32_eq : (box12077_5_gram22_run0.bind (run row12077Orientation.signs 30 0xb098b0a790a780a790a6b085a085a07350626032a320321070a8a3b7b3a790b6a285a08582656084a364706450626032403121304320321065b8a0b8)) = box12077_5_gram22_run32 := by decide +kernel

private theorem box12077_5_gram22_run : box12077_5_gram21_left.bind (run row12077Orientation.signs 62 0xb098b0a790a780a790a6b085a085a07350626032a320321070a8a3b7b3a790b6a285a08582656084a364706450626032403121304320321065b8a0b8b5a843a642a6b5864286a285b0846084403165a8a3b7b3a7219743a682a665a372a9a6b853a8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285) = box12077_5_gram22_run32 :=
  run_from_eq row12077Orientation.signs 32 30 0xb098b0a790a780a790a6b085a085a07350626032a320321070a8a3b7b3a790b6a285a08582656084a364706450626032403121304320321065b8a0b8b5a843a642a6b5864286a285b0846084403165a8a3b7b3a7219743a682a665a372a9a6b853a8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285 box12077_5_gram22_run0_eq (box12077_5_gram22_run32_eq)

def box12077_5_gram22 : Tree 12 := .close 62 0xb098b0a790a780a790a6b085a085a07350626032a320321070a8a3b7b3a790b6a285a08582656084a364706450626032403121304320321065b8a0b8b5a843a642a6b5864286a285b0846084403165a8a3b7b3a7219743a682a665a372a9a6b853a8a3b7b3a797ba87ba74baa6b984b9b4a9a9b8a3b8a9b784a6a285
private theorem box12077_5_gram22_checked : box12077_5_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram22_run (by decide +kernel)

private def box12077_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram21_right.bind (run row12077Orientation.signs 21 0xa19491a2a19491a2a19491a2a19491a2a19491a2a1949172729572a976b875a897ba87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_5_gram23_run0 : Option (Grid 12) := box12077_5_gram23_run0Rows.map Grid.ofRows
private theorem box12077_5_gram23_run0_eq : (box12077_5_gram21_right.bind (run row12077Orientation.signs 21 0xa19491a2a19491a2a19491a2a19491a2a19491a2a1949172729572a976b875a897ba87baa6b9a9b8a9b7)) = box12077_5_gram23_run0 := by decide +kernel

private theorem box12077_5_gram23_run : box12077_5_gram21_right.bind (run row12077Orientation.signs 21 0xa19491a2a19491a2a19491a2a19491a2a19491a2a1949172729572a976b875a897ba87baa6b9a9b8a9b7) = box12077_5_gram23_run0 :=
  box12077_5_gram23_run0_eq

private def box12077_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram23_run0 0 0 10 11 (-194315689558709) false).map Grid.toRows)
private def box12077_5_gram23_left : Option (Grid 12) := box12077_5_gram23_leftRows.map Grid.ofRows
private theorem box12077_5_gram23_left_eq : splitChild? row12077Orientation.signs box12077_5_gram23_run0 0 0 10 11 (-194315689558709) false = box12077_5_gram23_left := by decide +kernel

private def box12077_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram23_run0 0 0 10 11 (-194315689558709) true).map Grid.toRows)
private def box12077_5_gram23_right : Option (Grid 12) := box12077_5_gram23_rightRows.map Grid.ofRows
private theorem box12077_5_gram23_right_eq : splitChild? row12077Orientation.signs box12077_5_gram23_run0 0 0 10 11 (-194315689558709) true = box12077_5_gram23_right := by decide +kernel

private def box12077_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram23_left.bind (run row12077Orientation.signs 15 0x719661a4a19471946194917491a297ba74ba64b9b4a9a9b8a6b8a19491a2))).map Grid.toRows)
private def box12077_5_gram24_run0 : Option (Grid 12) := box12077_5_gram24_run0Rows.map Grid.ofRows
private theorem box12077_5_gram24_run0_eq : (box12077_5_gram23_left.bind (run row12077Orientation.signs 15 0x719661a4a19471946194917491a297ba74ba64b9b4a9a9b8a6b8a19491a2)) = box12077_5_gram24_run0 := by decide +kernel

private theorem box12077_5_gram24_run : box12077_5_gram23_left.bind (run row12077Orientation.signs 15 0x719661a4a19471946194917491a297ba74ba64b9b4a9a9b8a6b8a19491a2) = box12077_5_gram24_run0 :=
  box12077_5_gram24_run0_eq

def box12077_5_gram24 : Tree 12 := .close 15 0x719661a4a19471946194917491a297ba74ba64b9b4a9a9b8a6b8a19491a2
private theorem box12077_5_gram24_checked : box12077_5_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram24_run (by decide +kernel)

private def box12077_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram23_right.bind (run row12077Orientation.signs 11 0x719661947684917497ba87ba74ba84b964b9b4a9a9b8))).map Grid.toRows)
private def box12077_5_gram25_run0 : Option (Grid 12) := box12077_5_gram25_run0Rows.map Grid.ofRows
private theorem box12077_5_gram25_run0_eq : (box12077_5_gram23_right.bind (run row12077Orientation.signs 11 0x719661947684917497ba87ba74ba84b964b9b4a9a9b8)) = box12077_5_gram25_run0 := by decide +kernel

private theorem box12077_5_gram25_run : box12077_5_gram23_right.bind (run row12077Orientation.signs 11 0x719661947684917497ba87ba74ba84b964b9b4a9a9b8) = box12077_5_gram25_run0 :=
  box12077_5_gram25_run0_eq

def box12077_5_gram25 : Tree 12 := .close 11 0x719661947684917497ba87ba74ba84b964b9b4a9a9b8
private theorem box12077_5_gram25_checked : box12077_5_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram25_run (by decide +kernel)

def box12077_5_gram23 : Tree 12 := .split 21 0xa19491a2a19491a2a19491a2a19491a2a19491a2a1949172729572a976b875a897ba87baa6b9a9b8a9b7 10 11 (-194315689558709) box12077_5_gram24 box12077_5_gram25
private theorem box12077_5_gram23_checked : box12077_5_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram23_run box12077_5_gram23_left_eq box12077_5_gram23_right_eq box12077_5_gram24_checked box12077_5_gram25_checked

def box12077_5_gram21 : Tree 12 := .split 4 0x97baa9b8a6b8a9b7 8 10 (-100805217387497) box12077_5_gram22 box12077_5_gram23
private theorem box12077_5_gram21_checked : box12077_5_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram21_run box12077_5_gram21_left_eq box12077_5_gram21_right_eq box12077_5_gram22_checked box12077_5_gram23_checked

private def box12077_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram20_right.bind (run row12077Orientation.signs 32 0xa1b9b1a791a7b1a6b194a19491a261a2213032102197a285a19491722130321072a972a8219792b682b6b286b29582957295a285826595b865b8b5a8b58665a8658282a672a9a6b875a897ba87baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_5_gram26_run0 : Option (Grid 12) := box12077_5_gram26_run0Rows.map Grid.ofRows
private theorem box12077_5_gram26_run0_eq : (box12077_5_gram20_right.bind (run row12077Orientation.signs 32 0xa1b9b1a791a7b1a6b194a19491a261a2213032102197a285a19491722130321072a972a8219792b682b6b286b29582957295a285826595b865b8b5a8b58665a8658282a672a9a6b875a897ba87baa6b9b4a9a9b8)) = box12077_5_gram26_run0 := by decide +kernel

private def box12077_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram26_run0.bind (run row12077Orientation.signs 10 0xa1b9b1a791a7b1a6b194a19491a261a221303210))).map Grid.toRows)
private def box12077_5_gram26_run32 : Option (Grid 12) := box12077_5_gram26_run32Rows.map Grid.ofRows
private theorem box12077_5_gram26_run32_eq : (box12077_5_gram26_run0.bind (run row12077Orientation.signs 10 0xa1b9b1a791a7b1a6b194a19491a261a221303210)) = box12077_5_gram26_run32 := by decide +kernel

private theorem box12077_5_gram26_run : box12077_5_gram20_right.bind (run row12077Orientation.signs 42 0xa1b9b1a791a7b1a6b194a19491a261a2213032102197a285a19491722130321072a972a8219792b682b6b286b29582957295a285826595b865b8b5a8b58665a8658282a672a9a6b875a897ba87baa6b9b4a9a9b8) = box12077_5_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0xa1b9b1a791a7b1a6b194a19491a261a2213032102197a285a19491722130321072a972a8219792b682b6b286b29582957295a285826595b865b8b5a8b58665a8658282a672a9a6b875a897ba87baa6b9b4a9a9b8 box12077_5_gram26_run0_eq (box12077_5_gram26_run32_eq)

def box12077_5_gram26 : Tree 12 := .close 42 0xa1b9b1a791a7b1a6b194a19491a261a2213032102197a285a19491722130321072a972a8219792b682b6b286b29582957295a285826595b865b8b5a8b58665a8658282a672a9a6b875a897ba87baa6b9b4a9a9b8
private theorem box12077_5_gram26_checked : box12077_5_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram26_run (by decide +kernel)

def box12077_5_gram20 : Tree 12 := .split 1 0xa285 10 11 (-182626880537307) box12077_5_gram21 box12077_5_gram26
private theorem box12077_5_gram20_checked : box12077_5_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram20_run box12077_5_gram20_left_eq box12077_5_gram20_right_eq box12077_5_gram21_checked box12077_5_gram26_checked

private theorem box12077_5_gram27_run : box12077_5_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_5_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_5_gram19_right

private def box12077_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram19_right 0 0 10 11 (-182626880537307) false).map Grid.toRows)
private def box12077_5_gram27_left : Option (Grid 12) := box12077_5_gram27_leftRows.map Grid.ofRows
private theorem box12077_5_gram27_left_eq : splitChild? row12077Orientation.signs box12077_5_gram19_right 0 0 10 11 (-182626880537307) false = box12077_5_gram27_left := by decide +kernel

private def box12077_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram19_right 0 0 10 11 (-182626880537307) true).map Grid.toRows)
private def box12077_5_gram27_right : Option (Grid 12) := box12077_5_gram27_rightRows.map Grid.ofRows
private theorem box12077_5_gram27_right_eq : splitChild? row12077Orientation.signs box12077_5_gram19_right 0 0 10 11 (-182626880537307) true = box12077_5_gram27_right := by decide +kernel

private def box12077_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_5_gram28_run0 : Option (Grid 12) := box12077_5_gram28_run0Rows.map Grid.ofRows
private theorem box12077_5_gram28_run0_eq : (box12077_5_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_5_gram28_run0 := by decide +kernel

private theorem box12077_5_gram28_run : box12077_5_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_5_gram28_run0 :=
  box12077_5_gram28_run0_eq

private def box12077_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram28_run0 0 0 8 10 (-77427599344694) false).map Grid.toRows)
private def box12077_5_gram28_left : Option (Grid 12) := box12077_5_gram28_leftRows.map Grid.ofRows
private theorem box12077_5_gram28_left_eq : splitChild? row12077Orientation.signs box12077_5_gram28_run0 0 0 8 10 (-77427599344694) false = box12077_5_gram28_left := by decide +kernel

private def box12077_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram28_run0 0 0 8 10 (-77427599344694) true).map Grid.toRows)
private def box12077_5_gram28_right : Option (Grid 12) := box12077_5_gram28_rightRows.map Grid.ofRows
private theorem box12077_5_gram28_right_eq : splitChild? row12077Orientation.signs box12077_5_gram28_run0 0 0 8 10 (-77427599344694) true = box12077_5_gram28_right := by decide +kernel

private def box12077_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram28_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8))).map Grid.toRows)
private def box12077_5_gram29_run0 : Option (Grid 12) := box12077_5_gram29_run0Rows.map Grid.ofRows
private theorem box12077_5_gram29_run0_eq : (box12077_5_gram28_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8)) = box12077_5_gram29_run0 := by decide +kernel

private theorem box12077_5_gram29_run : box12077_5_gram28_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8) = box12077_5_gram29_run0 :=
  box12077_5_gram29_run0_eq

private def box12077_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram29_run0 0 0 10 11 (-194315689558709) false).map Grid.toRows)
private def box12077_5_gram29_left : Option (Grid 12) := box12077_5_gram29_leftRows.map Grid.ofRows
private theorem box12077_5_gram29_left_eq : splitChild? row12077Orientation.signs box12077_5_gram29_run0 0 0 10 11 (-194315689558709) false = box12077_5_gram29_left := by decide +kernel

private def box12077_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram29_run0 0 0 10 11 (-194315689558709) true).map Grid.toRows)
private def box12077_5_gram29_right : Option (Grid 12) := box12077_5_gram29_rightRows.map Grid.ofRows
private theorem box12077_5_gram29_right_eq : splitChild? row12077Orientation.signs box12077_5_gram29_run0 0 0 10 11 (-194315689558709) true = box12077_5_gram29_right := by decide +kernel

private def box12077_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram29_left.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_5_gram30_run0 : Option (Grid 12) := box12077_5_gram30_run0Rows.map Grid.ofRows
private theorem box12077_5_gram30_run0_eq : (box12077_5_gram29_left.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8)) = box12077_5_gram30_run0 := by decide +kernel

private theorem box12077_5_gram30_run : box12077_5_gram29_left.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8) = box12077_5_gram30_run0 :=
  box12077_5_gram30_run0_eq

def box12077_5_gram30 : Tree 12 := .close 9 0x719661a4a1946194917497ba74bab4a9a9b8
private theorem box12077_5_gram30_checked : box12077_5_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram30_run (by decide +kernel)

private def box12077_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram29_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_5_gram31_run0 : Option (Grid 12) := box12077_5_gram31_run0Rows.map Grid.ofRows
private theorem box12077_5_gram31_run0_eq : (box12077_5_gram29_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8)) = box12077_5_gram31_run0 := by decide +kernel

private theorem box12077_5_gram31_run : box12077_5_gram29_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8) = box12077_5_gram31_run0 :=
  box12077_5_gram31_run0_eq

def box12077_5_gram31 : Tree 12 := .close 9 0x719661a4a1946194917497ba74bab4a9a9b8
private theorem box12077_5_gram31_checked : box12077_5_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram31_run (by decide +kernel)

def box12077_5_gram29 : Tree 12 := .split 4 0x76b887baa6b9a9b8 10 11 (-194315689558709) box12077_5_gram30 box12077_5_gram31
private theorem box12077_5_gram29_checked : box12077_5_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram29_run box12077_5_gram29_left_eq box12077_5_gram29_right_eq box12077_5_gram30_checked box12077_5_gram31_checked

private def box12077_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram28_right.bind (run row12077Orientation.signs 5 0x76a887baa6b9a9b8a6b8))).map Grid.toRows)
private def box12077_5_gram32_run0 : Option (Grid 12) := box12077_5_gram32_run0Rows.map Grid.ofRows
private theorem box12077_5_gram32_run0_eq : (box12077_5_gram28_right.bind (run row12077Orientation.signs 5 0x76a887baa6b9a9b8a6b8)) = box12077_5_gram32_run0 := by decide +kernel

private theorem box12077_5_gram32_run : box12077_5_gram28_right.bind (run row12077Orientation.signs 5 0x76a887baa6b9a9b8a6b8) = box12077_5_gram32_run0 :=
  box12077_5_gram32_run0_eq

private def box12077_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram32_run0 0 0 10 11 (-194315689558709) false).map Grid.toRows)
private def box12077_5_gram32_left : Option (Grid 12) := box12077_5_gram32_leftRows.map Grid.ofRows
private theorem box12077_5_gram32_left_eq : splitChild? row12077Orientation.signs box12077_5_gram32_run0 0 0 10 11 (-194315689558709) false = box12077_5_gram32_left := by decide +kernel

private def box12077_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram32_run0 0 0 10 11 (-194315689558709) true).map Grid.toRows)
private def box12077_5_gram32_right : Option (Grid 12) := box12077_5_gram32_rightRows.map Grid.ofRows
private theorem box12077_5_gram32_right_eq : splitChild? row12077Orientation.signs box12077_5_gram32_run0 0 0 10 11 (-194315689558709) true = box12077_5_gram32_right := by decide +kernel

private def box12077_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram32_left.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_5_gram33_run0 : Option (Grid 12) := box12077_5_gram33_run0Rows.map Grid.ofRows
private theorem box12077_5_gram33_run0_eq : (box12077_5_gram32_left.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8)) = box12077_5_gram33_run0 := by decide +kernel

private theorem box12077_5_gram33_run : box12077_5_gram32_left.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8) = box12077_5_gram33_run0 :=
  box12077_5_gram33_run0_eq

def box12077_5_gram33 : Tree 12 := .close 9 0x719661a4a1946194917497ba74bab4a9a9b8
private theorem box12077_5_gram33_checked : box12077_5_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram33_run (by decide +kernel)

private def box12077_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram32_right.bind (run row12077Orientation.signs 8 0x719676b46194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_5_gram34_run0 : Option (Grid 12) := box12077_5_gram34_run0Rows.map Grid.ofRows
private theorem box12077_5_gram34_run0_eq : (box12077_5_gram32_right.bind (run row12077Orientation.signs 8 0x719676b46194917497ba74bab4a9a9b8)) = box12077_5_gram34_run0 := by decide +kernel

private theorem box12077_5_gram34_run : box12077_5_gram32_right.bind (run row12077Orientation.signs 8 0x719676b46194917497ba74bab4a9a9b8) = box12077_5_gram34_run0 :=
  box12077_5_gram34_run0_eq

def box12077_5_gram34 : Tree 12 := .close 8 0x719676b46194917497ba74bab4a9a9b8
private theorem box12077_5_gram34_checked : box12077_5_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram34_run (by decide +kernel)

def box12077_5_gram32 : Tree 12 := .split 5 0x76a887baa6b9a9b8a6b8 10 11 (-194315689558709) box12077_5_gram33 box12077_5_gram34
private theorem box12077_5_gram32_checked : box12077_5_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram32_run box12077_5_gram32_left_eq box12077_5_gram32_right_eq box12077_5_gram33_checked box12077_5_gram34_checked

def box12077_5_gram28 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-77427599344694) box12077_5_gram29 box12077_5_gram32
private theorem box12077_5_gram28_checked : box12077_5_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram28_run box12077_5_gram28_left_eq box12077_5_gram28_right_eq box12077_5_gram29_checked box12077_5_gram32_checked

private def box12077_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram27_right.bind (run row12077Orientation.signs 5 0xb5a775a887baa6b9a9b8))).map Grid.toRows)
private def box12077_5_gram35_run0 : Option (Grid 12) := box12077_5_gram35_run0Rows.map Grid.ofRows
private theorem box12077_5_gram35_run0_eq : (box12077_5_gram27_right.bind (run row12077Orientation.signs 5 0xb5a775a887baa6b9a9b8)) = box12077_5_gram35_run0 := by decide +kernel

private theorem box12077_5_gram35_run : box12077_5_gram27_right.bind (run row12077Orientation.signs 5 0xb5a775a887baa6b9a9b8) = box12077_5_gram35_run0 :=
  box12077_5_gram35_run0_eq

private def box12077_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram35_run0 0 0 8 10 (-77427599344694) false).map Grid.toRows)
private def box12077_5_gram35_left : Option (Grid 12) := box12077_5_gram35_leftRows.map Grid.ofRows
private theorem box12077_5_gram35_left_eq : splitChild? row12077Orientation.signs box12077_5_gram35_run0 0 0 8 10 (-77427599344694) false = box12077_5_gram35_left := by decide +kernel

private def box12077_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram35_run0 0 0 8 10 (-77427599344694) true).map Grid.toRows)
private def box12077_5_gram35_right : Option (Grid 12) := box12077_5_gram35_rightRows.map Grid.ofRows
private theorem box12077_5_gram35_right_eq : splitChild? row12077Orientation.signs box12077_5_gram35_run0 0 0 8 10 (-77427599344694) true = box12077_5_gram35_right := by decide +kernel

private def box12077_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram35_left.bind (run row12077Orientation.signs 27 0xb1a7b1a6b1a4a194719491726130213072a963a832a8a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b8a6b895b8b5a8))).map Grid.toRows)
private def box12077_5_gram36_run0 : Option (Grid 12) := box12077_5_gram36_run0Rows.map Grid.ofRows
private theorem box12077_5_gram36_run0_eq : (box12077_5_gram35_left.bind (run row12077Orientation.signs 27 0xb1a7b1a6b1a4a194719491726130213072a963a832a8a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b8a6b895b8b5a8)) = box12077_5_gram36_run0 := by decide +kernel

private theorem box12077_5_gram36_run : box12077_5_gram35_left.bind (run row12077Orientation.signs 27 0xb1a7b1a6b1a4a194719491726130213072a963a832a8a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b8a6b895b8b5a8) = box12077_5_gram36_run0 :=
  box12077_5_gram36_run0_eq

def box12077_5_gram36 : Tree 12 := .close 27 0xb1a7b1a6b1a4a194719491726130213072a963a832a8a38792b682b6b286b29582957295a28597ba87ba74bab4a9a9b8a6b895b8b5a8
private theorem box12077_5_gram36_checked : box12077_5_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram36_run (by decide +kernel)

private def box12077_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram35_right.bind (run row12077Orientation.signs 32 0xb1a7b1a6b1a4a1946174917261302130321076a863a872a82197a38792b682b672b6b286b29582957295a285826591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8))).map Grid.toRows)
private def box12077_5_gram37_run0 : Option (Grid 12) := box12077_5_gram37_run0Rows.map Grid.ofRows
private theorem box12077_5_gram37_run0_eq : (box12077_5_gram35_right.bind (run row12077Orientation.signs 32 0xb1a7b1a6b1a4a1946174917261302130321076a863a872a82197a38792b682b672b6b286b29582957295a285826591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8)) = box12077_5_gram37_run0 := by decide +kernel

private def box12077_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram37_run0.bind (run row12077Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box12077_5_gram37_run32 : Option (Grid 12) := box12077_5_gram37_run32Rows.map Grid.ofRows
private theorem box12077_5_gram37_run32_eq : (box12077_5_gram37_run0.bind (run row12077Orientation.signs 1 0xb1a7)) = box12077_5_gram37_run32 := by decide +kernel

private theorem box12077_5_gram37_run : box12077_5_gram35_right.bind (run row12077Orientation.signs 33 0xb1a7b1a6b1a4a1946174917261302130321076a863a872a82197a38792b682b672b6b286b29582957295a285826591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8) = box12077_5_gram37_run32 :=
  run_from_eq row12077Orientation.signs 32 1 0xb1a7b1a6b1a4a1946174917261302130321076a863a872a82197a38792b682b672b6b286b29582957295a285826591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8 box12077_5_gram37_run0_eq (box12077_5_gram37_run32_eq)

def box12077_5_gram37 : Tree 12 := .close 33 0xb1a7b1a6b1a4a1946174917261302130321076a863a872a82197a38792b682b672b6b286b29582957295a285826591a497ba87ba74ba65b9b4a9a9b8a6b895b8b5a8
private theorem box12077_5_gram37_checked : box12077_5_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram37_run (by decide +kernel)

def box12077_5_gram35 : Tree 12 := .split 5 0xb5a775a887baa6b9a9b8 8 10 (-77427599344694) box12077_5_gram36 box12077_5_gram37
private theorem box12077_5_gram35_checked : box12077_5_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram35_run box12077_5_gram35_left_eq box12077_5_gram35_right_eq box12077_5_gram36_checked box12077_5_gram37_checked

def box12077_5_gram27 : Tree 12 := .split 0 0x0 10 11 (-182626880537307) box12077_5_gram28 box12077_5_gram35
private theorem box12077_5_gram27_checked : box12077_5_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram27_run box12077_5_gram27_left_eq box12077_5_gram27_right_eq box12077_5_gram28_checked box12077_5_gram35_checked

def box12077_5_gram19 : Tree 12 := .split 4 0xa3b7b3a7a3b7b3a7 8 10 (-89116408366095) box12077_5_gram20 box12077_5_gram27
private theorem box12077_5_gram19_checked : box12077_5_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram19_run box12077_5_gram19_left_eq box12077_5_gram19_right_eq box12077_5_gram20_checked box12077_5_gram27_checked

private def box12077_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_5_gram38_run0 : Option (Grid 12) := box12077_5_gram38_run0Rows.map Grid.ofRows
private theorem box12077_5_gram38_run0_eq : (box12077_5_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_5_gram38_run0 := by decide +kernel

private theorem box12077_5_gram38_run : box12077_5_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_5_gram38_run0 :=
  box12077_5_gram38_run0_eq

private def box12077_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram38_run0 0 0 8 10 (-89116408366095) false).map Grid.toRows)
private def box12077_5_gram38_left : Option (Grid 12) := box12077_5_gram38_leftRows.map Grid.ofRows
private theorem box12077_5_gram38_left_eq : splitChild? row12077Orientation.signs box12077_5_gram38_run0 0 0 8 10 (-89116408366095) false = box12077_5_gram38_left := by decide +kernel

private def box12077_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram38_run0 0 0 8 10 (-89116408366095) true).map Grid.toRows)
private def box12077_5_gram38_right : Option (Grid 12) := box12077_5_gram38_rightRows.map Grid.ofRows
private theorem box12077_5_gram38_right_eq : splitChild? row12077Orientation.signs box12077_5_gram38_run0 0 0 8 10 (-89116408366095) true = box12077_5_gram38_right := by decide +kernel

private def box12077_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram38_left.bind (run row12077Orientation.signs 22 0x619491746174613097ba74ba64b9b4a976a863a8a3b7a9b6a8b674a6ba86a986a6856582a6b882a6a685a285))).map Grid.toRows)
private def box12077_5_gram39_run0 : Option (Grid 12) := box12077_5_gram39_run0Rows.map Grid.ofRows
private theorem box12077_5_gram39_run0_eq : (box12077_5_gram38_left.bind (run row12077Orientation.signs 22 0x619491746174613097ba74ba64b9b4a976a863a8a3b7a9b6a8b674a6ba86a986a6856582a6b882a6a685a285)) = box12077_5_gram39_run0 := by decide +kernel

private theorem box12077_5_gram39_run : box12077_5_gram38_left.bind (run row12077Orientation.signs 22 0x619491746174613097ba74ba64b9b4a976a863a8a3b7a9b6a8b674a6ba86a986a6856582a6b882a6a685a285) = box12077_5_gram39_run0 :=
  box12077_5_gram39_run0_eq

def box12077_5_gram39 : Tree 12 := .close 22 0x619491746174613097ba74ba64b9b4a976a863a8a3b7a9b6a8b674a6ba86a986a6856582a6b882a6a685a285
private theorem box12077_5_gram39_checked : box12077_5_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram39_run (by decide +kernel)

private def box12077_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram38_right.bind (run row12077Orientation.signs 32 0xb1a7b195b1a451a4a19471949172213097ba74ba54b9b4a972a832a8a3b792b682b687a6a986b286a286a8b5b2958295ba8595b8b5a8b3a8a38787a6b58687ba65a8ba86a685658282a6a286a376a285a6b876a8))).map Grid.toRows)
private def box12077_5_gram40_run0 : Option (Grid 12) := box12077_5_gram40_run0Rows.map Grid.ofRows
private theorem box12077_5_gram40_run0_eq : (box12077_5_gram38_right.bind (run row12077Orientation.signs 32 0xb1a7b195b1a451a4a19471949172213097ba74ba54b9b4a972a832a8a3b792b682b687a6a986b286a286a8b5b2958295ba8595b8b5a8b3a8a38787a6b58687ba65a8ba86a685658282a6a286a376a285a6b876a8)) = box12077_5_gram40_run0 := by decide +kernel

private def box12077_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram40_run0.bind (run row12077Orientation.signs 10 0xb1a7b195b1a451a4a19471949172213097ba74ba))).map Grid.toRows)
private def box12077_5_gram40_run32 : Option (Grid 12) := box12077_5_gram40_run32Rows.map Grid.ofRows
private theorem box12077_5_gram40_run32_eq : (box12077_5_gram40_run0.bind (run row12077Orientation.signs 10 0xb1a7b195b1a451a4a19471949172213097ba74ba)) = box12077_5_gram40_run32 := by decide +kernel

private theorem box12077_5_gram40_run : box12077_5_gram38_right.bind (run row12077Orientation.signs 42 0xb1a7b195b1a451a4a19471949172213097ba74ba54b9b4a972a832a8a3b792b682b687a6a986b286a286a8b5b2958295ba8595b8b5a8b3a8a38787a6b58687ba65a8ba86a685658282a6a286a376a285a6b876a8) = box12077_5_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0xb1a7b195b1a451a4a19471949172213097ba74ba54b9b4a972a832a8a3b792b682b687a6a986b286a286a8b5b2958295ba8595b8b5a8b3a8a38787a6b58687ba65a8ba86a685658282a6a286a376a285a6b876a8 box12077_5_gram40_run0_eq (box12077_5_gram40_run32_eq)

def box12077_5_gram40 : Tree 12 := .close 42 0xb1a7b195b1a451a4a19471949172213097ba74ba54b9b4a972a832a8a3b792b682b687a6a986b286a286a8b5b2958295ba8595b8b5a8b3a8a38787a6b58687ba65a8ba86a685658282a6a286a376a285a6b876a8
private theorem box12077_5_gram40_checked : box12077_5_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram40_run (by decide +kernel)

def box12077_5_gram38 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-89116408366095) box12077_5_gram39 box12077_5_gram40
private theorem box12077_5_gram38_checked : box12077_5_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram38_run box12077_5_gram38_left_eq box12077_5_gram38_right_eq box12077_5_gram39_checked box12077_5_gram40_checked

def box12077_5_gram18 : Tree 12 := .split 0 0x0 10 11 (-159249262494504) box12077_5_gram19 box12077_5_gram38
private theorem box12077_5_gram18_checked : box12077_5_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram18_run box12077_5_gram18_left_eq box12077_5_gram18_right_eq box12077_5_gram19_checked box12077_5_gram38_checked

private theorem box12077_5_gram41_run : box12077_5_gram17_right.bind (run row12077Orientation.signs 0 0x0) = box12077_5_gram17_right :=
  run_from_zero row12077Orientation.signs 0 box12077_5_gram17_right

private def box12077_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram17_right 0 0 10 11 (-159249262494504) false).map Grid.toRows)
private def box12077_5_gram41_left : Option (Grid 12) := box12077_5_gram41_leftRows.map Grid.ofRows
private theorem box12077_5_gram41_left_eq : splitChild? row12077Orientation.signs box12077_5_gram17_right 0 0 10 11 (-159249262494504) false = box12077_5_gram41_left := by decide +kernel

private def box12077_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram17_right 0 0 10 11 (-159249262494504) true).map Grid.toRows)
private def box12077_5_gram41_right : Option (Grid 12) := box12077_5_gram41_rightRows.map Grid.ofRows
private theorem box12077_5_gram41_right_eq : splitChild? row12077Orientation.signs box12077_5_gram17_right 0 0 10 11 (-159249262494504) true = box12077_5_gram41_right := by decide +kernel

private def box12077_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram41_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7))).map Grid.toRows)
private def box12077_5_gram42_run0 : Option (Grid 12) := box12077_5_gram42_run0Rows.map Grid.ofRows
private theorem box12077_5_gram42_run0_eq : (box12077_5_gram41_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7)) = box12077_5_gram42_run0 := by decide +kernel

private theorem box12077_5_gram42_run : box12077_5_gram41_left.bind (run row12077Orientation.signs 2 0xa3b7b3a7) = box12077_5_gram42_run0 :=
  box12077_5_gram42_run0_eq

private def box12077_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram42_run0 0 0 8 10 (-42361172280489) false).map Grid.toRows)
private def box12077_5_gram42_left : Option (Grid 12) := box12077_5_gram42_leftRows.map Grid.ofRows
private theorem box12077_5_gram42_left_eq : splitChild? row12077Orientation.signs box12077_5_gram42_run0 0 0 8 10 (-42361172280489) false = box12077_5_gram42_left := by decide +kernel

private def box12077_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram42_run0 0 0 8 10 (-42361172280489) true).map Grid.toRows)
private def box12077_5_gram42_right : Option (Grid 12) := box12077_5_gram42_rightRows.map Grid.ofRows
private theorem box12077_5_gram42_right_eq : splitChild? row12077Orientation.signs box12077_5_gram42_run0 0 0 8 10 (-42361172280489) true = box12077_5_gram42_right := by decide +kernel

private theorem box12077_5_gram43_run : box12077_5_gram42_left.bind (run row12077Orientation.signs 0 0x0) = box12077_5_gram42_left :=
  run_from_zero row12077Orientation.signs 0 box12077_5_gram42_left

private def box12077_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram42_left 0 0 10 11 (-182626880537307) false).map Grid.toRows)
private def box12077_5_gram43_left : Option (Grid 12) := box12077_5_gram43_leftRows.map Grid.ofRows
private theorem box12077_5_gram43_left_eq : splitChild? row12077Orientation.signs box12077_5_gram42_left 0 0 10 11 (-182626880537307) false = box12077_5_gram43_left := by decide +kernel

private def box12077_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram42_left 0 0 10 11 (-182626880537307) true).map Grid.toRows)
private def box12077_5_gram43_right : Option (Grid 12) := box12077_5_gram43_rightRows.map Grid.ofRows
private theorem box12077_5_gram43_right_eq : splitChild? row12077Orientation.signs box12077_5_gram42_left 0 0 10 11 (-182626880537307) true = box12077_5_gram43_right := by decide +kernel

private def box12077_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram43_left.bind (run row12077Orientation.signs 5 0xa9b797b8879676b887ba))).map Grid.toRows)
private def box12077_5_gram44_run0 : Option (Grid 12) := box12077_5_gram44_run0Rows.map Grid.ofRows
private theorem box12077_5_gram44_run0_eq : (box12077_5_gram43_left.bind (run row12077Orientation.signs 5 0xa9b797b8879676b887ba)) = box12077_5_gram44_run0 := by decide +kernel

private theorem box12077_5_gram44_run : box12077_5_gram43_left.bind (run row12077Orientation.signs 5 0xa9b797b8879676b887ba) = box12077_5_gram44_run0 :=
  box12077_5_gram44_run0_eq

private def box12077_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram44_run0 0 0 8 10 (-54049981301891) false).map Grid.toRows)
private def box12077_5_gram44_left : Option (Grid 12) := box12077_5_gram44_leftRows.map Grid.ofRows
private theorem box12077_5_gram44_left_eq : splitChild? row12077Orientation.signs box12077_5_gram44_run0 0 0 8 10 (-54049981301891) false = box12077_5_gram44_left := by decide +kernel

private def box12077_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram44_run0 0 0 8 10 (-54049981301891) true).map Grid.toRows)
private def box12077_5_gram44_right : Option (Grid 12) := box12077_5_gram44_rightRows.map Grid.ofRows
private theorem box12077_5_gram44_right_eq : splitChild? row12077Orientation.signs box12077_5_gram44_run0 0 0 8 10 (-54049981301891) true = box12077_5_gram44_right := by decide +kernel

private def box12077_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram44_left.bind (run row12077Orientation.signs 25 0x9174718391a781a787a674a6a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9a9b875a8))).map Grid.toRows)
private def box12077_5_gram45_run0 : Option (Grid 12) := box12077_5_gram45_run0Rows.map Grid.ofRows
private theorem box12077_5_gram45_run0_eq : (box12077_5_gram44_left.bind (run row12077Orientation.signs 25 0x9174718391a781a787a674a6a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9a9b875a8)) = box12077_5_gram45_run0 := by decide +kernel

private theorem box12077_5_gram45_run : box12077_5_gram44_left.bind (run row12077Orientation.signs 25 0x9174718391a781a787a674a6a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9a9b875a8) = box12077_5_gram45_run0 :=
  box12077_5_gram45_run0_eq

def box12077_5_gram45 : Tree 12 := .close 25 0x9174718391a781a787a674a6a19491722130321076a82197729521303210a6b875a82197729591a497ba87baa6b9a9b875a8
private theorem box12077_5_gram45_checked : box12077_5_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram45_run (by decide +kernel)

private def box12077_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram44_right.bind (run row12077Orientation.signs 27 0x917661949174617476a861a774a691a4a194917297baa9b8a6b876b8a9867295a68565b997b895b8b5a875a8b5a787a387baa6b875a8))).map Grid.toRows)
private def box12077_5_gram46_run0 : Option (Grid 12) := box12077_5_gram46_run0Rows.map Grid.ofRows
private theorem box12077_5_gram46_run0_eq : (box12077_5_gram44_right.bind (run row12077Orientation.signs 27 0x917661949174617476a861a774a691a4a194917297baa9b8a6b876b8a9867295a68565b997b895b8b5a875a8b5a787a387baa6b875a8)) = box12077_5_gram46_run0 := by decide +kernel

private theorem box12077_5_gram46_run : box12077_5_gram44_right.bind (run row12077Orientation.signs 27 0x917661949174617476a861a774a691a4a194917297baa9b8a6b876b8a9867295a68565b997b895b8b5a875a8b5a787a387baa6b875a8) = box12077_5_gram46_run0 :=
  box12077_5_gram46_run0_eq

def box12077_5_gram46 : Tree 12 := .close 27 0x917661949174617476a861a774a691a4a194917297baa9b8a6b876b8a9867295a68565b997b895b8b5a875a8b5a787a387baa6b875a8
private theorem box12077_5_gram46_checked : box12077_5_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram46_run (by decide +kernel)

def box12077_5_gram44 : Tree 12 := .split 5 0xa9b797b8879676b887ba 8 10 (-54049981301891) box12077_5_gram45 box12077_5_gram46
private theorem box12077_5_gram44_checked : box12077_5_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram44_run box12077_5_gram44_left_eq box12077_5_gram44_right_eq box12077_5_gram45_checked box12077_5_gram46_checked

private def box12077_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram43_right.bind (run row12077Orientation.signs 30 0xa1949164a183816361434310a3b743a661744031613074bab4a9a9b876a8b3a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_5_gram47_run0 : Option (Grid 12) := box12077_5_gram47_run0Rows.map Grid.ofRows
private theorem box12077_5_gram47_run0_eq : (box12077_5_gram43_right.bind (run row12077Orientation.signs 30 0xa1949164a183816361434310a3b743a661744031613074bab4a9a9b876a8b3a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7)) = box12077_5_gram47_run0 := by decide +kernel

private theorem box12077_5_gram47_run : box12077_5_gram43_right.bind (run row12077Orientation.signs 30 0xa1949164a183816361434310a3b743a661744031613074bab4a9a9b876a8b3a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7) = box12077_5_gram47_run0 :=
  box12077_5_gram47_run0_eq

def box12077_5_gram47 : Tree 12 := .close 30 0xa1949164a183816361434310a3b743a661744031613074bab4a9a9b876a8b3a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7
private theorem box12077_5_gram47_checked : box12077_5_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram47_run (by decide +kernel)

def box12077_5_gram43 : Tree 12 := .split 0 0x0 10 11 (-182626880537307) box12077_5_gram44 box12077_5_gram47
private theorem box12077_5_gram43_checked : box12077_5_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram43_run box12077_5_gram43_left_eq box12077_5_gram43_right_eq box12077_5_gram44_checked box12077_5_gram47_checked

private def box12077_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram42_right.bind (run row12077Orientation.signs 4 0xa6b8a985a085a083))).map Grid.toRows)
private def box12077_5_gram48_run0 : Option (Grid 12) := box12077_5_gram48_run0Rows.map Grid.ofRows
private theorem box12077_5_gram48_run0_eq : (box12077_5_gram42_right.bind (run row12077Orientation.signs 4 0xa6b8a985a085a083)) = box12077_5_gram48_run0 := by decide +kernel

private theorem box12077_5_gram48_run : box12077_5_gram42_right.bind (run row12077Orientation.signs 4 0xa6b8a985a085a083) = box12077_5_gram48_run0 :=
  box12077_5_gram48_run0_eq

private def box12077_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram48_run0 0 0 10 11 (-182626880537307) false).map Grid.toRows)
private def box12077_5_gram48_left : Option (Grid 12) := box12077_5_gram48_leftRows.map Grid.ofRows
private theorem box12077_5_gram48_left_eq : splitChild? row12077Orientation.signs box12077_5_gram48_run0 0 0 10 11 (-182626880537307) false = box12077_5_gram48_left := by decide +kernel

private def box12077_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram48_run0 0 0 10 11 (-182626880537307) true).map Grid.toRows)
private def box12077_5_gram48_right : Option (Grid 12) := box12077_5_gram48_rightRows.map Grid.ofRows
private theorem box12077_5_gram48_right_eq : splitChild? row12077Orientation.signs box12077_5_gram48_run0 0 0 10 11 (-182626880537307) true = box12077_5_gram48_right := by decide +kernel

private def box12077_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram48_left.bind (run row12077Orientation.signs 15 0xb3a8a3b7b3a8a3b775a8b3a8a3b7b3a8a3b7b3a8a38787a3b3a7a38787ba))).map Grid.toRows)
private def box12077_5_gram49_run0 : Option (Grid 12) := box12077_5_gram49_run0Rows.map Grid.ofRows
private theorem box12077_5_gram49_run0_eq : (box12077_5_gram48_left.bind (run row12077Orientation.signs 15 0xb3a8a3b7b3a8a3b775a8b3a8a3b7b3a8a3b7b3a8a38787a3b3a7a38787ba)) = box12077_5_gram49_run0 := by decide +kernel

private theorem box12077_5_gram49_run : box12077_5_gram48_left.bind (run row12077Orientation.signs 15 0xb3a8a3b7b3a8a3b775a8b3a8a3b7b3a8a3b7b3a8a38787a3b3a7a38787ba) = box12077_5_gram49_run0 :=
  box12077_5_gram49_run0_eq

private def box12077_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram49_run0 0 0 8 10 (-30672363259088) false).map Grid.toRows)
private def box12077_5_gram49_left : Option (Grid 12) := box12077_5_gram49_leftRows.map Grid.ofRows
private theorem box12077_5_gram49_left_eq : splitChild? row12077Orientation.signs box12077_5_gram49_run0 0 0 8 10 (-30672363259088) false = box12077_5_gram49_left := by decide +kernel

private def box12077_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram49_run0 0 0 8 10 (-30672363259088) true).map Grid.toRows)
private def box12077_5_gram49_right : Option (Grid 12) := box12077_5_gram49_rightRows.map Grid.ofRows
private theorem box12077_5_gram49_right_eq : splitChild? row12077Orientation.signs box12077_5_gram49_run0 0 0 8 10 (-30672363259088) true = box12077_5_gram49_right := by decide +kernel

private def box12077_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram49_left.bind (run row12077Orientation.signs 32 0xb130b310b1a8a1b7b1a781a7b0969085b1a490a460a4a194b084b1739172403197bab4a9a9b8a6b8b3a8a3b784a643a6a9867295a68565b997b8a6b895b8b5a875a8b3a8a3b7b5a7b3a787a3a083))).map Grid.toRows)
private def box12077_5_gram50_run0 : Option (Grid 12) := box12077_5_gram50_run0Rows.map Grid.ofRows
private theorem box12077_5_gram50_run0_eq : (box12077_5_gram49_left.bind (run row12077Orientation.signs 32 0xb130b310b1a8a1b7b1a781a7b0969085b1a490a460a4a194b084b1739172403197bab4a9a9b8a6b8b3a8a3b784a643a6a9867295a68565b997b8a6b895b8b5a875a8b3a8a3b7b5a7b3a787a3a083)) = box12077_5_gram50_run0 := by decide +kernel

private def box12077_5_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram50_run0.bind (run row12077Orientation.signs 7 0xb130b310b1a8a1b7b1a781a7b096))).map Grid.toRows)
private def box12077_5_gram50_run32 : Option (Grid 12) := box12077_5_gram50_run32Rows.map Grid.ofRows
private theorem box12077_5_gram50_run32_eq : (box12077_5_gram50_run0.bind (run row12077Orientation.signs 7 0xb130b310b1a8a1b7b1a781a7b096)) = box12077_5_gram50_run32 := by decide +kernel

private theorem box12077_5_gram50_run : box12077_5_gram49_left.bind (run row12077Orientation.signs 39 0xb130b310b1a8a1b7b1a781a7b0969085b1a490a460a4a194b084b1739172403197bab4a9a9b8a6b8b3a8a3b784a643a6a9867295a68565b997b8a6b895b8b5a875a8b3a8a3b7b5a7b3a787a3a083) = box12077_5_gram50_run32 :=
  run_from_eq row12077Orientation.signs 32 7 0xb130b310b1a8a1b7b1a781a7b0969085b1a490a460a4a194b084b1739172403197bab4a9a9b8a6b8b3a8a3b784a643a6a9867295a68565b997b8a6b895b8b5a875a8b3a8a3b7b5a7b3a787a3a083 box12077_5_gram50_run0_eq (box12077_5_gram50_run32_eq)

def box12077_5_gram50 : Tree 12 := .close 39 0xb130b310b1a8a1b7b1a781a7b0969085b1a490a460a4a194b084b1739172403197bab4a9a9b8a6b8b3a8a3b784a643a6a9867295a68565b997b8a6b895b8b5a875a8b3a8a3b7b5a7b3a787a3a083
private theorem box12077_5_gram50_checked : box12077_5_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram50_run (by decide +kernel)

private def box12077_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram49_right.bind (run row12077Orientation.signs 18 0x923193212130321093b893a8a3b7b3a72197729591a4a194917297baa9b8b3a87295a985))).map Grid.toRows)
private def box12077_5_gram51_run0 : Option (Grid 12) := box12077_5_gram51_run0Rows.map Grid.ofRows
private theorem box12077_5_gram51_run0_eq : (box12077_5_gram49_right.bind (run row12077Orientation.signs 18 0x923193212130321093b893a8a3b7b3a72197729591a4a194917297baa9b8b3a87295a985)) = box12077_5_gram51_run0 := by decide +kernel

private theorem box12077_5_gram51_run : box12077_5_gram49_right.bind (run row12077Orientation.signs 18 0x923193212130321093b893a8a3b7b3a72197729591a4a194917297baa9b8b3a87295a985) = box12077_5_gram51_run0 :=
  box12077_5_gram51_run0_eq

def box12077_5_gram51 : Tree 12 := .close 18 0x923193212130321093b893a8a3b7b3a72197729591a4a194917297baa9b8b3a87295a985
private theorem box12077_5_gram51_checked : box12077_5_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram51_run (by decide +kernel)

def box12077_5_gram49 : Tree 12 := .split 15 0xb3a8a3b7b3a8a3b775a8b3a8a3b7b3a8a3b7b3a8a38787a3b3a7a38787ba 8 10 (-30672363259088) box12077_5_gram50 box12077_5_gram51
private theorem box12077_5_gram49_checked : box12077_5_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram49_run box12077_5_gram49_left_eq box12077_5_gram49_right_eq box12077_5_gram50_checked box12077_5_gram51_checked

private def box12077_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram48_right.bind (run row12077Orientation.signs 19 0xa164a18361838163613063a860a8a3b7a194a9b8a6b8b3a8a3b7a986a6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_5_gram52_run0 : Option (Grid 12) := box12077_5_gram52_run0Rows.map Grid.ofRows
private theorem box12077_5_gram52_run0_eq : (box12077_5_gram48_right.bind (run row12077Orientation.signs 19 0xa164a18361838163613063a860a8a3b7a194a9b8a6b8b3a8a3b7a986a6b9a9b8b3a8a3b7b3a7)) = box12077_5_gram52_run0 := by decide +kernel

private theorem box12077_5_gram52_run : box12077_5_gram48_right.bind (run row12077Orientation.signs 19 0xa164a18361838163613063a860a8a3b7a194a9b8a6b8b3a8a3b7a986a6b9a9b8b3a8a3b7b3a7) = box12077_5_gram52_run0 :=
  box12077_5_gram52_run0_eq

def box12077_5_gram52 : Tree 12 := .close 19 0xa164a18361838163613063a860a8a3b7a194a9b8a6b8b3a8a3b7a986a6b9a9b8b3a8a3b7b3a7
private theorem box12077_5_gram52_checked : box12077_5_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram52_run (by decide +kernel)

def box12077_5_gram48 : Tree 12 := .split 4 0xa6b8a985a085a083 10 11 (-182626880537307) box12077_5_gram49 box12077_5_gram52
private theorem box12077_5_gram48_checked : box12077_5_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram48_run box12077_5_gram48_left_eq box12077_5_gram48_right_eq box12077_5_gram49_checked box12077_5_gram52_checked

def box12077_5_gram42 : Tree 12 := .split 2 0xa3b7b3a7 8 10 (-42361172280489) box12077_5_gram43 box12077_5_gram48
private theorem box12077_5_gram42_checked : box12077_5_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram42_run box12077_5_gram42_left_eq box12077_5_gram42_right_eq box12077_5_gram43_checked box12077_5_gram48_checked

private def box12077_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram41_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8))).map Grid.toRows)
private def box12077_5_gram53_run0 : Option (Grid 12) := box12077_5_gram53_run0Rows.map Grid.ofRows
private theorem box12077_5_gram53_run0_eq : (box12077_5_gram41_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8)) = box12077_5_gram53_run0 := by decide +kernel

private theorem box12077_5_gram53_run : box12077_5_gram41_right.bind (run row12077Orientation.signs 6 0x65b9b5a775a887baa6b9a9b8) = box12077_5_gram53_run0 :=
  box12077_5_gram53_run0_eq

private def box12077_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram53_run0 0 0 8 10 (-42361172280489) false).map Grid.toRows)
private def box12077_5_gram53_left : Option (Grid 12) := box12077_5_gram53_leftRows.map Grid.ofRows
private theorem box12077_5_gram53_left_eq : splitChild? row12077Orientation.signs box12077_5_gram53_run0 0 0 8 10 (-42361172280489) false = box12077_5_gram53_left := by decide +kernel

private def box12077_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram53_run0 0 0 8 10 (-42361172280489) true).map Grid.toRows)
private def box12077_5_gram53_right : Option (Grid 12) := box12077_5_gram53_rightRows.map Grid.ofRows
private theorem box12077_5_gram53_right_eq : splitChild? row12077Orientation.signs box12077_5_gram53_run0 0 0 8 10 (-42361172280489) true = box12077_5_gram53_right := by decide +kernel

private def box12077_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram53_left.bind (run row12077Orientation.signs 32 0x64316430432063a86198a3b742b643a6b286b295826591a49164a18381634031613095b865b8b5a8b3a863a8a3b7b5a743a675a8b3a863a8a3b787a6a6856032326065b9b3a860a8a3b7b5a7a08376a875a8b3a8a38787a6a37687bab4a9a9b8a6b876a8a685))).map Grid.toRows)
private def box12077_5_gram54_run0 : Option (Grid 12) := box12077_5_gram54_run0Rows.map Grid.ofRows
private theorem box12077_5_gram54_run0_eq : (box12077_5_gram53_left.bind (run row12077Orientation.signs 32 0x64316430432063a86198a3b742b643a6b286b295826591a49164a18381634031613095b865b8b5a8b3a863a8a3b7b5a743a675a8b3a863a8a3b787a6a6856032326065b9b3a860a8a3b7b5a7a08376a875a8b3a8a38787a6a37687bab4a9a9b8a6b876a8a685)) = box12077_5_gram54_run0 := by decide +kernel

private def box12077_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram54_run0.bind (run row12077Orientation.signs 19 0x64316430432063a86198a3b742b643a6b286b295826591a49164a18381634031613095b865b8))).map Grid.toRows)
private def box12077_5_gram54_run32 : Option (Grid 12) := box12077_5_gram54_run32Rows.map Grid.ofRows
private theorem box12077_5_gram54_run32_eq : (box12077_5_gram54_run0.bind (run row12077Orientation.signs 19 0x64316430432063a86198a3b742b643a6b286b295826591a49164a18381634031613095b865b8)) = box12077_5_gram54_run32 := by decide +kernel

private theorem box12077_5_gram54_run : box12077_5_gram53_left.bind (run row12077Orientation.signs 51 0x64316430432063a86198a3b742b643a6b286b295826591a49164a18381634031613095b865b8b5a8b3a863a8a3b7b5a743a675a8b3a863a8a3b787a6a6856032326065b9b3a860a8a3b7b5a7a08376a875a8b3a8a38787a6a37687bab4a9a9b8a6b876a8a685) = box12077_5_gram54_run32 :=
  run_from_eq row12077Orientation.signs 32 19 0x64316430432063a86198a3b742b643a6b286b295826591a49164a18381634031613095b865b8b5a8b3a863a8a3b7b5a743a675a8b3a863a8a3b787a6a6856032326065b9b3a860a8a3b7b5a7a08376a875a8b3a8a38787a6a37687bab4a9a9b8a6b876a8a685 box12077_5_gram54_run0_eq (box12077_5_gram54_run32_eq)

def box12077_5_gram54 : Tree 12 := .close 51 0x64316430432063a86198a3b742b643a6b286b295826591a49164a18381634031613095b865b8b5a8b3a863a8a3b7b5a743a675a8b3a863a8a3b787a6a6856032326065b9b3a860a8a3b7b5a7a08376a875a8b3a8a38787a6a37687bab4a9a9b8a6b876a8a685
private theorem box12077_5_gram54_checked : box12077_5_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box12077_5_gram54_run (by decide +kernel)

private def box12077_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_gram53_right.bind (run row12077Orientation.signs 27 0xa194a1838163913232606130213093b8b3a863a8a3b79164603232606130b3a863a8a3b7b3a860a8a3b7a9b8a6b8b3a8a387a085a083))).map Grid.toRows)
private def box12077_5_gram55_run0 : Option (Grid 12) := box12077_5_gram55_run0Rows.map Grid.ofRows
private theorem box12077_5_gram55_run0_eq : (box12077_5_gram53_right.bind (run row12077Orientation.signs 27 0xa194a1838163913232606130213093b8b3a863a8a3b79164603232606130b3a863a8a3b7b3a860a8a3b7a9b8a6b8b3a8a387a085a083)) = box12077_5_gram55_run0 := by decide +kernel

private theorem box12077_5_gram55_run : box12077_5_gram53_right.bind (run row12077Orientation.signs 27 0xa194a1838163913232606130213093b8b3a863a8a3b79164603232606130b3a863a8a3b7b3a860a8a3b7a9b8a6b8b3a8a387a085a083) = box12077_5_gram55_run0 :=
  box12077_5_gram55_run0_eq

def box12077_5_gram55 : Tree 12 := .close 27 0xa194a1838163913232606130213093b8b3a863a8a3b79164603232606130b3a863a8a3b7b3a860a8a3b7a9b8a6b8b3a8a387a085a083
private theorem box12077_5_gram55_checked : box12077_5_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box12077_5_gram55_run (by decide +kernel)

def box12077_5_gram53 : Tree 12 := .split 6 0x65b9b5a775a887baa6b9a9b8 8 10 (-42361172280489) box12077_5_gram54 box12077_5_gram55
private theorem box12077_5_gram53_checked : box12077_5_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram53_run box12077_5_gram53_left_eq box12077_5_gram53_right_eq box12077_5_gram54_checked box12077_5_gram55_checked

def box12077_5_gram41 : Tree 12 := .split 0 0x0 10 11 (-159249262494504) box12077_5_gram42 box12077_5_gram53
private theorem box12077_5_gram41_checked : box12077_5_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_5_gram41_run box12077_5_gram41_left_eq box12077_5_gram41_right_eq box12077_5_gram42_checked box12077_5_gram53_checked

def box12077_5_gram17 : Tree 12 := .split 0 0x0 8 10 (-65738790323292) box12077_5_gram18 box12077_5_gram41
theorem box12077_5_gram17_checked : box12077_5_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_5_gram17_run box12077_5_gram17_left_eq box12077_5_gram17_right_eq box12077_5_gram18_checked box12077_5_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
