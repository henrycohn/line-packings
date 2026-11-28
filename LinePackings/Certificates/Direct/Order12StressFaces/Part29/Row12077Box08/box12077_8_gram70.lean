module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08.Bounds

/-! # Gram checks for row 12077 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_8_gram70_run : box12077_8_gram18_right.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram18_right :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram18_right

private def box12077_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram18_right 0 0 8 10 (-68451477373796) false).map Grid.toRows)
private def box12077_8_gram70_left : Option (Grid 12) := box12077_8_gram70_leftRows.map Grid.ofRows
private theorem box12077_8_gram70_left_eq : splitChild? row12077Orientation.signs box12077_8_gram18_right 0 0 8 10 (-68451477373796) false = box12077_8_gram70_left := by decide +kernel

private def box12077_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram18_right 0 0 8 10 (-68451477373796) true).map Grid.toRows)
private def box12077_8_gram70_right : Option (Grid 12) := box12077_8_gram70_rightRows.map Grid.ofRows
private theorem box12077_8_gram70_right_eq : splitChild? row12077Orientation.signs box12077_8_gram18_right 0 0 8 10 (-68451477373796) true = box12077_8_gram70_right := by decide +kernel

private def box12077_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram70_left.bind (run row12077Orientation.signs 14 0xba86a8b5a685b5926582b2a882a6ba86a6b8ba86a6b9a9b8a685a285))).map Grid.toRows)
private def box12077_8_gram71_run0 : Option (Grid 12) := box12077_8_gram71_run0Rows.map Grid.ofRows
private theorem box12077_8_gram71_run0_eq : (box12077_8_gram70_left.bind (run row12077Orientation.signs 14 0xba86a8b5a685b5926582b2a882a6ba86a6b8ba86a6b9a9b8a685a285)) = box12077_8_gram71_run0 := by decide +kernel

private theorem box12077_8_gram71_run : box12077_8_gram70_left.bind (run row12077Orientation.signs 14 0xba86a8b5a685b5926582b2a882a6ba86a6b8ba86a6b9a9b8a685a285) = box12077_8_gram71_run0 :=
  box12077_8_gram71_run0_eq

def box12077_8_gram71 : Tree 12 := .close 14 0xba86a8b5a685b5926582b2a882a6ba86a6b8ba86a6b9a9b8a685a285
private theorem box12077_8_gram71_checked : box12077_8_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram71_run (by decide +kernel)

private def box12077_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram70_right.bind (run row12077Orientation.signs 12 0x4031437174a6a376a6b8a6b9a9b8a0b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_8_gram72_run0 : Option (Grid 12) := box12077_8_gram72_run0Rows.map Grid.ofRows
private theorem box12077_8_gram72_run0_eq : (box12077_8_gram70_right.bind (run row12077Orientation.signs 12 0x4031437174a6a376a6b8a6b9a9b8a0b8b0a8a685a085a083)) = box12077_8_gram72_run0 := by decide +kernel

private theorem box12077_8_gram72_run : box12077_8_gram70_right.bind (run row12077Orientation.signs 12 0x4031437174a6a376a6b8a6b9a9b8a0b8b0a8a685a085a083) = box12077_8_gram72_run0 :=
  box12077_8_gram72_run0_eq

private def box12077_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram72_run0 0 0 10 11 (-68451477373796) false).map Grid.toRows)
private def box12077_8_gram72_left : Option (Grid 12) := box12077_8_gram72_leftRows.map Grid.ofRows
private theorem box12077_8_gram72_left_eq : splitChild? row12077Orientation.signs box12077_8_gram72_run0 0 0 10 11 (-68451477373796) false = box12077_8_gram72_left := by decide +kernel

private def box12077_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram72_run0 0 0 10 11 (-68451477373796) true).map Grid.toRows)
private def box12077_8_gram72_right : Option (Grid 12) := box12077_8_gram72_rightRows.map Grid.ofRows
private theorem box12077_8_gram72_right_eq : splitChild? row12077Orientation.signs box12077_8_gram72_run0 0 0 10 11 (-68451477373796) true = box12077_8_gram72_right := by decide +kernel

private def box12077_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram72_left.bind (run row12077Orientation.signs 8 0x65b954b9b5a775a887bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_8_gram73_run0 : Option (Grid 12) := box12077_8_gram73_run0Rows.map Grid.ofRows
private theorem box12077_8_gram73_run0_eq : (box12077_8_gram72_left.bind (run row12077Orientation.signs 8 0x65b954b9b5a775a887bab4a9a9b8a6b8)) = box12077_8_gram73_run0 := by decide +kernel

private theorem box12077_8_gram73_run : box12077_8_gram72_left.bind (run row12077Orientation.signs 8 0x65b954b9b5a775a887bab4a9a9b8a6b8) = box12077_8_gram73_run0 :=
  box12077_8_gram73_run0_eq

private def box12077_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram73_run0 0 0 8 10 (-45341255885944) false).map Grid.toRows)
private def box12077_8_gram73_left : Option (Grid 12) := box12077_8_gram73_leftRows.map Grid.ofRows
private theorem box12077_8_gram73_left_eq : splitChild? row12077Orientation.signs box12077_8_gram73_run0 0 0 8 10 (-45341255885944) false = box12077_8_gram73_left := by decide +kernel

private def box12077_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram73_run0 0 0 8 10 (-45341255885944) true).map Grid.toRows)
private def box12077_8_gram73_right : Option (Grid 12) := box12077_8_gram73_rightRows.map Grid.ofRows
private theorem box12077_8_gram73_right_eq : splitChild? row12077Orientation.signs box12077_8_gram73_run0 0 0 8 10 (-45341255885944) true = box12077_8_gram73_right := by decide +kernel

private def box12077_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram73_left.bind (run row12077Orientation.signs 14 0xb8a5b5a8b5a7ba86a68575b474ba54ba65b9b4a9a9b8b5a7ba86a685))).map Grid.toRows)
private def box12077_8_gram74_run0 : Option (Grid 12) := box12077_8_gram74_run0Rows.map Grid.ofRows
private theorem box12077_8_gram74_run0_eq : (box12077_8_gram73_left.bind (run row12077Orientation.signs 14 0xb8a5b5a8b5a7ba86a68575b474ba54ba65b9b4a9a9b8b5a7ba86a685)) = box12077_8_gram74_run0 := by decide +kernel

private theorem box12077_8_gram74_run : box12077_8_gram73_left.bind (run row12077Orientation.signs 14 0xb8a5b5a8b5a7ba86a68575b474ba54ba65b9b4a9a9b8b5a7ba86a685) = box12077_8_gram74_run0 :=
  box12077_8_gram74_run0_eq

def box12077_8_gram74 : Tree 12 := .close 14 0xb8a5b5a8b5a7ba86a68575b474ba54ba65b9b4a9a9b8b5a7ba86a685
private theorem box12077_8_gram74_checked : box12077_8_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram73_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram74_run (by decide +kernel)

private def box12077_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram73_right.bind (run row12077Orientation.signs 32 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260431054ba75a860a890b687a6b5864095a08350626032326065b860a8b5a790b6a3766032326087ba54bab4a9a9b8a6b8a0b890b876a875a865a8b0a860a8a083))).map Grid.toRows)
private def box12077_8_gram75_run0 : Option (Grid 12) := box12077_8_gram75_run0Rows.map Grid.ofRows
private theorem box12077_8_gram75_run0_eq : (box12077_8_gram73_right.bind (run row12077Orientation.signs 32 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260431054ba75a860a890b687a6b5864095a08350626032326065b860a8b5a790b6a3766032326087ba54bab4a9a9b8a6b8a0b890b876a875a865a8b0a860a8a083)) = box12077_8_gram75_run0 := by decide +kernel

private def box12077_8_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram75_run0.bind (run row12077Orientation.signs 32 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260))).map Grid.toRows)
private def box12077_8_gram75_run32 : Option (Grid 12) := box12077_8_gram75_run32Rows.map Grid.ofRows
private theorem box12077_8_gram75_run32_eq : (box12077_8_gram75_run0.bind (run row12077Orientation.signs 32 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260)) = box12077_8_gram75_run32 := by decide +kernel

private def box12077_8_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram75_run32.bind (run row12077Orientation.signs 32 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a45092))).map Grid.toRows)
private def box12077_8_gram75_run64 : Option (Grid 12) := box12077_8_gram75_run64Rows.map Grid.ofRows
private theorem box12077_8_gram75_run64_eq : (box12077_8_gram75_run32.bind (run row12077Orientation.signs 32 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a45092)) = box12077_8_gram75_run64 := by decide +kernel

private def box12077_8_gram75_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram75_run64.bind (run row12077Orientation.signs 14 0x54bab3a860a8b096409590a4a364a083509240319580b450431054ba))).map Grid.toRows)
private def box12077_8_gram75_run96 : Option (Grid 12) := box12077_8_gram75_run96Rows.map Grid.ofRows
private theorem box12077_8_gram75_run96_eq : (box12077_8_gram75_run64.bind (run row12077Orientation.signs 14 0x54bab3a860a8b096409590a4a364a083509240319580b450431054ba)) = box12077_8_gram75_run96 := by decide +kernel

private theorem box12077_8_gram75_run : box12077_8_gram73_right.bind (run row12077Orientation.signs 110 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260431054ba75a860a890b687a6b5864095a08350626032326065b860a8b5a790b6a3766032326087ba54bab4a9a9b8a6b8a0b890b876a875a865a8b0a860a8a083) = box12077_8_gram75_run96 :=
  run_from_eq row12077Orientation.signs 32 78 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260431054ba75a860a890b687a6b5864095a08350626032326065b860a8b5a790b6a3766032326087ba54bab4a9a9b8a6b8a0b890b876a875a865a8b0a860a8a083 box12077_8_gram75_run0_eq (run_from_eq row12077Orientation.signs 32 46 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260 box12077_8_gram75_run32_eq (run_from_eq row12077Orientation.signs 32 14 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a45092 box12077_8_gram75_run64_eq (box12077_8_gram75_run96_eq)))

private def box12077_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram75_run96 0 0 10 11 (-91561698861648) false).map Grid.toRows)
private def box12077_8_gram75_left : Option (Grid 12) := box12077_8_gram75_leftRows.map Grid.ofRows
private theorem box12077_8_gram75_left_eq : splitChild? row12077Orientation.signs box12077_8_gram75_run96 0 0 10 11 (-91561698861648) false = box12077_8_gram75_left := by decide +kernel

private def box12077_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram75_run96 0 0 10 11 (-91561698861648) true).map Grid.toRows)
private def box12077_8_gram75_right : Option (Grid 12) := box12077_8_gram75_rightRows.map Grid.ofRows
private theorem box12077_8_gram75_right_eq : splitChild? row12077Orientation.signs box12077_8_gram75_run96 0 0 10 11 (-91561698861648) true = box12077_8_gram75_right := by decide +kernel

private def box12077_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram75_left.bind (run row12077Orientation.signs 8 0xa3b8a3b7b3a7a394a9b893b8b3a8a3b7))).map Grid.toRows)
private def box12077_8_gram76_run0 : Option (Grid 12) := box12077_8_gram76_run0Rows.map Grid.ofRows
private theorem box12077_8_gram76_run0_eq : (box12077_8_gram75_left.bind (run row12077Orientation.signs 8 0xa3b8a3b7b3a7a394a9b893b8b3a8a3b7)) = box12077_8_gram76_run0 := by decide +kernel

private theorem box12077_8_gram76_run : box12077_8_gram75_left.bind (run row12077Orientation.signs 8 0xa3b8a3b7b3a7a394a9b893b8b3a8a3b7) = box12077_8_gram76_run0 :=
  box12077_8_gram76_run0_eq

def box12077_8_gram76 : Tree 12 := .close 8 0xa3b8a3b7b3a7a394a9b893b8b3a8a3b7
private theorem box12077_8_gram76_checked : box12077_8_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram75_left = true :=
  Tree.checkToFrom_close_eq box12077_8_gram76_run (by decide +kernel)

private def box12077_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram75_right.bind (run row12077Orientation.signs 32 0x7063704360327461403163903290438093609340843061306320431084ba76b980b960b990b897b670b680a6b096409576b490a4a094a0646054a08350926032403195803260b450431097ba74ba54bab4a9a9b8a6b8a0b860a8b5a790b6b096409590a4a364a08350926032403195803260b4504310))).map Grid.toRows)
private def box12077_8_gram77_run0 : Option (Grid 12) := box12077_8_gram77_run0Rows.map Grid.ofRows
private theorem box12077_8_gram77_run0_eq : (box12077_8_gram75_right.bind (run row12077Orientation.signs 32 0x7063704360327461403163903290438093609340843061306320431084ba76b980b960b990b897b670b680a6b096409576b490a4a094a0646054a08350926032403195803260b450431097ba74ba54bab4a9a9b8a6b8a0b860a8b5a790b6b096409590a4a364a08350926032403195803260b4504310)) = box12077_8_gram77_run0 := by decide +kernel

private def box12077_8_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram77_run0.bind (run row12077Orientation.signs 27 0x7063704360327461403163903290438093609340843061306320431084ba76b980b960b990b897b670b680a6b096409576b490a4a094))).map Grid.toRows)
private def box12077_8_gram77_run32 : Option (Grid 12) := box12077_8_gram77_run32Rows.map Grid.ofRows
private theorem box12077_8_gram77_run32_eq : (box12077_8_gram77_run0.bind (run row12077Orientation.signs 27 0x7063704360327461403163903290438093609340843061306320431084ba76b980b960b990b897b670b680a6b096409576b490a4a094)) = box12077_8_gram77_run32 := by decide +kernel

private theorem box12077_8_gram77_run : box12077_8_gram75_right.bind (run row12077Orientation.signs 59 0x7063704360327461403163903290438093609340843061306320431084ba76b980b960b990b897b670b680a6b096409576b490a4a094a0646054a08350926032403195803260b450431097ba74ba54bab4a9a9b8a6b8a0b860a8b5a790b6b096409590a4a364a08350926032403195803260b4504310) = box12077_8_gram77_run32 :=
  run_from_eq row12077Orientation.signs 32 27 0x7063704360327461403163903290438093609340843061306320431084ba76b980b960b990b897b670b680a6b096409576b490a4a094a0646054a08350926032403195803260b450431097ba74ba54bab4a9a9b8a6b8a0b860a8b5a790b6b096409590a4a364a08350926032403195803260b4504310 box12077_8_gram77_run0_eq (box12077_8_gram77_run32_eq)

def box12077_8_gram77 : Tree 12 := .close 59 0x7063704360327461403163903290438093609340843061306320431084ba76b980b960b990b897b670b680a6b096409576b490a4a094a0646054a08350926032403195803260b450431097ba74ba54bab4a9a9b8a6b8a0b860a8b5a790b6b096409590a4a364a08350926032403195803260b4504310
private theorem box12077_8_gram77_checked : box12077_8_gram77.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram75_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram77_run (by decide +kernel)

def box12077_8_gram75 : Tree 12 := .split 110 0x54bab3a860a8b096409590a4a364a083509240319580b450431054bab096409590a4a364509240319580b450431054bab096409590a4509240319580b450431054bab096409590a4509240319580b450431054bab096409590a450924031b4504310b096409590a450924031431090b6409590a450926032403132604310409590a450624031431065b8b5a790b6409590a4506260324031a3803260431054ba75a860a890b687a6b5864095a08350626032326065b860a8b5a790b6a3766032326087ba54bab4a9a9b8a6b8a0b890b876a875a865a8b0a860a8a083 10 11 (-91561698861648) box12077_8_gram76 box12077_8_gram77
private theorem box12077_8_gram75_checked : box12077_8_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram73_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram75_run box12077_8_gram75_left_eq box12077_8_gram75_right_eq box12077_8_gram76_checked box12077_8_gram77_checked

def box12077_8_gram73 : Tree 12 := .split 8 0x65b954b9b5a775a887bab4a9a9b8a6b8 8 10 (-45341255885944) box12077_8_gram74 box12077_8_gram75
private theorem box12077_8_gram73_checked : box12077_8_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram72_left = true :=
  Tree.checkToFrom_split_eq box12077_8_gram73_run box12077_8_gram73_left_eq box12077_8_gram73_right_eq box12077_8_gram74_checked box12077_8_gram75_checked

private def box12077_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram72_right.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986a28682a5a65265a076b997b6a28660323260a25076b982b997b6b263509276b990b8b3a8b0a860a890b6a08360a8a376a083a38097baa9b8a6b8a0b8b0a8a3b7))).map Grid.toRows)
private def box12077_8_gram78_run0 : Option (Grid 12) := box12077_8_gram78_run0Rows.map Grid.ofRows
private theorem box12077_8_gram78_run0_eq : (box12077_8_gram72_right.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986a28682a5a65265a076b997b6a28660323260a25076b982b997b6b263509276b990b8b3a8b0a860a890b6a08360a8a376a083a38097baa9b8a6b8a0b8b0a8a3b7)) = box12077_8_gram78_run0 := by decide +kernel

private def box12077_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram78_run0.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986))).map Grid.toRows)
private def box12077_8_gram78_run32 : Option (Grid 12) := box12077_8_gram78_run32Rows.map Grid.ofRows
private theorem box12077_8_gram78_run32_eq : (box12077_8_gram78_run0.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986)) = box12077_8_gram78_run32 := by decide +kernel

private def box12077_8_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram78_run32.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b6))).map Grid.toRows)
private def box12077_8_gram78_run64 : Option (Grid 12) := box12077_8_gram78_run64Rows.map Grid.ofRows
private theorem box12077_8_gram78_run64_eq : (box12077_8_gram78_run32.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b6)) = box12077_8_gram78_run64 := by decide +kernel

private def box12077_8_gram78_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram78_run64.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a65260324031))).map Grid.toRows)
private def box12077_8_gram78_run96 : Option (Grid 12) := box12077_8_gram78_run96Rows.map Grid.ofRows
private theorem box12077_8_gram78_run96_eq : (box12077_8_gram78_run64.bind (run row12077Orientation.signs 32 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a65260324031)) = box12077_8_gram78_run96 := by decide +kernel

private def box12077_8_gram78_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_gram78_run96.bind (run row12077Orientation.signs 10 0xa094a95440315490a9509540431054bab4a9a9b7))).map Grid.toRows)
private def box12077_8_gram78_run128 : Option (Grid 12) := box12077_8_gram78_run128Rows.map Grid.ofRows
private theorem box12077_8_gram78_run128_eq : (box12077_8_gram78_run96.bind (run row12077Orientation.signs 10 0xa094a95440315490a9509540431054bab4a9a9b7)) = box12077_8_gram78_run128 := by decide +kernel

private theorem box12077_8_gram78_run : box12077_8_gram72_right.bind (run row12077Orientation.signs 138 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986a28682a5a65265a076b997b6a28660323260a25076b982b997b6b263509276b990b8b3a8b0a860a890b6a08360a8a376a083a38097baa9b8a6b8a0b8b0a8a3b7) = box12077_8_gram78_run128 :=
  run_from_eq row12077Orientation.signs 32 106 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986a28682a5a65265a076b997b6a28660323260a25076b982b997b6b263509276b990b8b3a8b0a860a890b6a08360a8a376a083a38097baa9b8a6b8a0b8b0a8a3b7 box12077_8_gram78_run0_eq (run_from_eq row12077Orientation.signs 32 74 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986 box12077_8_gram78_run32_eq (run_from_eq row12077Orientation.signs 32 42 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b6 box12077_8_gram78_run64_eq (run_from_eq row12077Orientation.signs 32 10 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a65260324031 box12077_8_gram78_run96_eq (box12077_8_gram78_run128_eq))))

def box12077_8_gram78 : Tree 12 := .close 138 0xa094a95440315490a9509540431054bab4a9a9b797b690b6ba86b586409590a4a064509260324031659095803260a950431054ba76b9b4a990b860b8b0a8a9b7b5a797b680a64095a06490545092a652603240313260431097ba54ba76b9b4a960b875a8b0a8b5a797b6ba86a986a286409590545092a062a6524031431097ba54ba87b976b9b4a9a9b890b860b875a8b0a897b640a6ba86a986b586a286a062a6526032403165a0b580326097ba87ba43ba76b960b8b0a897b690b6a986a286b376a062a65265a097ba76b960b860a897b6a986a28682a5a65265a076b997b6a28660323260a25076b982b997b6b263509276b990b8b3a8b0a860a890b6a08360a8a376a083a38097baa9b8a6b8a0b8b0a8a3b7
private theorem box12077_8_gram78_checked : box12077_8_gram78.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box12077_8_gram78_run (by decide +kernel)

def box12077_8_gram72 : Tree 12 := .split 12 0x4031437174a6a376a6b8a6b9a9b8a0b8b0a8a685a085a083 10 11 (-68451477373796) box12077_8_gram73 box12077_8_gram78
private theorem box12077_8_gram72_checked : box12077_8_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram70_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram72_run box12077_8_gram72_left_eq box12077_8_gram72_right_eq box12077_8_gram73_checked box12077_8_gram78_checked

def box12077_8_gram70 : Tree 12 := .split 0 0x0 8 10 (-68451477373796) box12077_8_gram71 box12077_8_gram72
theorem box12077_8_gram70_checked : box12077_8_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box12077_8_gram70_run box12077_8_gram70_left_eq box12077_8_gram70_right_eq box12077_8_gram71_checked box12077_8_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
