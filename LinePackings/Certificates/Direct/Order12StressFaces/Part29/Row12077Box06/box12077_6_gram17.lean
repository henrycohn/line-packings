module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.Bounds

/-! # Gram checks for row 12077 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_6_gram17_run : box12077_6_gram16_left.bind (run row12077Orientation.signs 0 0x0) = box12077_6_gram16_left :=
  run_from_zero row12077Orientation.signs 0 box12077_6_gram16_left

private def box12077_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram16_left 0 0 8 10 (-66641564686245) false).map Grid.toRows)
private def box12077_6_gram17_left : Option (Grid 12) := box12077_6_gram17_leftRows.map Grid.ofRows
private theorem box12077_6_gram17_left_eq : splitChild? row12077Orientation.signs box12077_6_gram16_left 0 0 8 10 (-66641564686245) false = box12077_6_gram17_left := by decide +kernel

private def box12077_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram16_left 0 0 8 10 (-66641564686245) true).map Grid.toRows)
private def box12077_6_gram17_right : Option (Grid 12) := box12077_6_gram17_rightRows.map Grid.ofRows
private theorem box12077_6_gram17_right_eq : splitChild? row12077Orientation.signs box12077_6_gram16_left 0 0 8 10 (-66641564686245) true = box12077_6_gram17_right := by decide +kernel

private def box12077_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram17_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_6_gram18_run0 : Option (Grid 12) := box12077_6_gram18_run0Rows.map Grid.ofRows
private theorem box12077_6_gram18_run0_eq : (box12077_6_gram17_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_6_gram18_run0 := by decide +kernel

private theorem box12077_6_gram18_run : box12077_6_gram17_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_6_gram18_run0 :=
  box12077_6_gram18_run0_eq

private def box12077_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram18_run0 0 0 10 11 (-159796477886777) false).map Grid.toRows)
private def box12077_6_gram18_left : Option (Grid 12) := box12077_6_gram18_leftRows.map Grid.ofRows
private theorem box12077_6_gram18_left_eq : splitChild? row12077Orientation.signs box12077_6_gram18_run0 0 0 10 11 (-159796477886777) false = box12077_6_gram18_left := by decide +kernel

private def box12077_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram18_run0 0 0 10 11 (-159796477886777) true).map Grid.toRows)
private def box12077_6_gram18_right : Option (Grid 12) := box12077_6_gram18_rightRows.map Grid.ofRows
private theorem box12077_6_gram18_right_eq : splitChild? row12077Orientation.signs box12077_6_gram18_run0 0 0 10 11 (-159796477886777) true = box12077_6_gram18_right := by decide +kernel

private def box12077_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram18_left.bind (run row12077Orientation.signs 4 0xa3b7b3a7a3b7b3a7))).map Grid.toRows)
private def box12077_6_gram19_run0 : Option (Grid 12) := box12077_6_gram19_run0Rows.map Grid.ofRows
private theorem box12077_6_gram19_run0_eq : (box12077_6_gram18_left.bind (run row12077Orientation.signs 4 0xa3b7b3a7a3b7b3a7)) = box12077_6_gram19_run0 := by decide +kernel

private theorem box12077_6_gram19_run : box12077_6_gram18_left.bind (run row12077Orientation.signs 4 0xa3b7b3a7a3b7b3a7) = box12077_6_gram19_run0 :=
  box12077_6_gram19_run0_eq

private def box12077_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram19_run0 0 0 8 10 (-89930292986378) false).map Grid.toRows)
private def box12077_6_gram19_left : Option (Grid 12) := box12077_6_gram19_leftRows.map Grid.ofRows
private theorem box12077_6_gram19_left_eq : splitChild? row12077Orientation.signs box12077_6_gram19_run0 0 0 8 10 (-89930292986378) false = box12077_6_gram19_left := by decide +kernel

private def box12077_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram19_run0 0 0 8 10 (-89930292986378) true).map Grid.toRows)
private def box12077_6_gram19_right : Option (Grid 12) := box12077_6_gram19_rightRows.map Grid.ofRows
private theorem box12077_6_gram19_right_eq : splitChild? row12077Orientation.signs box12077_6_gram19_run0 0 0 8 10 (-89930292986378) true = box12077_6_gram19_right := by decide +kernel

private def box12077_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram19_left.bind (run row12077Orientation.signs 2 0x84a5a285))).map Grid.toRows)
private def box12077_6_gram20_run0 : Option (Grid 12) := box12077_6_gram20_run0Rows.map Grid.ofRows
private theorem box12077_6_gram20_run0_eq : (box12077_6_gram19_left.bind (run row12077Orientation.signs 2 0x84a5a285)) = box12077_6_gram20_run0 := by decide +kernel

private theorem box12077_6_gram20_run : box12077_6_gram19_left.bind (run row12077Orientation.signs 2 0x84a5a285) = box12077_6_gram20_run0 :=
  box12077_6_gram20_run0_eq

private def box12077_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram20_run0 0 0 10 11 (-183085206186910) false).map Grid.toRows)
private def box12077_6_gram20_left : Option (Grid 12) := box12077_6_gram20_leftRows.map Grid.ofRows
private theorem box12077_6_gram20_left_eq : splitChild? row12077Orientation.signs box12077_6_gram20_run0 0 0 10 11 (-183085206186910) false = box12077_6_gram20_left := by decide +kernel

private def box12077_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram20_run0 0 0 10 11 (-183085206186910) true).map Grid.toRows)
private def box12077_6_gram20_right : Option (Grid 12) := box12077_6_gram20_rightRows.map Grid.ofRows
private theorem box12077_6_gram20_right_eq : splitChild? row12077Orientation.signs box12077_6_gram20_run0 0 0 10 11 (-183085206186910) true = box12077_6_gram20_right := by decide +kernel

private def box12077_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram20_left.bind (run row12077Orientation.signs 5 0x97ba74baa9b8b4a8a9b7))).map Grid.toRows)
private def box12077_6_gram21_run0 : Option (Grid 12) := box12077_6_gram21_run0Rows.map Grid.ofRows
private theorem box12077_6_gram21_run0_eq : (box12077_6_gram20_left.bind (run row12077Orientation.signs 5 0x97ba74baa9b8b4a8a9b7)) = box12077_6_gram21_run0 := by decide +kernel

private theorem box12077_6_gram21_run : box12077_6_gram20_left.bind (run row12077Orientation.signs 5 0x97ba74baa9b8b4a8a9b7) = box12077_6_gram21_run0 :=
  box12077_6_gram21_run0_eq

private def box12077_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram21_run0 0 0 8 10 (-101574657136445) false).map Grid.toRows)
private def box12077_6_gram21_left : Option (Grid 12) := box12077_6_gram21_leftRows.map Grid.ofRows
private theorem box12077_6_gram21_left_eq : splitChild? row12077Orientation.signs box12077_6_gram21_run0 0 0 8 10 (-101574657136445) false = box12077_6_gram21_left := by decide +kernel

private def box12077_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram21_run0 0 0 8 10 (-101574657136445) true).map Grid.toRows)
private def box12077_6_gram21_right : Option (Grid 12) := box12077_6_gram21_rightRows.map Grid.ofRows
private theorem box12077_6_gram21_right_eq : splitChild? row12077Orientation.signs box12077_6_gram21_run0 0 0 8 10 (-101574657136445) true = box12077_6_gram21_right := by decide +kernel

private def box12077_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram21_left.bind (run row12077Orientation.signs 32 0x50b3b063506260323260b32063b853b860b8b3a7b0a780a7b085a085a3645062432070a8b2864286b2958295a0856084a07350624031432095b865b8a0b8b5a843a6b5864286b08460847064403165a8a3b7b3a743a682a665a3a6b876b853a8a3b7b3a787baa6b984b9b4a9a9b8a3b8a9b7))).map Grid.toRows)
private def box12077_6_gram22_run0 : Option (Grid 12) := box12077_6_gram22_run0Rows.map Grid.ofRows
private theorem box12077_6_gram22_run0_eq : (box12077_6_gram21_left.bind (run row12077Orientation.signs 32 0x50b3b063506260323260b32063b853b860b8b3a7b0a780a7b085a085a3645062432070a8b2864286b2958295a0856084a07350624031432095b865b8a0b8b5a843a6b5864286b08460847064403165a8a3b7b3a743a682a665a3a6b876b853a8a3b7b3a787baa6b984b9b4a9a9b8a3b8a9b7)) = box12077_6_gram22_run0 := by decide +kernel

private def box12077_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram22_run0.bind (run row12077Orientation.signs 25 0x50b3b063506260323260b32063b853b860b8b3a7b0a780a7b085a085a3645062432070a8b2864286b2958295a0856084a073))).map Grid.toRows)
private def box12077_6_gram22_run32 : Option (Grid 12) := box12077_6_gram22_run32Rows.map Grid.ofRows
private theorem box12077_6_gram22_run32_eq : (box12077_6_gram22_run0.bind (run row12077Orientation.signs 25 0x50b3b063506260323260b32063b853b860b8b3a7b0a780a7b085a085a3645062432070a8b2864286b2958295a0856084a073)) = box12077_6_gram22_run32 := by decide +kernel

private theorem box12077_6_gram22_run : box12077_6_gram21_left.bind (run row12077Orientation.signs 57 0x50b3b063506260323260b32063b853b860b8b3a7b0a780a7b085a085a3645062432070a8b2864286b2958295a0856084a07350624031432095b865b8a0b8b5a843a6b5864286b08460847064403165a8a3b7b3a743a682a665a3a6b876b853a8a3b7b3a787baa6b984b9b4a9a9b8a3b8a9b7) = box12077_6_gram22_run32 :=
  run_from_eq row12077Orientation.signs 32 25 0x50b3b063506260323260b32063b853b860b8b3a7b0a780a7b085a085a3645062432070a8b2864286b2958295a0856084a07350624031432095b865b8a0b8b5a843a6b5864286b08460847064403165a8a3b7b3a743a682a665a3a6b876b853a8a3b7b3a787baa6b984b9b4a9a9b8a3b8a9b7 box12077_6_gram22_run0_eq (box12077_6_gram22_run32_eq)

def box12077_6_gram22 : Tree 12 := .close 57 0x50b3b063506260323260b32063b853b860b8b3a7b0a780a7b085a085a3645062432070a8b2864286b2958295a0856084a07350624031432095b865b8a0b8b5a843a6b5864286b08460847064403165a8a3b7b3a743a682a665a3a6b876b853a8a3b7b3a787baa6b984b9b4a9a9b8a3b8a9b7
private theorem box12077_6_gram22_checked : box12077_6_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram22_run (by decide +kernel)

private def box12077_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram21_right.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a9b7))).map Grid.toRows)
private def box12077_6_gram23_run0 : Option (Grid 12) := box12077_6_gram23_run0Rows.map Grid.ofRows
private theorem box12077_6_gram23_run0_eq : (box12077_6_gram21_right.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a9b7)) = box12077_6_gram23_run0 := by decide +kernel

private theorem box12077_6_gram23_run : box12077_6_gram21_right.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a9b7) = box12077_6_gram23_run0 :=
  box12077_6_gram23_run0_eq

private def box12077_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram23_run0 0 0 10 11 (-194729570336977) false).map Grid.toRows)
private def box12077_6_gram23_left : Option (Grid 12) := box12077_6_gram23_leftRows.map Grid.ofRows
private theorem box12077_6_gram23_left_eq : splitChild? row12077Orientation.signs box12077_6_gram23_run0 0 0 10 11 (-194729570336977) false = box12077_6_gram23_left := by decide +kernel

private def box12077_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram23_run0 0 0 10 11 (-194729570336977) true).map Grid.toRows)
private def box12077_6_gram23_right : Option (Grid 12) := box12077_6_gram23_rightRows.map Grid.ofRows
private theorem box12077_6_gram23_right_eq : splitChild? row12077Orientation.signs box12077_6_gram23_run0 0 0 10 11 (-194729570336977) true = box12077_6_gram23_right := by decide +kernel

private def box12077_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram23_left.bind (run row12077Orientation.signs 15 0xa196918661a4a194819461949174917297ba74ba84b9b4a972a9a9b8a6b8))).map Grid.toRows)
private def box12077_6_gram24_run0 : Option (Grid 12) := box12077_6_gram24_run0Rows.map Grid.ofRows
private theorem box12077_6_gram24_run0_eq : (box12077_6_gram23_left.bind (run row12077Orientation.signs 15 0xa196918661a4a194819461949174917297ba74ba84b9b4a972a9a9b8a6b8)) = box12077_6_gram24_run0 := by decide +kernel

private theorem box12077_6_gram24_run : box12077_6_gram23_left.bind (run row12077Orientation.signs 15 0xa196918661a4a194819461949174917297ba74ba84b9b4a972a9a9b8a6b8) = box12077_6_gram24_run0 :=
  box12077_6_gram24_run0_eq

def box12077_6_gram24 : Tree 12 := .close 15 0xa196918661a4a194819461949174917297ba74ba84b9b4a972a9a9b8a6b8
private theorem box12077_6_gram24_checked : box12077_6_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram24_run (by decide +kernel)

private def box12077_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram23_right.bind (run row12077Orientation.signs 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8))).map Grid.toRows)
private def box12077_6_gram25_run0 : Option (Grid 12) := box12077_6_gram25_run0Rows.map Grid.ofRows
private theorem box12077_6_gram25_run0_eq : (box12077_6_gram23_right.bind (run row12077Orientation.signs 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8)) = box12077_6_gram25_run0 := by decide +kernel

private theorem box12077_6_gram25_run : box12077_6_gram23_right.bind (run row12077Orientation.signs 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8) = box12077_6_gram25_run0 :=
  box12077_6_gram25_run0_eq

def box12077_6_gram25 : Tree 12 := .close 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8
private theorem box12077_6_gram25_checked : box12077_6_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram25_run (by decide +kernel)

def box12077_6_gram23 : Tree 12 := .split 7 0x729575a897ba87baa6b9a9b8a9b7 10 11 (-194729570336977) box12077_6_gram24 box12077_6_gram25
private theorem box12077_6_gram23_checked : box12077_6_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram23_run box12077_6_gram23_left_eq box12077_6_gram23_right_eq box12077_6_gram24_checked box12077_6_gram25_checked

def box12077_6_gram21 : Tree 12 := .split 5 0x97ba74baa9b8b4a8a9b7 8 10 (-101574657136445) box12077_6_gram22 box12077_6_gram23
private theorem box12077_6_gram21_checked : box12077_6_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram21_run box12077_6_gram21_left_eq box12077_6_gram21_right_eq box12077_6_gram22_checked box12077_6_gram23_checked

private def box12077_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram20_right.bind (run row12077Orientation.signs 32 0x312032b8b3a721977295a38575835362321021972130321072a972a8219792b682b6b2957295a28572a992b682b6b286b295829595b865b8b5a8b58665a8658282a6a6b897ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram26_run0 : Option (Grid 12) := box12077_6_gram26_run0Rows.map Grid.ofRows
private theorem box12077_6_gram26_run0_eq : (box12077_6_gram20_right.bind (run row12077Orientation.signs 32 0x312032b8b3a721977295a38575835362321021972130321072a972a8219792b682b6b2957295a28572a992b682b6b286b295829595b865b8b5a8b58665a8658282a6a6b897ba87baa6b9a9b8)) = box12077_6_gram26_run0 := by decide +kernel

private def box12077_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram26_run0.bind (run row12077Orientation.signs 6 0x312032b8b3a721977295a385))).map Grid.toRows)
private def box12077_6_gram26_run32 : Option (Grid 12) := box12077_6_gram26_run32Rows.map Grid.ofRows
private theorem box12077_6_gram26_run32_eq : (box12077_6_gram26_run0.bind (run row12077Orientation.signs 6 0x312032b8b3a721977295a385)) = box12077_6_gram26_run32 := by decide +kernel

private theorem box12077_6_gram26_run : box12077_6_gram20_right.bind (run row12077Orientation.signs 38 0x312032b8b3a721977295a38575835362321021972130321072a972a8219792b682b6b2957295a28572a992b682b6b286b295829595b865b8b5a8b58665a8658282a6a6b897ba87baa6b9a9b8) = box12077_6_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 6 0x312032b8b3a721977295a38575835362321021972130321072a972a8219792b682b6b2957295a28572a992b682b6b286b295829595b865b8b5a8b58665a8658282a6a6b897ba87baa6b9a9b8 box12077_6_gram26_run0_eq (box12077_6_gram26_run32_eq)

def box12077_6_gram26 : Tree 12 := .close 38 0x312032b8b3a721977295a38575835362321021972130321072a972a8219792b682b6b2957295a28572a992b682b6b286b295829595b865b8b5a8b58665a8658282a6a6b897ba87baa6b9a9b8
private theorem box12077_6_gram26_checked : box12077_6_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram26_run (by decide +kernel)

def box12077_6_gram20 : Tree 12 := .split 2 0x84a5a285 10 11 (-183085206186910) box12077_6_gram21 box12077_6_gram26
private theorem box12077_6_gram20_checked : box12077_6_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram20_run box12077_6_gram20_left_eq box12077_6_gram20_right_eq box12077_6_gram21_checked box12077_6_gram26_checked

private theorem box12077_6_gram27_run : box12077_6_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_6_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_6_gram19_right

private def box12077_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram19_right 0 0 10 11 (-183085206186910) false).map Grid.toRows)
private def box12077_6_gram27_left : Option (Grid 12) := box12077_6_gram27_leftRows.map Grid.ofRows
private theorem box12077_6_gram27_left_eq : splitChild? row12077Orientation.signs box12077_6_gram19_right 0 0 10 11 (-183085206186910) false = box12077_6_gram27_left := by decide +kernel

private def box12077_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram19_right 0 0 10 11 (-183085206186910) true).map Grid.toRows)
private def box12077_6_gram27_right : Option (Grid 12) := box12077_6_gram27_rightRows.map Grid.ofRows
private theorem box12077_6_gram27_right_eq : splitChild? row12077Orientation.signs box12077_6_gram19_right 0 0 10 11 (-183085206186910) true = box12077_6_gram27_right := by decide +kernel

private def box12077_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_6_gram28_run0 : Option (Grid 12) := box12077_6_gram28_run0Rows.map Grid.ofRows
private theorem box12077_6_gram28_run0_eq : (box12077_6_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_6_gram28_run0 := by decide +kernel

private theorem box12077_6_gram28_run : box12077_6_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_6_gram28_run0 :=
  box12077_6_gram28_run0_eq

private def box12077_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram28_run0 0 0 8 10 (-78285928836312) false).map Grid.toRows)
private def box12077_6_gram28_left : Option (Grid 12) := box12077_6_gram28_leftRows.map Grid.ofRows
private theorem box12077_6_gram28_left_eq : splitChild? row12077Orientation.signs box12077_6_gram28_run0 0 0 8 10 (-78285928836312) false = box12077_6_gram28_left := by decide +kernel

private def box12077_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram28_run0 0 0 8 10 (-78285928836312) true).map Grid.toRows)
private def box12077_6_gram28_right : Option (Grid 12) := box12077_6_gram28_rightRows.map Grid.ofRows
private theorem box12077_6_gram28_right_eq : splitChild? row12077Orientation.signs box12077_6_gram28_run0 0 0 8 10 (-78285928836312) true = box12077_6_gram28_right := by decide +kernel

private def box12077_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram28_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram29_run0 : Option (Grid 12) := box12077_6_gram29_run0Rows.map Grid.ofRows
private theorem box12077_6_gram29_run0_eq : (box12077_6_gram28_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8)) = box12077_6_gram29_run0 := by decide +kernel

private theorem box12077_6_gram29_run : box12077_6_gram28_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8) = box12077_6_gram29_run0 :=
  box12077_6_gram29_run0_eq

private def box12077_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram29_run0 0 0 10 11 (-194729570336977) false).map Grid.toRows)
private def box12077_6_gram29_left : Option (Grid 12) := box12077_6_gram29_leftRows.map Grid.ofRows
private theorem box12077_6_gram29_left_eq : splitChild? row12077Orientation.signs box12077_6_gram29_run0 0 0 10 11 (-194729570336977) false = box12077_6_gram29_left := by decide +kernel

private def box12077_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram29_run0 0 0 10 11 (-194729570336977) true).map Grid.toRows)
private def box12077_6_gram29_right : Option (Grid 12) := box12077_6_gram29_rightRows.map Grid.ofRows
private theorem box12077_6_gram29_right_eq : splitChild? row12077Orientation.signs box12077_6_gram29_run0 0 0 10 11 (-194729570336977) true = box12077_6_gram29_right := by decide +kernel

private def box12077_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram29_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_6_gram30_run0 : Option (Grid 12) := box12077_6_gram30_run0Rows.map Grid.ofRows
private theorem box12077_6_gram30_run0_eq : (box12077_6_gram29_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8)) = box12077_6_gram30_run0 := by decide +kernel

private theorem box12077_6_gram30_run : box12077_6_gram29_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8) = box12077_6_gram30_run0 :=
  box12077_6_gram30_run0_eq

def box12077_6_gram30 : Tree 12 := .close 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8
private theorem box12077_6_gram30_checked : box12077_6_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram30_run (by decide +kernel)

private def box12077_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram29_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_6_gram31_run0 : Option (Grid 12) := box12077_6_gram31_run0Rows.map Grid.ofRows
private theorem box12077_6_gram31_run0_eq : (box12077_6_gram29_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8)) = box12077_6_gram31_run0 := by decide +kernel

private theorem box12077_6_gram31_run : box12077_6_gram29_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8) = box12077_6_gram31_run0 :=
  box12077_6_gram31_run0_eq

def box12077_6_gram31 : Tree 12 := .close 9 0x719661a4a1946194917497ba74bab4a9a9b8
private theorem box12077_6_gram31_checked : box12077_6_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram31_run (by decide +kernel)

def box12077_6_gram29 : Tree 12 := .split 4 0x76b887baa6b9a9b8 10 11 (-194729570336977) box12077_6_gram30 box12077_6_gram31
private theorem box12077_6_gram29_checked : box12077_6_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram29_run box12077_6_gram29_left_eq box12077_6_gram29_right_eq box12077_6_gram30_checked box12077_6_gram31_checked

private def box12077_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram28_right.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram32_run0 : Option (Grid 12) := box12077_6_gram32_run0Rows.map Grid.ofRows
private theorem box12077_6_gram32_run0_eq : (box12077_6_gram28_right.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8)) = box12077_6_gram32_run0 := by decide +kernel

private theorem box12077_6_gram32_run : box12077_6_gram28_right.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8) = box12077_6_gram32_run0 :=
  box12077_6_gram32_run0_eq

private def box12077_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram32_run0 0 0 10 11 (-194729570336977) false).map Grid.toRows)
private def box12077_6_gram32_left : Option (Grid 12) := box12077_6_gram32_leftRows.map Grid.ofRows
private theorem box12077_6_gram32_left_eq : splitChild? row12077Orientation.signs box12077_6_gram32_run0 0 0 10 11 (-194729570336977) false = box12077_6_gram32_left := by decide +kernel

private def box12077_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram32_run0 0 0 10 11 (-194729570336977) true).map Grid.toRows)
private def box12077_6_gram32_right : Option (Grid 12) := box12077_6_gram32_rightRows.map Grid.ofRows
private theorem box12077_6_gram32_right_eq : splitChild? row12077Orientation.signs box12077_6_gram32_run0 0 0 10 11 (-194729570336977) true = box12077_6_gram32_right := by decide +kernel

private def box12077_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_6_gram33_run0 : Option (Grid 12) := box12077_6_gram33_run0Rows.map Grid.ofRows
private theorem box12077_6_gram33_run0_eq : (box12077_6_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8)) = box12077_6_gram33_run0 := by decide +kernel

private theorem box12077_6_gram33_run : box12077_6_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8) = box12077_6_gram33_run0 :=
  box12077_6_gram33_run0_eq

def box12077_6_gram33 : Tree 12 := .close 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8
private theorem box12077_6_gram33_checked : box12077_6_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram33_run (by decide +kernel)

private def box12077_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram32_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_6_gram34_run0 : Option (Grid 12) := box12077_6_gram34_run0Rows.map Grid.ofRows
private theorem box12077_6_gram34_run0_eq : (box12077_6_gram32_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8)) = box12077_6_gram34_run0 := by decide +kernel

private theorem box12077_6_gram34_run : box12077_6_gram32_right.bind (run row12077Orientation.signs 9 0x719661a4a1946194917497ba74bab4a9a9b8) = box12077_6_gram34_run0 :=
  box12077_6_gram34_run0_eq

def box12077_6_gram34 : Tree 12 := .close 9 0x719661a4a1946194917497ba74bab4a9a9b8
private theorem box12077_6_gram34_checked : box12077_6_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram34_run (by decide +kernel)

def box12077_6_gram32 : Tree 12 := .split 4 0x76b887baa6b9a9b8 10 11 (-194729570336977) box12077_6_gram33 box12077_6_gram34
private theorem box12077_6_gram32_checked : box12077_6_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram32_run box12077_6_gram32_left_eq box12077_6_gram32_right_eq box12077_6_gram33_checked box12077_6_gram34_checked

def box12077_6_gram28 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-78285928836312) box12077_6_gram29 box12077_6_gram32
private theorem box12077_6_gram28_checked : box12077_6_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram28_run box12077_6_gram28_left_eq box12077_6_gram28_right_eq box12077_6_gram29_checked box12077_6_gram32_checked

private def box12077_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram27_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram35_run0 : Option (Grid 12) := box12077_6_gram35_run0Rows.map Grid.ofRows
private theorem box12077_6_gram35_run0_eq : (box12077_6_gram27_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8)) = box12077_6_gram35_run0 := by decide +kernel

private theorem box12077_6_gram35_run : box12077_6_gram27_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8) = box12077_6_gram35_run0 :=
  box12077_6_gram35_run0_eq

private def box12077_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram35_run0 0 0 8 10 (-78285928836312) false).map Grid.toRows)
private def box12077_6_gram35_left : Option (Grid 12) := box12077_6_gram35_leftRows.map Grid.ofRows
private theorem box12077_6_gram35_left_eq : splitChild? row12077Orientation.signs box12077_6_gram35_run0 0 0 8 10 (-78285928836312) false = box12077_6_gram35_left := by decide +kernel

private def box12077_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram35_run0 0 0 8 10 (-78285928836312) true).map Grid.toRows)
private def box12077_6_gram35_right : Option (Grid 12) := box12077_6_gram35_rightRows.map Grid.ofRows
private theorem box12077_6_gram35_right_eq : splitChild? row12077Orientation.signs box12077_6_gram35_run0 0 0 8 10 (-78285928836312) true = box12077_6_gram35_right := by decide +kernel

private def box12077_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram35_left.bind (run row12077Orientation.signs 32 0xa1b7b1a7b1a6b1a4a1947194917261302130321072a963a872a8219792b6b286a376b29582957295a685a285826572a995b865b876a8b5a8b5a7a387658297ba87ba74bab4a9a9b8a6b875a882a6a285))).map Grid.toRows)
private def box12077_6_gram36_run0 : Option (Grid 12) := box12077_6_gram36_run0Rows.map Grid.ofRows
private theorem box12077_6_gram36_run0_eq : (box12077_6_gram35_left.bind (run row12077Orientation.signs 32 0xa1b7b1a7b1a6b1a4a1947194917261302130321072a963a872a8219792b6b286a376b29582957295a685a285826572a995b865b876a8b5a8b5a7a387658297ba87ba74bab4a9a9b8a6b875a882a6a285)) = box12077_6_gram36_run0 := by decide +kernel

private def box12077_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram36_run0.bind (run row12077Orientation.signs 8 0xa1b7b1a7b1a6b1a4a194719491726130))).map Grid.toRows)
private def box12077_6_gram36_run32 : Option (Grid 12) := box12077_6_gram36_run32Rows.map Grid.ofRows
private theorem box12077_6_gram36_run32_eq : (box12077_6_gram36_run0.bind (run row12077Orientation.signs 8 0xa1b7b1a7b1a6b1a4a194719491726130)) = box12077_6_gram36_run32 := by decide +kernel

private theorem box12077_6_gram36_run : box12077_6_gram35_left.bind (run row12077Orientation.signs 40 0xa1b7b1a7b1a6b1a4a1947194917261302130321072a963a872a8219792b6b286a376b29582957295a685a285826572a995b865b876a8b5a8b5a7a387658297ba87ba74bab4a9a9b8a6b875a882a6a285) = box12077_6_gram36_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0xa1b7b1a7b1a6b1a4a1947194917261302130321072a963a872a8219792b6b286a376b29582957295a685a285826572a995b865b876a8b5a8b5a7a387658297ba87ba74bab4a9a9b8a6b875a882a6a285 box12077_6_gram36_run0_eq (box12077_6_gram36_run32_eq)

def box12077_6_gram36 : Tree 12 := .close 40 0xa1b7b1a7b1a6b1a4a1947194917261302130321072a963a872a8219792b6b286a376b29582957295a685a285826572a995b865b876a8b5a8b5a7a387658297ba87ba74bab4a9a9b8a6b875a882a6a285
private theorem box12077_6_gram36_checked : box12077_6_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram36_run (by decide +kernel)

private def box12077_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram35_right.bind (run row12077Orientation.signs 32 0x917661b5b195b1a491a461a4a194a183518381635163917253622130321065b8a3b7b3a7219792b6b286b295829572956174613065b995b876a8b5a875a8b3a863a853a8b5a7a38787a682a691a497ba87ba74bab4a9a9b8a6b876a875a8))).map Grid.toRows)
private def box12077_6_gram37_run0 : Option (Grid 12) := box12077_6_gram37_run0Rows.map Grid.ofRows
private theorem box12077_6_gram37_run0_eq : (box12077_6_gram35_right.bind (run row12077Orientation.signs 32 0x917661b5b195b1a491a461a4a194a183518381635163917253622130321065b8a3b7b3a7219792b6b286b295829572956174613065b995b876a8b5a875a8b3a863a853a8b5a7a38787a682a691a497ba87ba74bab4a9a9b8a6b876a875a8)) = box12077_6_gram37_run0 := by decide +kernel

private def box12077_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram37_run0.bind (run row12077Orientation.signs 15 0x917661b5b195b1a491a461a4a194a1835183816351639172536221303210))).map Grid.toRows)
private def box12077_6_gram37_run32 : Option (Grid 12) := box12077_6_gram37_run32Rows.map Grid.ofRows
private theorem box12077_6_gram37_run32_eq : (box12077_6_gram37_run0.bind (run row12077Orientation.signs 15 0x917661b5b195b1a491a461a4a194a1835183816351639172536221303210)) = box12077_6_gram37_run32 := by decide +kernel

private theorem box12077_6_gram37_run : box12077_6_gram35_right.bind (run row12077Orientation.signs 47 0x917661b5b195b1a491a461a4a194a183518381635163917253622130321065b8a3b7b3a7219792b6b286b295829572956174613065b995b876a8b5a875a8b3a863a853a8b5a7a38787a682a691a497ba87ba74bab4a9a9b8a6b876a875a8) = box12077_6_gram37_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x917661b5b195b1a491a461a4a194a183518381635163917253622130321065b8a3b7b3a7219792b6b286b295829572956174613065b995b876a8b5a875a8b3a863a853a8b5a7a38787a682a691a497ba87ba74bab4a9a9b8a6b876a875a8 box12077_6_gram37_run0_eq (box12077_6_gram37_run32_eq)

def box12077_6_gram37 : Tree 12 := .close 47 0x917661b5b195b1a491a461a4a194a183518381635163917253622130321065b8a3b7b3a7219792b6b286b295829572956174613065b995b876a8b5a875a8b3a863a853a8b5a7a38787a682a691a497ba87ba74bab4a9a9b8a6b876a875a8
private theorem box12077_6_gram37_checked : box12077_6_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram37_run (by decide +kernel)

def box12077_6_gram35 : Tree 12 := .split 4 0xa6b887baa6b9a9b8 8 10 (-78285928836312) box12077_6_gram36 box12077_6_gram37
private theorem box12077_6_gram35_checked : box12077_6_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram35_run box12077_6_gram35_left_eq box12077_6_gram35_right_eq box12077_6_gram36_checked box12077_6_gram37_checked

def box12077_6_gram27 : Tree 12 := .split 0 0x0 10 11 (-183085206186910) box12077_6_gram28 box12077_6_gram35
private theorem box12077_6_gram27_checked : box12077_6_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram27_run box12077_6_gram27_left_eq box12077_6_gram27_right_eq box12077_6_gram28_checked box12077_6_gram35_checked

def box12077_6_gram19 : Tree 12 := .split 4 0xa3b7b3a7a3b7b3a7 8 10 (-89930292986378) box12077_6_gram20 box12077_6_gram27
private theorem box12077_6_gram19_checked : box12077_6_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram19_run box12077_6_gram19_left_eq box12077_6_gram19_right_eq box12077_6_gram20_checked box12077_6_gram27_checked

private def box12077_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_6_gram38_run0 : Option (Grid 12) := box12077_6_gram38_run0Rows.map Grid.ofRows
private theorem box12077_6_gram38_run0_eq : (box12077_6_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_6_gram38_run0 := by decide +kernel

private theorem box12077_6_gram38_run : box12077_6_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_6_gram38_run0 :=
  box12077_6_gram38_run0_eq

private def box12077_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram38_run0 0 0 8 10 (-89930292986378) false).map Grid.toRows)
private def box12077_6_gram38_left : Option (Grid 12) := box12077_6_gram38_leftRows.map Grid.ofRows
private theorem box12077_6_gram38_left_eq : splitChild? row12077Orientation.signs box12077_6_gram38_run0 0 0 8 10 (-89930292986378) false = box12077_6_gram38_left := by decide +kernel

private def box12077_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram38_run0 0 0 8 10 (-89930292986378) true).map Grid.toRows)
private def box12077_6_gram38_right : Option (Grid 12) := box12077_6_gram38_rightRows.map Grid.ofRows
private theorem box12077_6_gram38_right_eq : splitChild? row12077Orientation.signs box12077_6_gram38_run0 0 0 8 10 (-89930292986378) true = box12077_6_gram38_right := by decide +kernel

private def box12077_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram38_left.bind (run row12077Orientation.signs 12 0xb5a8a8b6ba86b586a685a8b6ba86a685658282a6a685a285))).map Grid.toRows)
private def box12077_6_gram39_run0 : Option (Grid 12) := box12077_6_gram39_run0Rows.map Grid.ofRows
private theorem box12077_6_gram39_run0_eq : (box12077_6_gram38_left.bind (run row12077Orientation.signs 12 0xb5a8a8b6ba86b586a685a8b6ba86a685658282a6a685a285)) = box12077_6_gram39_run0 := by decide +kernel

private theorem box12077_6_gram39_run : box12077_6_gram38_left.bind (run row12077Orientation.signs 12 0xb5a8a8b6ba86b586a685a8b6ba86a685658282a6a685a285) = box12077_6_gram39_run0 :=
  box12077_6_gram39_run0_eq

def box12077_6_gram39 : Tree 12 := .close 12 0xb5a8a8b6ba86b586a685a8b6ba86a685658282a6a685a285
private theorem box12077_6_gram39_checked : box12077_6_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram39_run (by decide +kernel)

private def box12077_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram38_right.bind (run row12077Orientation.signs 32 0x917691a461a4a194617461a276a86198a1b791a781a761a787a6a986a685a285b1a4a194917297ba87ba74bab4a972a9a9b8a6b872a892b682b687a6a986b286a286a8b5b2958295ba8595b876a8b5a8b173b56297ba87ba65a8ba86b586b286a6856582b3a782a6a286a376a6b8))).map Grid.toRows)
private def box12077_6_gram40_run0 : Option (Grid 12) := box12077_6_gram40_run0Rows.map Grid.ofRows
private theorem box12077_6_gram40_run0_eq : (box12077_6_gram38_right.bind (run row12077Orientation.signs 32 0x917691a461a4a194617461a276a86198a1b791a781a761a787a6a986a685a285b1a4a194917297ba87ba74bab4a972a9a9b8a6b872a892b682b687a6a986b286a286a8b5b2958295ba8595b876a8b5a8b173b56297ba87ba65a8ba86b586b286a6856582b3a782a6a286a376a6b8)) = box12077_6_gram40_run0 := by decide +kernel

private def box12077_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram40_run0.bind (run row12077Orientation.signs 23 0x917691a461a4a194617461a276a86198a1b791a781a761a787a6a986a685a285b1a4a194917297ba87ba74bab4a9))).map Grid.toRows)
private def box12077_6_gram40_run32 : Option (Grid 12) := box12077_6_gram40_run32Rows.map Grid.ofRows
private theorem box12077_6_gram40_run32_eq : (box12077_6_gram40_run0.bind (run row12077Orientation.signs 23 0x917691a461a4a194617461a276a86198a1b791a781a761a787a6a986a685a285b1a4a194917297ba87ba74bab4a9)) = box12077_6_gram40_run32 := by decide +kernel

private theorem box12077_6_gram40_run : box12077_6_gram38_right.bind (run row12077Orientation.signs 55 0x917691a461a4a194617461a276a86198a1b791a781a761a787a6a986a685a285b1a4a194917297ba87ba74bab4a972a9a9b8a6b872a892b682b687a6a986b286a286a8b5b2958295ba8595b876a8b5a8b173b56297ba87ba65a8ba86b586b286a6856582b3a782a6a286a376a6b8) = box12077_6_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 23 0x917691a461a4a194617461a276a86198a1b791a781a761a787a6a986a685a285b1a4a194917297ba87ba74bab4a972a9a9b8a6b872a892b682b687a6a986b286a286a8b5b2958295ba8595b876a8b5a8b173b56297ba87ba65a8ba86b586b286a6856582b3a782a6a286a376a6b8 box12077_6_gram40_run0_eq (box12077_6_gram40_run32_eq)

def box12077_6_gram40 : Tree 12 := .close 55 0x917691a461a4a194617461a276a86198a1b791a781a761a787a6a986a685a285b1a4a194917297ba87ba74bab4a972a9a9b8a6b872a892b682b687a6a986b286a286a8b5b2958295ba8595b876a8b5a8b173b56297ba87ba65a8ba86b586b286a6856582b3a782a6a286a376a6b8
private theorem box12077_6_gram40_checked : box12077_6_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram40_run (by decide +kernel)

def box12077_6_gram38 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-89930292986378) box12077_6_gram39 box12077_6_gram40
private theorem box12077_6_gram38_checked : box12077_6_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram38_run box12077_6_gram38_left_eq box12077_6_gram38_right_eq box12077_6_gram39_checked box12077_6_gram40_checked

def box12077_6_gram18 : Tree 12 := .split 1 0xa285 10 11 (-159796477886777) box12077_6_gram19 box12077_6_gram38
private theorem box12077_6_gram18_checked : box12077_6_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram18_run box12077_6_gram18_left_eq box12077_6_gram18_right_eq box12077_6_gram19_checked box12077_6_gram38_checked

private def box12077_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram17_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_6_gram41_run0 : Option (Grid 12) := box12077_6_gram41_run0Rows.map Grid.ofRows
private theorem box12077_6_gram41_run0_eq : (box12077_6_gram17_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_6_gram41_run0 := by decide +kernel

private theorem box12077_6_gram41_run : box12077_6_gram17_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_6_gram41_run0 :=
  box12077_6_gram41_run0_eq

private def box12077_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram41_run0 0 0 10 11 (-159796477886777) false).map Grid.toRows)
private def box12077_6_gram41_left : Option (Grid 12) := box12077_6_gram41_leftRows.map Grid.ofRows
private theorem box12077_6_gram41_left_eq : splitChild? row12077Orientation.signs box12077_6_gram41_run0 0 0 10 11 (-159796477886777) false = box12077_6_gram41_left := by decide +kernel

private def box12077_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram41_run0 0 0 10 11 (-159796477886777) true).map Grid.toRows)
private def box12077_6_gram41_right : Option (Grid 12) := box12077_6_gram41_rightRows.map Grid.ofRows
private theorem box12077_6_gram41_right_eq : splitChild? row12077Orientation.signs box12077_6_gram41_run0 0 0 10 11 (-159796477886777) true = box12077_6_gram41_right := by decide +kernel

private def box12077_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram41_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_6_gram42_run0 : Option (Grid 12) := box12077_6_gram42_run0Rows.map Grid.ofRows
private theorem box12077_6_gram42_run0_eq : (box12077_6_gram41_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_6_gram42_run0 := by decide +kernel

private theorem box12077_6_gram42_run : box12077_6_gram41_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_6_gram42_run0 :=
  box12077_6_gram42_run0_eq

private def box12077_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram42_run0 0 0 8 10 (-43352836386112) false).map Grid.toRows)
private def box12077_6_gram42_left : Option (Grid 12) := box12077_6_gram42_leftRows.map Grid.ofRows
private theorem box12077_6_gram42_left_eq : splitChild? row12077Orientation.signs box12077_6_gram42_run0 0 0 8 10 (-43352836386112) false = box12077_6_gram42_left := by decide +kernel

private def box12077_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram42_run0 0 0 8 10 (-43352836386112) true).map Grid.toRows)
private def box12077_6_gram42_right : Option (Grid 12) := box12077_6_gram42_rightRows.map Grid.ofRows
private theorem box12077_6_gram42_right_eq : splitChild? row12077Orientation.signs box12077_6_gram42_run0 0 0 8 10 (-43352836386112) true = box12077_6_gram42_right := by decide +kernel

private theorem box12077_6_gram43_run : box12077_6_gram42_left.bind (run row12077Orientation.signs 0 0x0) = box12077_6_gram42_left :=
  run_from_zero row12077Orientation.signs 0 box12077_6_gram42_left

private def box12077_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram42_left 0 0 10 11 (-183085206186910) false).map Grid.toRows)
private def box12077_6_gram43_left : Option (Grid 12) := box12077_6_gram43_leftRows.map Grid.ofRows
private theorem box12077_6_gram43_left_eq : splitChild? row12077Orientation.signs box12077_6_gram42_left 0 0 10 11 (-183085206186910) false = box12077_6_gram43_left := by decide +kernel

private def box12077_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram42_left 0 0 10 11 (-183085206186910) true).map Grid.toRows)
private def box12077_6_gram43_right : Option (Grid 12) := box12077_6_gram43_rightRows.map Grid.ofRows
private theorem box12077_6_gram43_right_eq : splitChild? row12077Orientation.signs box12077_6_gram42_left 0 0 10 11 (-183085206186910) true = box12077_6_gram43_right := by decide +kernel

private def box12077_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram43_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_6_gram44_run0 : Option (Grid 12) := box12077_6_gram44_run0Rows.map Grid.ofRows
private theorem box12077_6_gram44_run0_eq : (box12077_6_gram43_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_6_gram44_run0 := by decide +kernel

private theorem box12077_6_gram44_run : box12077_6_gram43_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_6_gram44_run0 :=
  box12077_6_gram44_run0_eq

private def box12077_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram44_run0 0 0 8 10 (-54997200536179) false).map Grid.toRows)
private def box12077_6_gram44_left : Option (Grid 12) := box12077_6_gram44_leftRows.map Grid.ofRows
private theorem box12077_6_gram44_left_eq : splitChild? row12077Orientation.signs box12077_6_gram44_run0 0 0 8 10 (-54997200536179) false = box12077_6_gram44_left := by decide +kernel

private def box12077_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram44_run0 0 0 8 10 (-54997200536179) true).map Grid.toRows)
private def box12077_6_gram44_right : Option (Grid 12) := box12077_6_gram44_rightRows.map Grid.ofRows
private theorem box12077_6_gram44_right_eq : splitChild? row12077Orientation.signs box12077_6_gram44_run0 0 0 8 10 (-54997200536179) true = box12077_6_gram44_right := by decide +kernel

private def box12077_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram44_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram45_run0 : Option (Grid 12) := box12077_6_gram45_run0Rows.map Grid.ofRows
private theorem box12077_6_gram45_run0_eq : (box12077_6_gram44_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8)) = box12077_6_gram45_run0 := by decide +kernel

private theorem box12077_6_gram45_run : box12077_6_gram44_left.bind (run row12077Orientation.signs 4 0x76b887baa6b9a9b8) = box12077_6_gram45_run0 :=
  box12077_6_gram45_run0_eq

private def box12077_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram45_run0 0 0 10 11 (-194729570336977) false).map Grid.toRows)
private def box12077_6_gram45_left : Option (Grid 12) := box12077_6_gram45_leftRows.map Grid.ofRows
private theorem box12077_6_gram45_left_eq : splitChild? row12077Orientation.signs box12077_6_gram45_run0 0 0 10 11 (-194729570336977) false = box12077_6_gram45_left := by decide +kernel

private def box12077_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram45_run0 0 0 10 11 (-194729570336977) true).map Grid.toRows)
private def box12077_6_gram45_right : Option (Grid 12) := box12077_6_gram45_rightRows.map Grid.ofRows
private theorem box12077_6_gram45_right_eq : splitChild? row12077Orientation.signs box12077_6_gram45_run0 0 0 10 11 (-194729570336977) true = box12077_6_gram45_right := by decide +kernel

private def box12077_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram45_left.bind (run row12077Orientation.signs 11 0x719661a4a1946194917497ba74ba64b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_6_gram46_run0 : Option (Grid 12) := box12077_6_gram46_run0Rows.map Grid.ofRows
private theorem box12077_6_gram46_run0_eq : (box12077_6_gram45_left.bind (run row12077Orientation.signs 11 0x719661a4a1946194917497ba74ba64b9b4a9a9b8a6b8)) = box12077_6_gram46_run0 := by decide +kernel

private theorem box12077_6_gram46_run : box12077_6_gram45_left.bind (run row12077Orientation.signs 11 0x719661a4a1946194917497ba74ba64b9b4a9a9b8a6b8) = box12077_6_gram46_run0 :=
  box12077_6_gram46_run0_eq

def box12077_6_gram46 : Tree 12 := .close 11 0x719661a4a1946194917497ba74ba64b9b4a9a9b8a6b8
private theorem box12077_6_gram46_checked : box12077_6_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram46_run (by decide +kernel)

private def box12077_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram45_right.bind (run row12077Orientation.signs 8 0x719676b46194917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_6_gram47_run0 : Option (Grid 12) := box12077_6_gram47_run0Rows.map Grid.ofRows
private theorem box12077_6_gram47_run0_eq : (box12077_6_gram45_right.bind (run row12077Orientation.signs 8 0x719676b46194917497ba74bab4a9a9b8)) = box12077_6_gram47_run0 := by decide +kernel

private theorem box12077_6_gram47_run : box12077_6_gram45_right.bind (run row12077Orientation.signs 8 0x719676b46194917497ba74bab4a9a9b8) = box12077_6_gram47_run0 :=
  box12077_6_gram47_run0_eq

def box12077_6_gram47 : Tree 12 := .close 8 0x719676b46194917497ba74bab4a9a9b8
private theorem box12077_6_gram47_checked : box12077_6_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram47_run (by decide +kernel)

def box12077_6_gram45 : Tree 12 := .split 4 0x76b887baa6b9a9b8 10 11 (-194729570336977) box12077_6_gram46 box12077_6_gram47
private theorem box12077_6_gram45_checked : box12077_6_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram45_run box12077_6_gram45_left_eq box12077_6_gram45_right_eq box12077_6_gram46_checked box12077_6_gram47_checked

private def box12077_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram44_right.bind (run row12077Orientation.signs 29 0x619891b781b7b1a791a761a7b1a4a19491722130321076a82197729591a497bab4a9a9b8a6b8a986a68565b995b8b5a875a8b5a787baa6b875a8))).map Grid.toRows)
private def box12077_6_gram48_run0 : Option (Grid 12) := box12077_6_gram48_run0Rows.map Grid.ofRows
private theorem box12077_6_gram48_run0_eq : (box12077_6_gram44_right.bind (run row12077Orientation.signs 29 0x619891b781b7b1a791a761a7b1a4a19491722130321076a82197729591a497bab4a9a9b8a6b8a986a68565b995b8b5a875a8b5a787baa6b875a8)) = box12077_6_gram48_run0 := by decide +kernel

private theorem box12077_6_gram48_run : box12077_6_gram44_right.bind (run row12077Orientation.signs 29 0x619891b781b7b1a791a761a7b1a4a19491722130321076a82197729591a497bab4a9a9b8a6b8a986a68565b995b8b5a875a8b5a787baa6b875a8) = box12077_6_gram48_run0 :=
  box12077_6_gram48_run0_eq

def box12077_6_gram48 : Tree 12 := .close 29 0x619891b781b7b1a791a761a7b1a4a19491722130321076a82197729591a497bab4a9a9b8a6b8a986a68565b995b8b5a875a8b5a787baa6b875a8
private theorem box12077_6_gram48_checked : box12077_6_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram48_run (by decide +kernel)

def box12077_6_gram44 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-54997200536179) box12077_6_gram45 box12077_6_gram48
private theorem box12077_6_gram44_checked : box12077_6_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram44_run box12077_6_gram44_left_eq box12077_6_gram44_right_eq box12077_6_gram45_checked box12077_6_gram48_checked

private def box12077_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram43_right.bind (run row12077Orientation.signs 32 0x1064406361436043603243614031436032606130431063a860a8a3b7a0b743a6b09690a4b08461747064906260324031326061304310a0b8b3a863a860a8a3b7a0b743a6b08470644031b3a863a8a3b7b3a743a674bab4a9a9b876a8b3a8a38787a6b4a684a6a986a6b876b887baa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram49_run0 : Option (Grid 12) := box12077_6_gram49_run0Rows.map Grid.ofRows
private theorem box12077_6_gram49_run0_eq : (box12077_6_gram43_right.bind (run row12077Orientation.signs 32 0x1064406361436043603243614031436032606130431063a860a8a3b7a0b743a6b09690a4b08461747064906260324031326061304310a0b8b3a863a860a8a3b7a0b743a6b08470644031b3a863a8a3b7b3a743a674bab4a9a9b876a8b3a8a38787a6b4a684a6a986a6b876b887baa6b9a9b8)) = box12077_6_gram49_run0 := by decide +kernel

private def box12077_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram49_run0.bind (run row12077Orientation.signs 25 0x1064406361436043603243614031436032606130431063a860a8a3b7a0b743a6b09690a4b084617470649062603240313260))).map Grid.toRows)
private def box12077_6_gram49_run32 : Option (Grid 12) := box12077_6_gram49_run32Rows.map Grid.ofRows
private theorem box12077_6_gram49_run32_eq : (box12077_6_gram49_run0.bind (run row12077Orientation.signs 25 0x1064406361436043603243614031436032606130431063a860a8a3b7a0b743a6b09690a4b084617470649062603240313260)) = box12077_6_gram49_run32 := by decide +kernel

private theorem box12077_6_gram49_run : box12077_6_gram43_right.bind (run row12077Orientation.signs 57 0x1064406361436043603243614031436032606130431063a860a8a3b7a0b743a6b09690a4b08461747064906260324031326061304310a0b8b3a863a860a8a3b7a0b743a6b08470644031b3a863a8a3b7b3a743a674bab4a9a9b876a8b3a8a38787a6b4a684a6a986a6b876b887baa6b9a9b8) = box12077_6_gram49_run32 :=
  run_from_eq row12077Orientation.signs 32 25 0x1064406361436043603243614031436032606130431063a860a8a3b7a0b743a6b09690a4b08461747064906260324031326061304310a0b8b3a863a860a8a3b7a0b743a6b08470644031b3a863a8a3b7b3a743a674bab4a9a9b876a8b3a8a38787a6b4a684a6a986a6b876b887baa6b9a9b8 box12077_6_gram49_run0_eq (box12077_6_gram49_run32_eq)

def box12077_6_gram49 : Tree 12 := .close 57 0x1064406361436043603243614031436032606130431063a860a8a3b7a0b743a6b09690a4b08461747064906260324031326061304310a0b8b3a863a860a8a3b7a0b743a6b08470644031b3a863a8a3b7b3a743a674bab4a9a9b876a8b3a8a38787a6b4a684a6a986a6b876b887baa6b9a9b8
private theorem box12077_6_gram49_checked : box12077_6_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram49_run (by decide +kernel)

def box12077_6_gram43 : Tree 12 := .split 0 0x0 10 11 (-183085206186910) box12077_6_gram44 box12077_6_gram49
private theorem box12077_6_gram43_checked : box12077_6_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram43_run box12077_6_gram43_left_eq box12077_6_gram43_right_eq box12077_6_gram44_checked box12077_6_gram49_checked

private def box12077_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram42_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_6_gram50_run0 : Option (Grid 12) := box12077_6_gram50_run0Rows.map Grid.ofRows
private theorem box12077_6_gram50_run0_eq : (box12077_6_gram42_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_6_gram50_run0 := by decide +kernel

private theorem box12077_6_gram50_run : box12077_6_gram42_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_6_gram50_run0 :=
  box12077_6_gram50_run0_eq

private def box12077_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram50_run0 0 0 10 11 (-183085206186910) false).map Grid.toRows)
private def box12077_6_gram50_left : Option (Grid 12) := box12077_6_gram50_leftRows.map Grid.ofRows
private theorem box12077_6_gram50_left_eq : splitChild? row12077Orientation.signs box12077_6_gram50_run0 0 0 10 11 (-183085206186910) false = box12077_6_gram50_left := by decide +kernel

private def box12077_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram50_run0 0 0 10 11 (-183085206186910) true).map Grid.toRows)
private def box12077_6_gram50_right : Option (Grid 12) := box12077_6_gram50_rightRows.map Grid.ofRows
private theorem box12077_6_gram50_right_eq : splitChild? row12077Orientation.signs box12077_6_gram50_run0 0 0 10 11 (-183085206186910) true = box12077_6_gram50_right := by decide +kernel

private def box12077_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram50_left.bind (run row12077Orientation.signs 2 0x87a387ba))).map Grid.toRows)
private def box12077_6_gram51_run0 : Option (Grid 12) := box12077_6_gram51_run0Rows.map Grid.ofRows
private theorem box12077_6_gram51_run0_eq : (box12077_6_gram50_left.bind (run row12077Orientation.signs 2 0x87a387ba)) = box12077_6_gram51_run0 := by decide +kernel

private theorem box12077_6_gram51_run : box12077_6_gram50_left.bind (run row12077Orientation.signs 2 0x87a387ba) = box12077_6_gram51_run0 :=
  box12077_6_gram51_run0_eq

private def box12077_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram51_run0 0 0 8 10 (-31708472236045) false).map Grid.toRows)
private def box12077_6_gram51_left : Option (Grid 12) := box12077_6_gram51_leftRows.map Grid.ofRows
private theorem box12077_6_gram51_left_eq : splitChild? row12077Orientation.signs box12077_6_gram51_run0 0 0 8 10 (-31708472236045) false = box12077_6_gram51_left := by decide +kernel

private def box12077_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram51_run0 0 0 8 10 (-31708472236045) true).map Grid.toRows)
private def box12077_6_gram51_right : Option (Grid 12) := box12077_6_gram51_rightRows.map Grid.ofRows
private theorem box12077_6_gram51_right_eq : splitChild? row12077Orientation.signs box12077_6_gram51_run0 0 0 8 10 (-31708472236045) true = box12077_6_gram51_right := by decide +kernel

private def box12077_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram51_left.bind (run row12077Orientation.signs 32 0xb32121303210b3a8b1a8a3b7b3a7b1a781a72197b28672a5a2858265b1a491a4a19487a3917297bab4a9a9b865b8b3a8a3b7a98682957295a68565b997b895b8b5a875a8b3a8b5a7b3a7a38787baa6b875a8))).map Grid.toRows)
private def box12077_6_gram52_run0 : Option (Grid 12) := box12077_6_gram52_run0Rows.map Grid.ofRows
private theorem box12077_6_gram52_run0_eq : (box12077_6_gram51_left.bind (run row12077Orientation.signs 32 0xb32121303210b3a8b1a8a3b7b3a7b1a781a72197b28672a5a2858265b1a491a4a19487a3917297bab4a9a9b865b8b3a8a3b7a98682957295a68565b997b895b8b5a875a8b3a8b5a7b3a7a38787baa6b875a8)) = box12077_6_gram52_run0 := by decide +kernel

private def box12077_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram52_run0.bind (run row12077Orientation.signs 9 0xb32121303210b3a8b1a8a3b7b3a7b1a781a7))).map Grid.toRows)
private def box12077_6_gram52_run32 : Option (Grid 12) := box12077_6_gram52_run32Rows.map Grid.ofRows
private theorem box12077_6_gram52_run32_eq : (box12077_6_gram52_run0.bind (run row12077Orientation.signs 9 0xb32121303210b3a8b1a8a3b7b3a7b1a781a7)) = box12077_6_gram52_run32 := by decide +kernel

private theorem box12077_6_gram52_run : box12077_6_gram51_left.bind (run row12077Orientation.signs 41 0xb32121303210b3a8b1a8a3b7b3a7b1a781a72197b28672a5a2858265b1a491a4a19487a3917297bab4a9a9b865b8b3a8a3b7a98682957295a68565b997b895b8b5a875a8b3a8b5a7b3a7a38787baa6b875a8) = box12077_6_gram52_run32 :=
  run_from_eq row12077Orientation.signs 32 9 0xb32121303210b3a8b1a8a3b7b3a7b1a781a72197b28672a5a2858265b1a491a4a19487a3917297bab4a9a9b865b8b3a8a3b7a98682957295a68565b997b895b8b5a875a8b3a8b5a7b3a7a38787baa6b875a8 box12077_6_gram52_run0_eq (box12077_6_gram52_run32_eq)

def box12077_6_gram52 : Tree 12 := .close 41 0xb32121303210b3a8b1a8a3b7b3a7b1a781a72197b28672a5a2858265b1a491a4a19487a3917297bab4a9a9b865b8b3a8a3b7a98682957295a68565b997b895b8b5a875a8b3a8b5a7b3a7a38787baa6b875a8
private theorem box12077_6_gram52_checked : box12077_6_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram52_run (by decide +kernel)

private def box12077_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram51_right.bind (run row12077Orientation.signs 23 0xa194a18381639132613261302130321093b863a8a3b72197729591a4a19497baa6b9a9b875a8b3a8a38787a5a985))).map Grid.toRows)
private def box12077_6_gram53_run0 : Option (Grid 12) := box12077_6_gram53_run0Rows.map Grid.ofRows
private theorem box12077_6_gram53_run0_eq : (box12077_6_gram51_right.bind (run row12077Orientation.signs 23 0xa194a18381639132613261302130321093b863a8a3b72197729591a4a19497baa6b9a9b875a8b3a8a38787a5a985)) = box12077_6_gram53_run0 := by decide +kernel

private theorem box12077_6_gram53_run : box12077_6_gram51_right.bind (run row12077Orientation.signs 23 0xa194a18381639132613261302130321093b863a8a3b72197729591a4a19497baa6b9a9b875a8b3a8a38787a5a985) = box12077_6_gram53_run0 :=
  box12077_6_gram53_run0_eq

def box12077_6_gram53 : Tree 12 := .close 23 0xa194a18381639132613261302130321093b863a8a3b72197729591a4a19497baa6b9a9b875a8b3a8a38787a5a985
private theorem box12077_6_gram53_checked : box12077_6_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram53_run (by decide +kernel)

def box12077_6_gram51 : Tree 12 := .split 2 0x87a387ba 8 10 (-31708472236045) box12077_6_gram52 box12077_6_gram53
private theorem box12077_6_gram51_checked : box12077_6_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram51_run box12077_6_gram51_left_eq box12077_6_gram51_right_eq box12077_6_gram52_checked box12077_6_gram53_checked

private def box12077_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram50_right.bind (run row12077Orientation.signs 23 0xa074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_6_gram54_run0 : Option (Grid 12) := box12077_6_gram54_run0Rows.map Grid.ofRows
private theorem box12077_6_gram54_run0_eq : (box12077_6_gram50_right.bind (run row12077Orientation.signs 23 0xa074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7)) = box12077_6_gram54_run0 := by decide +kernel

private theorem box12077_6_gram54_run : box12077_6_gram50_right.bind (run row12077Orientation.signs 23 0xa074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7) = box12077_6_gram54_run0 :=
  box12077_6_gram54_run0_eq

def box12077_6_gram54 : Tree 12 := .close 23 0xa074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7
private theorem box12077_6_gram54_checked : box12077_6_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram54_run (by decide +kernel)

def box12077_6_gram50 : Tree 12 := .split 1 0xa085 10 11 (-183085206186910) box12077_6_gram51 box12077_6_gram54
private theorem box12077_6_gram50_checked : box12077_6_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram50_run box12077_6_gram50_left_eq box12077_6_gram50_right_eq box12077_6_gram51_checked box12077_6_gram54_checked

def box12077_6_gram42 : Tree 12 := .split 1 0xa3b7 8 10 (-43352836386112) box12077_6_gram43 box12077_6_gram50
private theorem box12077_6_gram42_checked : box12077_6_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram42_run box12077_6_gram42_left_eq box12077_6_gram42_right_eq box12077_6_gram43_checked box12077_6_gram50_checked

private def box12077_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram41_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8))).map Grid.toRows)
private def box12077_6_gram55_run0 : Option (Grid 12) := box12077_6_gram55_run0Rows.map Grid.ofRows
private theorem box12077_6_gram55_run0_eq : (box12077_6_gram41_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8)) = box12077_6_gram55_run0 := by decide +kernel

private theorem box12077_6_gram55_run : box12077_6_gram41_right.bind (run row12077Orientation.signs 3 0x87baa6b9a9b8) = box12077_6_gram55_run0 :=
  box12077_6_gram55_run0_eq

private def box12077_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram55_run0 0 0 8 10 (-43352836386112) false).map Grid.toRows)
private def box12077_6_gram55_left : Option (Grid 12) := box12077_6_gram55_leftRows.map Grid.ofRows
private theorem box12077_6_gram55_left_eq : splitChild? row12077Orientation.signs box12077_6_gram55_run0 0 0 8 10 (-43352836386112) false = box12077_6_gram55_left := by decide +kernel

private def box12077_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram55_run0 0 0 8 10 (-43352836386112) true).map Grid.toRows)
private def box12077_6_gram55_right : Option (Grid 12) := box12077_6_gram55_rightRows.map Grid.ofRows
private theorem box12077_6_gram55_right_eq : splitChild? row12077Orientation.signs box12077_6_gram55_run0 0 0 8 10 (-43352836386112) true = box12077_6_gram55_right := by decide +kernel

private def box12077_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram55_left.bind (run row12077Orientation.signs 32 0x63a8a3b7608550626052b320b085608550626032326060b8b08560855062603232606085509290b892b690b5b295b08292b682b6b286b2958295b08590858265506295b865b8b5a8b58665a8a68565b865b960a8b5a7a08375a8a37687baa6b8))).map Grid.toRows)
private def box12077_6_gram56_run0 : Option (Grid 12) := box12077_6_gram56_run0Rows.map Grid.ofRows
private theorem box12077_6_gram56_run0_eq : (box12077_6_gram55_left.bind (run row12077Orientation.signs 32 0x63a8a3b7608550626052b320b085608550626032326060b8b08560855062603232606085509290b892b690b5b295b08292b682b6b286b2958295b08590858265506295b865b8b5a8b58665a8a68565b865b960a8b5a7a08375a8a37687baa6b8)) = box12077_6_gram56_run0 := by decide +kernel

private def box12077_6_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram56_run0.bind (run row12077Orientation.signs 16 0x63a8a3b7608550626052b320b085608550626032326060b8b085608550626032))).map Grid.toRows)
private def box12077_6_gram56_run32 : Option (Grid 12) := box12077_6_gram56_run32Rows.map Grid.ofRows
private theorem box12077_6_gram56_run32_eq : (box12077_6_gram56_run0.bind (run row12077Orientation.signs 16 0x63a8a3b7608550626052b320b085608550626032326060b8b085608550626032)) = box12077_6_gram56_run32 := by decide +kernel

private theorem box12077_6_gram56_run : box12077_6_gram55_left.bind (run row12077Orientation.signs 48 0x63a8a3b7608550626052b320b085608550626032326060b8b08560855062603232606085509290b892b690b5b295b08292b682b6b286b2958295b08590858265506295b865b8b5a8b58665a8a68565b865b960a8b5a7a08375a8a37687baa6b8) = box12077_6_gram56_run32 :=
  run_from_eq row12077Orientation.signs 32 16 0x63a8a3b7608550626052b320b085608550626032326060b8b08560855062603232606085509290b892b690b5b295b08292b682b6b286b2958295b08590858265506295b865b8b5a8b58665a8a68565b865b960a8b5a7a08375a8a37687baa6b8 box12077_6_gram56_run0_eq (box12077_6_gram56_run32_eq)

private def box12077_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram56_run32 0 0 10 11 (-136507749586644) false).map Grid.toRows)
private def box12077_6_gram56_left : Option (Grid 12) := box12077_6_gram56_leftRows.map Grid.ofRows
private theorem box12077_6_gram56_left_eq : splitChild? row12077Orientation.signs box12077_6_gram56_run32 0 0 10 11 (-136507749586644) false = box12077_6_gram56_left := by decide +kernel

private def box12077_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram56_run32 0 0 10 11 (-136507749586644) true).map Grid.toRows)
private def box12077_6_gram56_right : Option (Grid 12) := box12077_6_gram56_rightRows.map Grid.ofRows
private theorem box12077_6_gram56_right_eq : splitChild? row12077Orientation.signs box12077_6_gram56_run32 0 0 10 11 (-136507749586644) true = box12077_6_gram56_right := by decide +kernel

private def box12077_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram56_left.bind (run row12077Orientation.signs 5 0xb3a8b3a7a36443616130))).map Grid.toRows)
private def box12077_6_gram57_run0 : Option (Grid 12) := box12077_6_gram57_run0Rows.map Grid.ofRows
private theorem box12077_6_gram57_run0_eq : (box12077_6_gram56_left.bind (run row12077Orientation.signs 5 0xb3a8b3a7a36443616130)) = box12077_6_gram57_run0 := by decide +kernel

private theorem box12077_6_gram57_run : box12077_6_gram56_left.bind (run row12077Orientation.signs 5 0xb3a8b3a7a36443616130) = box12077_6_gram57_run0 :=
  box12077_6_gram57_run0_eq

def box12077_6_gram57 : Tree 12 := .close 5 0xb3a8b3a7a36443616130
private theorem box12077_6_gram57_checked : box12077_6_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram57_run (by decide +kernel)

private def box12077_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram56_right.bind (run row12077Orientation.signs 5 0xb3a8b3a7a36443616130))).map Grid.toRows)
private def box12077_6_gram58_run0 : Option (Grid 12) := box12077_6_gram58_run0Rows.map Grid.ofRows
private theorem box12077_6_gram58_run0_eq : (box12077_6_gram56_right.bind (run row12077Orientation.signs 5 0xb3a8b3a7a36443616130)) = box12077_6_gram58_run0 := by decide +kernel

private theorem box12077_6_gram58_run : box12077_6_gram56_right.bind (run row12077Orientation.signs 5 0xb3a8b3a7a36443616130) = box12077_6_gram58_run0 :=
  box12077_6_gram58_run0_eq

def box12077_6_gram58 : Tree 12 := .close 5 0xb3a8b3a7a36443616130
private theorem box12077_6_gram58_checked : box12077_6_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram58_run (by decide +kernel)

def box12077_6_gram56 : Tree 12 := .split 48 0x63a8a3b7608550626052b320b085608550626032326060b8b08560855062603232606085509290b892b690b5b295b08292b682b6b286b2958295b08590858265506295b865b8b5a8b58665a8a68565b865b960a8b5a7a08375a8a37687baa6b8 10 11 (-136507749586644) box12077_6_gram57 box12077_6_gram58
private theorem box12077_6_gram56_checked : box12077_6_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram56_run box12077_6_gram56_left_eq box12077_6_gram56_right_eq box12077_6_gram57_checked box12077_6_gram58_checked

private def box12077_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram55_right.bind (run row12077Orientation.signs 32 0x9321219032609130931093b890b8b3a86098a3b790b6b09691a490a4a1838163a0636032403132606130b3a863a8a3b790b643a6b3a863a8a3b7b3a860a8a3b7a9b8a6b8a0b8b3a8b0a8a38787a5a083))).map Grid.toRows)
private def box12077_6_gram59_run0 : Option (Grid 12) := box12077_6_gram59_run0Rows.map Grid.ofRows
private theorem box12077_6_gram59_run0_eq : (box12077_6_gram55_right.bind (run row12077Orientation.signs 32 0x9321219032609130931093b890b8b3a86098a3b790b6b09691a490a4a1838163a0636032403132606130b3a863a8a3b790b643a6b3a863a8a3b7b3a860a8a3b7a9b8a6b8a0b8b3a8b0a8a38787a5a083)) = box12077_6_gram59_run0 := by decide +kernel

private def box12077_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram59_run0.bind (run row12077Orientation.signs 8 0x9321219032609130931093b890b8b3a8))).map Grid.toRows)
private def box12077_6_gram59_run32 : Option (Grid 12) := box12077_6_gram59_run32Rows.map Grid.ofRows
private theorem box12077_6_gram59_run32_eq : (box12077_6_gram59_run0.bind (run row12077Orientation.signs 8 0x9321219032609130931093b890b8b3a8)) = box12077_6_gram59_run32 := by decide +kernel

private theorem box12077_6_gram59_run : box12077_6_gram55_right.bind (run row12077Orientation.signs 40 0x9321219032609130931093b890b8b3a86098a3b790b6b09691a490a4a1838163a0636032403132606130b3a863a8a3b790b643a6b3a863a8a3b7b3a860a8a3b7a9b8a6b8a0b8b3a8b0a8a38787a5a083) = box12077_6_gram59_run32 :=
  run_from_eq row12077Orientation.signs 32 8 0x9321219032609130931093b890b8b3a86098a3b790b6b09691a490a4a1838163a0636032403132606130b3a863a8a3b790b643a6b3a863a8a3b7b3a860a8a3b7a9b8a6b8a0b8b3a8b0a8a38787a5a083 box12077_6_gram59_run0_eq (box12077_6_gram59_run32_eq)

def box12077_6_gram59 : Tree 12 := .close 40 0x9321219032609130931093b890b8b3a86098a3b790b6b09691a490a4a1838163a0636032403132606130b3a863a8a3b790b643a6b3a863a8a3b7b3a860a8a3b7a9b8a6b8a0b8b3a8b0a8a38787a5a083
private theorem box12077_6_gram59_checked : box12077_6_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram59_run (by decide +kernel)

def box12077_6_gram55 : Tree 12 := .split 3 0x87baa6b9a9b8 8 10 (-43352836386112) box12077_6_gram56 box12077_6_gram59
private theorem box12077_6_gram55_checked : box12077_6_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram55_run box12077_6_gram55_left_eq box12077_6_gram55_right_eq box12077_6_gram56_checked box12077_6_gram59_checked

def box12077_6_gram41 : Tree 12 := .split 1 0xa085 10 11 (-159796477886777) box12077_6_gram42 box12077_6_gram55
private theorem box12077_6_gram41_checked : box12077_6_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram41_run box12077_6_gram41_left_eq box12077_6_gram41_right_eq box12077_6_gram42_checked box12077_6_gram55_checked

def box12077_6_gram17 : Tree 12 := .split 0 0x0 8 10 (-66641564686245) box12077_6_gram18 box12077_6_gram41
theorem box12077_6_gram17_checked : box12077_6_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram17_run box12077_6_gram17_left_eq box12077_6_gram17_right_eq box12077_6_gram18_checked box12077_6_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
