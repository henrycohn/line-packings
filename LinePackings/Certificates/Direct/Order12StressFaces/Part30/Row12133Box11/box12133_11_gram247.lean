module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_11_gram247_run : box12133_11_gram246_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram246_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram246_left

private def box12133_11_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram246_left 0 0 4 8 (101517968705586) false).map Grid.toRows)
private def box12133_11_gram247_left : Option (Grid 12) := box12133_11_gram247_leftRows.map Grid.ofRows
private theorem box12133_11_gram247_left_eq : splitChild? row12133Orientation.signs box12133_11_gram246_left 0 0 4 8 (101517968705586) false = box12133_11_gram247_left := by decide +kernel

private def box12133_11_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram246_left 0 0 4 8 (101517968705586) true).map Grid.toRows)
private def box12133_11_gram247_right : Option (Grid 12) := box12133_11_gram247_rightRows.map Grid.ofRows
private theorem box12133_11_gram247_right_eq : splitChild? row12133Orientation.signs box12133_11_gram246_left 0 0 4 8 (101517968705586) true = box12133_11_gram247_right := by decide +kernel

private theorem box12133_11_gram248_run : box12133_11_gram247_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram247_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram247_left

private def box12133_11_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram247_left 0 0 1 10 (162539828117554) false).map Grid.toRows)
private def box12133_11_gram248_left : Option (Grid 12) := box12133_11_gram248_leftRows.map Grid.ofRows
private theorem box12133_11_gram248_left_eq : splitChild? row12133Orientation.signs box12133_11_gram247_left 0 0 1 10 (162539828117554) false = box12133_11_gram248_left := by decide +kernel

private def box12133_11_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram247_left 0 0 1 10 (162539828117554) true).map Grid.toRows)
private def box12133_11_gram248_right : Option (Grid 12) := box12133_11_gram248_rightRows.map Grid.ofRows
private theorem box12133_11_gram248_right_eq : splitChild? row12133Orientation.signs box12133_11_gram247_left 0 0 1 10 (162539828117554) true = box12133_11_gram248_right := by decide +kernel

private theorem box12133_11_gram249_run : box12133_11_gram248_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram248_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram248_left

private def box12133_11_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram248_left 0 0 1 8 (74273345197498) false).map Grid.toRows)
private def box12133_11_gram249_left : Option (Grid 12) := box12133_11_gram249_leftRows.map Grid.ofRows
private theorem box12133_11_gram249_left_eq : splitChild? row12133Orientation.signs box12133_11_gram248_left 0 0 1 8 (74273345197498) false = box12133_11_gram249_left := by decide +kernel

private def box12133_11_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram248_left 0 0 1 8 (74273345197498) true).map Grid.toRows)
private def box12133_11_gram249_right : Option (Grid 12) := box12133_11_gram249_rightRows.map Grid.ofRows
private theorem box12133_11_gram249_right_eq : splitChild? row12133Orientation.signs box12133_11_gram248_left 0 0 1 8 (74273345197498) true = box12133_11_gram249_right := by decide +kernel

private def box12133_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram249_left.bind (run row12133Orientation.signs 4 0xa041431061834081))).map Grid.toRows)
private def box12133_11_gram250_run0 : Option (Grid 12) := box12133_11_gram250_run0Rows.map Grid.ofRows
private theorem box12133_11_gram250_run0_eq : (box12133_11_gram249_left.bind (run row12133Orientation.signs 4 0xa041431061834081)) = box12133_11_gram250_run0 := by decide +kernel

private theorem box12133_11_gram250_run : box12133_11_gram249_left.bind (run row12133Orientation.signs 4 0xa041431061834081) = box12133_11_gram250_run0 :=
  box12133_11_gram250_run0_eq

private def box12133_11_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram250_run0 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram250_left : Option (Grid 12) := box12133_11_gram250_leftRows.map Grid.ofRows
private theorem box12133_11_gram250_left_eq : splitChild? row12133Orientation.signs box12133_11_gram250_run0 0 0 4 8 (63506969555342) false = box12133_11_gram250_left := by decide +kernel

private def box12133_11_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram250_run0 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram250_right : Option (Grid 12) := box12133_11_gram250_rightRows.map Grid.ofRows
private theorem box12133_11_gram250_right_eq : splitChild? row12133Orientation.signs box12133_11_gram250_run0 0 0 4 8 (63506969555342) true = box12133_11_gram250_right := by decide +kernel

private def box12133_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram250_left.bind (run row12133Orientation.signs 2 0xb49864a7))).map Grid.toRows)
private def box12133_11_gram251_run0 : Option (Grid 12) := box12133_11_gram251_run0Rows.map Grid.ofRows
private theorem box12133_11_gram251_run0_eq : (box12133_11_gram250_left.bind (run row12133Orientation.signs 2 0xb49864a7)) = box12133_11_gram251_run0 := by decide +kernel

private theorem box12133_11_gram251_run : box12133_11_gram250_left.bind (run row12133Orientation.signs 2 0xb49864a7) = box12133_11_gram251_run0 :=
  box12133_11_gram251_run0_eq

private def box12133_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram251_run0 0 0 1 10 (139699185165478) false).map Grid.toRows)
private def box12133_11_gram251_left : Option (Grid 12) := box12133_11_gram251_leftRows.map Grid.ofRows
private theorem box12133_11_gram251_left_eq : splitChild? row12133Orientation.signs box12133_11_gram251_run0 0 0 1 10 (139699185165478) false = box12133_11_gram251_left := by decide +kernel

private def box12133_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram251_run0 0 0 1 10 (139699185165478) true).map Grid.toRows)
private def box12133_11_gram251_right : Option (Grid 12) := box12133_11_gram251_rightRows.map Grid.ofRows
private theorem box12133_11_gram251_right_eq : splitChild? row12133Orientation.signs box12133_11_gram251_run0 0 0 1 10 (139699185165478) true = box12133_11_gram251_right := by decide +kernel

private def box12133_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram251_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_11_gram252_run0 : Option (Grid 12) := box12133_11_gram252_run0Rows.map Grid.ofRows
private theorem box12133_11_gram252_run0_eq : (box12133_11_gram251_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_11_gram252_run0 := by decide +kernel

private theorem box12133_11_gram252_run : box12133_11_gram251_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_11_gram252_run0 :=
  box12133_11_gram252_run0_eq

private def box12133_11_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram252_run0 0 0 1 8 (51948717060130) false).map Grid.toRows)
private def box12133_11_gram252_left : Option (Grid 12) := box12133_11_gram252_leftRows.map Grid.ofRows
private theorem box12133_11_gram252_left_eq : splitChild? row12133Orientation.signs box12133_11_gram252_run0 0 0 1 8 (51948717060130) false = box12133_11_gram252_left := by decide +kernel

private def box12133_11_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram252_run0 0 0 1 8 (51948717060130) true).map Grid.toRows)
private def box12133_11_gram252_right : Option (Grid 12) := box12133_11_gram252_rightRows.map Grid.ofRows
private theorem box12133_11_gram252_right_eq : splitChild? row12133Orientation.signs box12133_11_gram252_run0 0 0 1 8 (51948717060130) true = box12133_11_gram252_right := by decide +kernel

private def box12133_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram252_left.bind (run row12133Orientation.signs 18 0x40b3b043b062b27121304310321021a06084b783b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_11_gram253_run0 : Option (Grid 12) := box12133_11_gram253_run0Rows.map Grid.ofRows
private theorem box12133_11_gram253_run0_eq : (box12133_11_gram252_left.bind (run row12133Orientation.signs 18 0x40b3b043b062b27121304310321021a06084b783b1834381a08140818671a84180418731)) = box12133_11_gram253_run0 := by decide +kernel

private theorem box12133_11_gram253_run : box12133_11_gram252_left.bind (run row12133Orientation.signs 18 0x40b3b043b062b27121304310321021a06084b783b1834381a08140818671a84180418731) = box12133_11_gram253_run0 :=
  box12133_11_gram253_run0_eq

def box12133_11_gram253 : Tree 12 := .close 18 0x40b3b043b062b27121304310321021a06084b783b1834381a08140818671a84180418731
private theorem box12133_11_gram253_checked : box12133_11_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram252_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram253_run (by decide +kernel)

private def box12133_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram252_right.bind (run row12133Orientation.signs 32 0x6084b062b2a1ba4021306420a2856084b062b2a18671ba40824032406420612042106084b062b27121306420a28592a46084b2438671824032406420612042102130ba85b580324050a942a0a940a840ba81b781a041904143104210b198b08490846084438140818671a84187318031))).map Grid.toRows)
private def box12133_11_gram254_run0 : Option (Grid 12) := box12133_11_gram254_run0Rows.map Grid.ofRows
private theorem box12133_11_gram254_run0_eq : (box12133_11_gram252_right.bind (run row12133Orientation.signs 32 0x6084b062b2a1ba4021306420a2856084b062b2a18671ba40824032406420612042106084b062b27121306420a28592a46084b2438671824032406420612042102130ba85b580324050a942a0a940a840ba81b781a041904143104210b198b08490846084438140818671a84187318031)) = box12133_11_gram254_run0 := by decide +kernel

private def box12133_11_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram254_run0.bind (run row12133Orientation.signs 24 0x6084b062b2a1ba4021306420a2856084b062b2a18671ba40824032406420612042106084b062b27121306420a28592a4))).map Grid.toRows)
private def box12133_11_gram254_run32 : Option (Grid 12) := box12133_11_gram254_run32Rows.map Grid.ofRows
private theorem box12133_11_gram254_run32_eq : (box12133_11_gram254_run0.bind (run row12133Orientation.signs 24 0x6084b062b2a1ba4021306420a2856084b062b2a18671ba40824032406420612042106084b062b27121306420a28592a4)) = box12133_11_gram254_run32 := by decide +kernel

private theorem box12133_11_gram254_run : box12133_11_gram252_right.bind (run row12133Orientation.signs 56 0x6084b062b2a1ba4021306420a2856084b062b2a18671ba40824032406420612042106084b062b27121306420a28592a46084b2438671824032406420612042102130ba85b580324050a942a0a940a840ba81b781a041904143104210b198b08490846084438140818671a84187318031) = box12133_11_gram254_run32 :=
  run_from_eq row12133Orientation.signs 32 24 0x6084b062b2a1ba4021306420a2856084b062b2a18671ba40824032406420612042106084b062b27121306420a28592a46084b2438671824032406420612042102130ba85b580324050a942a0a940a840ba81b781a041904143104210b198b08490846084438140818671a84187318031 box12133_11_gram254_run0_eq (box12133_11_gram254_run32_eq)

private def box12133_11_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram254_run32 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram254_left : Option (Grid 12) := box12133_11_gram254_leftRows.map Grid.ofRows
private theorem box12133_11_gram254_left_eq : splitChild? row12133Orientation.signs box12133_11_gram254_run32 0 0 4 8 (44501469980220) false = box12133_11_gram254_left := by decide +kernel

private def box12133_11_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram254_run32 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram254_right : Option (Grid 12) := box12133_11_gram254_rightRows.map Grid.ofRows
private theorem box12133_11_gram254_right_eq : splitChild? row12133Orientation.signs box12133_11_gram254_run32 0 0 4 8 (44501469980220) true = box12133_11_gram254_right := by decide +kernel

private def box12133_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram254_left.bind (run row12133Orientation.signs 30 0x40b3b0a2b2a0ba40a295ba85b084b062b2a192a1b580ba40a94050a992b8b498b19882a5ba85a2859184b08490846084b062b2a1a841ba40a8408240))).map Grid.toRows)
private def box12133_11_gram255_run0 : Option (Grid 12) := box12133_11_gram255_run0Rows.map Grid.ofRows
private theorem box12133_11_gram255_run0_eq : (box12133_11_gram254_left.bind (run row12133Orientation.signs 30 0x40b3b0a2b2a0ba40a295ba85b084b062b2a192a1b580ba40a94050a992b8b498b19882a5ba85a2859184b08490846084b062b2a1a841ba40a8408240)) = box12133_11_gram255_run0 := by decide +kernel

private theorem box12133_11_gram255_run : box12133_11_gram254_left.bind (run row12133Orientation.signs 30 0x40b3b0a2b2a0ba40a295ba85b084b062b2a192a1b580ba40a94050a992b8b498b19882a5ba85a2859184b08490846084b062b2a1a841ba40a8408240) = box12133_11_gram255_run0 :=
  box12133_11_gram255_run0_eq

def box12133_11_gram255 : Tree 12 := .close 30 0x40b3b0a2b2a0ba40a295ba85b084b062b2a192a1b580ba40a94050a992b8b498b19882a5ba85a2859184b08490846084b062b2a1a841ba40a8408240
private theorem box12133_11_gram255_checked : box12133_11_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram254_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram255_run (by decide +kernel)

private def box12133_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram254_right.bind (run row12133Orientation.signs 10 0xa052a2b1ba4050a9b498b198ba8591849084a841))).map Grid.toRows)
private def box12133_11_gram256_run0 : Option (Grid 12) := box12133_11_gram256_run0Rows.map Grid.ofRows
private theorem box12133_11_gram256_run0_eq : (box12133_11_gram254_right.bind (run row12133Orientation.signs 10 0xa052a2b1ba4050a9b498b198ba8591849084a841)) = box12133_11_gram256_run0 := by decide +kernel

private theorem box12133_11_gram256_run : box12133_11_gram254_right.bind (run row12133Orientation.signs 10 0xa052a2b1ba4050a9b498b198ba8591849084a841) = box12133_11_gram256_run0 :=
  box12133_11_gram256_run0_eq

def box12133_11_gram256 : Tree 12 := .close 10 0xa052a2b1ba4050a9b498b198ba8591849084a841
private theorem box12133_11_gram256_checked : box12133_11_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram254_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram256_run (by decide +kernel)

def box12133_11_gram254 : Tree 12 := .split 56 0x6084b062b2a1ba4021306420a2856084b062b2a18671ba40824032406420612042106084b062b27121306420a28592a46084b2438671824032406420612042102130ba85b580324050a942a0a940a840ba81b781a041904143104210b198b08490846084438140818671a84187318031 4 8 (44501469980220) box12133_11_gram255 box12133_11_gram256
private theorem box12133_11_gram254_checked : box12133_11_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram252_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram254_run box12133_11_gram254_left_eq box12133_11_gram254_right_eq box12133_11_gram255_checked box12133_11_gram256_checked

def box12133_11_gram252 : Tree 12 := .split 1 0xa041 1 8 (51948717060130) box12133_11_gram253 box12133_11_gram254
private theorem box12133_11_gram252_checked : box12133_11_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram251_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram252_run box12133_11_gram252_left_eq box12133_11_gram252_right_eq box12133_11_gram253_checked box12133_11_gram254_checked

private def box12133_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram251_right.bind (run row12133Orientation.signs 3 0xb19891a4a041))).map Grid.toRows)
private def box12133_11_gram257_run0 : Option (Grid 12) := box12133_11_gram257_run0Rows.map Grid.ofRows
private theorem box12133_11_gram257_run0_eq : (box12133_11_gram251_right.bind (run row12133Orientation.signs 3 0xb19891a4a041)) = box12133_11_gram257_run0 := by decide +kernel

private theorem box12133_11_gram257_run : box12133_11_gram251_right.bind (run row12133Orientation.signs 3 0xb19891a4a041) = box12133_11_gram257_run0 :=
  box12133_11_gram257_run0_eq

private def box12133_11_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram257_run0 0 0 1 8 (51948717060130) false).map Grid.toRows)
private def box12133_11_gram257_left : Option (Grid 12) := box12133_11_gram257_leftRows.map Grid.ofRows
private theorem box12133_11_gram257_left_eq : splitChild? row12133Orientation.signs box12133_11_gram257_run0 0 0 1 8 (51948717060130) false = box12133_11_gram257_left := by decide +kernel

private def box12133_11_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram257_run0 0 0 1 8 (51948717060130) true).map Grid.toRows)
private def box12133_11_gram257_right : Option (Grid 12) := box12133_11_gram257_rightRows.map Grid.ofRows
private theorem box12133_11_gram257_right_eq : splitChild? row12133Orientation.signs box12133_11_gram257_run0 0 0 1 8 (51948717060130) true = box12133_11_gram257_right := by decide +kernel

private def box12133_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram257_left.bind (run row12133Orientation.signs 32 0x312032ba21ba21a992b6ba85a28592a4b5a3b24396816180ba40a940a840824032404310421096b853a8b4986184b084908442a3ba73a08140818671a841a3419041873184316480a84043106487608471b37483b1836183a043ba81438140818671a84180418731))).map Grid.toRows)
private def box12133_11_gram258_run0 : Option (Grid 12) := box12133_11_gram258_run0Rows.map Grid.ofRows
private theorem box12133_11_gram258_run0_eq : (box12133_11_gram257_left.bind (run row12133Orientation.signs 32 0x312032ba21ba21a992b6ba85a28592a4b5a3b24396816180ba40a940a840824032404310421096b853a8b4986184b084908442a3ba73a08140818671a841a3419041873184316480a84043106487608471b37483b1836183a043ba81438140818671a84180418731)) = box12133_11_gram258_run0 := by decide +kernel

private def box12133_11_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram258_run0.bind (run row12133Orientation.signs 20 0x312032ba21ba21a992b6ba85a28592a4b5a3b24396816180ba40a940a840824032404310421096b8))).map Grid.toRows)
private def box12133_11_gram258_run32 : Option (Grid 12) := box12133_11_gram258_run32Rows.map Grid.ofRows
private theorem box12133_11_gram258_run32_eq : (box12133_11_gram258_run0.bind (run row12133Orientation.signs 20 0x312032ba21ba21a992b6ba85a28592a4b5a3b24396816180ba40a940a840824032404310421096b8)) = box12133_11_gram258_run32 := by decide +kernel

private theorem box12133_11_gram258_run : box12133_11_gram257_left.bind (run row12133Orientation.signs 52 0x312032ba21ba21a992b6ba85a28592a4b5a3b24396816180ba40a940a840824032404310421096b853a8b4986184b084908442a3ba73a08140818671a841a3419041873184316480a84043106487608471b37483b1836183a043ba81438140818671a84180418731) = box12133_11_gram258_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0x312032ba21ba21a992b6ba85a28592a4b5a3b24396816180ba40a940a840824032404310421096b853a8b4986184b084908442a3ba73a08140818671a841a3419041873184316480a84043106487608471b37483b1836183a043ba81438140818671a84180418731 box12133_11_gram258_run0_eq (box12133_11_gram258_run32_eq)

def box12133_11_gram258 : Tree 12 := .close 52 0x312032ba21ba21a992b6ba85a28592a4b5a3b24396816180ba40a940a840824032404310421096b853a8b4986184b084908442a3ba73a08140818671a841a3419041873184316480a84043106487608471b37483b1836183a043ba81438140818671a84180418731
private theorem box12133_11_gram258_checked : box12133_11_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram257_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram258_run (by decide +kernel)

private def box12133_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram257_right.bind (run row12133Orientation.signs 32 0xb180b140b130b42080b9b0a990b842a5a095ba85b052b2a1b4a05490b580a2504250a940b0a950a990a5a095ba85b580a940a84050a990a5a09554a0a940a09550a9a9405098ba81a04190414210b198b08490844081a8418031))).map Grid.toRows)
private def box12133_11_gram259_run0 : Option (Grid 12) := box12133_11_gram259_run0Rows.map Grid.ofRows
private theorem box12133_11_gram259_run0_eq : (box12133_11_gram257_right.bind (run row12133Orientation.signs 32 0xb180b140b130b42080b9b0a990b842a5a095ba85b052b2a1b4a05490b580a2504250a940b0a950a990a5a095ba85b580a940a84050a990a5a09554a0a940a09550a9a9405098ba81a04190414210b198b08490844081a8418031)) = box12133_11_gram259_run0 := by decide +kernel

private def box12133_11_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram259_run0.bind (run row12133Orientation.signs 13 0xb180b140b130b42080b9b0a990b842a5a095ba85b052b2a1b4a0))).map Grid.toRows)
private def box12133_11_gram259_run32 : Option (Grid 12) := box12133_11_gram259_run32Rows.map Grid.ofRows
private theorem box12133_11_gram259_run32_eq : (box12133_11_gram259_run0.bind (run row12133Orientation.signs 13 0xb180b140b130b42080b9b0a990b842a5a095ba85b052b2a1b4a0)) = box12133_11_gram259_run32 := by decide +kernel

private theorem box12133_11_gram259_run : box12133_11_gram257_right.bind (run row12133Orientation.signs 45 0xb180b140b130b42080b9b0a990b842a5a095ba85b052b2a1b4a05490b580a2504250a940b0a950a990a5a095ba85b580a940a84050a990a5a09554a0a940a09550a9a9405098ba81a04190414210b198b08490844081a8418031) = box12133_11_gram259_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xb180b140b130b42080b9b0a990b842a5a095ba85b052b2a1b4a05490b580a2504250a940b0a950a990a5a095ba85b580a940a84050a990a5a09554a0a940a09550a9a9405098ba81a04190414210b198b08490844081a8418031 box12133_11_gram259_run0_eq (box12133_11_gram259_run32_eq)

def box12133_11_gram259 : Tree 12 := .close 45 0xb180b140b130b42080b9b0a990b842a5a095ba85b052b2a1b4a05490b580a2504250a940b0a950a990a5a095ba85b580a940a84050a990a5a09554a0a940a09550a9a9405098ba81a04190414210b198b08490844081a8418031
private theorem box12133_11_gram259_checked : box12133_11_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram257_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram259_run (by decide +kernel)

def box12133_11_gram257 : Tree 12 := .split 3 0xb19891a4a041 1 8 (51948717060130) box12133_11_gram258 box12133_11_gram259
private theorem box12133_11_gram257_checked : box12133_11_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram251_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram257_run box12133_11_gram257_left_eq box12133_11_gram257_right_eq box12133_11_gram258_checked box12133_11_gram259_checked

def box12133_11_gram251 : Tree 12 := .split 2 0xb49864a7 1 10 (139699185165478) box12133_11_gram252 box12133_11_gram257
private theorem box12133_11_gram251_checked : box12133_11_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram250_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram251_run box12133_11_gram251_left_eq box12133_11_gram251_right_eq box12133_11_gram252_checked box12133_11_gram257_checked

private def box12133_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram250_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a271a2b021b0ba40b276b076ba8572b1a081b27170314031b580a8404310ba84b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041))).map Grid.toRows)
private def box12133_11_gram260_run0 : Option (Grid 12) := box12133_11_gram260_run0Rows.map Grid.ofRows
private theorem box12133_11_gram260_run0_eq : (box12133_11_gram250_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a271a2b021b0ba40b276b076ba8572b1a081b27170314031b580a8404310ba84b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041)) = box12133_11_gram260_run0 := by decide +kernel

private def box12133_11_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram260_run0.bind (run row12133Orientation.signs 3 0xa2b1b2a1a271))).map Grid.toRows)
private def box12133_11_gram260_run32 : Option (Grid 12) := box12133_11_gram260_run32Rows.map Grid.ofRows
private theorem box12133_11_gram260_run32_eq : (box12133_11_gram260_run0.bind (run row12133Orientation.signs 3 0xa2b1b2a1a271)) = box12133_11_gram260_run32 := by decide +kernel

private theorem box12133_11_gram260_run : box12133_11_gram250_right.bind (run row12133Orientation.signs 35 0xa2b1b2a1a271a2b021b0ba40b276b076ba8572b1a081b27170314031b580a8404310ba84b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041) = box12133_11_gram260_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa2b1b2a1a271a2b021b0ba40b276b076ba8572b1a081b27170314031b580a8404310ba84b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041 box12133_11_gram260_run0_eq (box12133_11_gram260_run32_eq)

def box12133_11_gram260 : Tree 12 := .close 35 0xa2b1b2a1a271a2b021b0ba40b276b076ba8572b1a081b27170314031b580a8404310ba84b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041
private theorem box12133_11_gram260_checked : box12133_11_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram250_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram260_run (by decide +kernel)

def box12133_11_gram250 : Tree 12 := .split 4 0xa041431061834081 4 8 (63506969555342) box12133_11_gram251 box12133_11_gram260
private theorem box12133_11_gram250_checked : box12133_11_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram249_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram250_run box12133_11_gram250_left_eq box12133_11_gram250_right_eq box12133_11_gram251_checked box12133_11_gram260_checked

private def box12133_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram249_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_11_gram261_run0 : Option (Grid 12) := box12133_11_gram261_run0Rows.map Grid.ofRows
private theorem box12133_11_gram261_run0_eq : (box12133_11_gram249_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_11_gram261_run0 := by decide +kernel

private theorem box12133_11_gram261_run : box12133_11_gram249_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_11_gram261_run0 :=
  box12133_11_gram261_run0_eq

private def box12133_11_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram261_run0 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram261_left : Option (Grid 12) := box12133_11_gram261_leftRows.map Grid.ofRows
private theorem box12133_11_gram261_left_eq : splitChild? row12133Orientation.signs box12133_11_gram261_run0 0 0 4 8 (63506969555342) false = box12133_11_gram261_left := by decide +kernel

private def box12133_11_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram261_run0 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram261_right : Option (Grid 12) := box12133_11_gram261_rightRows.map Grid.ofRows
private theorem box12133_11_gram261_right_eq : splitChild? row12133Orientation.signs box12133_11_gram261_run0 0 0 4 8 (63506969555342) true = box12133_11_gram261_right := by decide +kernel

private def box12133_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram261_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_11_gram262_run0 : Option (Grid 12) := box12133_11_gram262_run0Rows.map Grid.ofRows
private theorem box12133_11_gram262_run0_eq : (box12133_11_gram261_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_11_gram262_run0 := by decide +kernel

private theorem box12133_11_gram262_run : box12133_11_gram261_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_11_gram262_run0 :=
  box12133_11_gram262_run0_eq

private def box12133_11_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram262_run0 0 0 1 10 (139699185165478) false).map Grid.toRows)
private def box12133_11_gram262_left : Option (Grid 12) := box12133_11_gram262_leftRows.map Grid.ofRows
private theorem box12133_11_gram262_left_eq : splitChild? row12133Orientation.signs box12133_11_gram262_run0 0 0 1 10 (139699185165478) false = box12133_11_gram262_left := by decide +kernel

private def box12133_11_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram262_run0 0 0 1 10 (139699185165478) true).map Grid.toRows)
private def box12133_11_gram262_right : Option (Grid 12) := box12133_11_gram262_rightRows.map Grid.ofRows
private theorem box12133_11_gram262_right_eq : splitChild? row12133Orientation.signs box12133_11_gram262_run0 0 0 1 10 (139699185165478) true = box12133_11_gram262_right := by decide +kernel

private theorem box12133_11_gram263_run : box12133_11_gram262_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram262_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram262_left

private def box12133_11_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram262_left 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box12133_11_gram263_left : Option (Grid 12) := box12133_11_gram263_leftRows.map Grid.ofRows
private theorem box12133_11_gram263_left_eq : splitChild? row12133Orientation.signs box12133_11_gram262_left 0 0 1 8 (96597973334866) false = box12133_11_gram263_left := by decide +kernel

private def box12133_11_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram262_left 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box12133_11_gram263_right : Option (Grid 12) := box12133_11_gram263_rightRows.map Grid.ofRows
private theorem box12133_11_gram263_right_eq : splitChild? row12133Orientation.signs box12133_11_gram262_left 0 0 1 8 (96597973334866) true = box12133_11_gram263_right := by decide +kernel

private def box12133_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram263_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031))).map Grid.toRows)
private def box12133_11_gram264_run0 : Option (Grid 12) := box12133_11_gram264_run0Rows.map Grid.ofRows
private theorem box12133_11_gram264_run0_eq : (box12133_11_gram263_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031)) = box12133_11_gram264_run0 := by decide +kernel

private theorem box12133_11_gram264_run : box12133_11_gram263_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031) = box12133_11_gram264_run0 :=
  box12133_11_gram264_run0_eq

private def box12133_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram264_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram264_left : Option (Grid 12) := box12133_11_gram264_leftRows.map Grid.ofRows
private theorem box12133_11_gram264_left_eq : splitChild? row12133Orientation.signs box12133_11_gram264_run0 0 0 4 8 (44501469980220) false = box12133_11_gram264_left := by decide +kernel

private def box12133_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram264_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram264_right : Option (Grid 12) := box12133_11_gram264_rightRows.map Grid.ofRows
private theorem box12133_11_gram264_right_eq : splitChild? row12133Orientation.signs box12133_11_gram264_run0 0 0 4 8 (44501469980220) true = box12133_11_gram264_right := by decide +kernel

private def box12133_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram264_left.bind (run row12133Orientation.signs 32 0x10b3b1a2b062b342ba32b4326032b2a142a1a3212130321021baa2858240213042a5324054b842a5ba85b58050a954b8b084b580a940b498b198b09891849084ba814381a841a840))).map Grid.toRows)
private def box12133_11_gram265_run0 : Option (Grid 12) := box12133_11_gram265_run0Rows.map Grid.ofRows
private theorem box12133_11_gram265_run0_eq : (box12133_11_gram264_left.bind (run row12133Orientation.signs 32 0x10b3b1a2b062b342ba32b4326032b2a142a1a3212130321021baa2858240213042a5324054b842a5ba85b58050a954b8b084b580a940b498b198b09891849084ba814381a841a840)) = box12133_11_gram265_run0 := by decide +kernel

private def box12133_11_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram265_run0.bind (run row12133Orientation.signs 4 0x10b3b1a2b062b342))).map Grid.toRows)
private def box12133_11_gram265_run32 : Option (Grid 12) := box12133_11_gram265_run32Rows.map Grid.ofRows
private theorem box12133_11_gram265_run32_eq : (box12133_11_gram265_run0.bind (run row12133Orientation.signs 4 0x10b3b1a2b062b342)) = box12133_11_gram265_run32 := by decide +kernel

private theorem box12133_11_gram265_run : box12133_11_gram264_left.bind (run row12133Orientation.signs 36 0x10b3b1a2b062b342ba32b4326032b2a142a1a3212130321021baa2858240213042a5324054b842a5ba85b58050a954b8b084b580a940b498b198b09891849084ba814381a841a840) = box12133_11_gram265_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x10b3b1a2b062b342ba32b4326032b2a142a1a3212130321021baa2858240213042a5324054b842a5ba85b58050a954b8b084b580a940b498b198b09891849084ba814381a841a840 box12133_11_gram265_run0_eq (box12133_11_gram265_run32_eq)

def box12133_11_gram265 : Tree 12 := .close 36 0x10b3b1a2b062b342ba32b4326032b2a142a1a3212130321021baa2858240213042a5324054b842a5ba85b58050a954b8b084b580a940b498b198b09891849084ba814381a841a840
private theorem box12133_11_gram265_checked : box12133_11_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram264_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram265_run (by decide +kernel)

private def box12133_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram264_right.bind (run row12133Orientation.signs 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940b498b098509890844081a841))).map Grid.toRows)
private def box12133_11_gram266_run0 : Option (Grid 12) := box12133_11_gram266_run0Rows.map Grid.ofRows
private theorem box12133_11_gram266_run0_eq : (box12133_11_gram264_right.bind (run row12133Orientation.signs 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940b498b098509890844081a841)) = box12133_11_gram266_run0 := by decide +kernel

private theorem box12133_11_gram266_run : box12133_11_gram264_right.bind (run row12133Orientation.signs 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940b498b098509890844081a841) = box12133_11_gram266_run0 :=
  box12133_11_gram266_run0_eq

def box12133_11_gram266 : Tree 12 := .close 24 0xba21a2b0b2a021a0b280a250ba40824050a942a5a095ba85a085b184b0845490b580a940b498b098509890844081a841
private theorem box12133_11_gram266_checked : box12133_11_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram264_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram266_run (by decide +kernel)

def box12133_11_gram264 : Tree 12 := .split 6 0xa0414210b198908140818031 4 8 (44501469980220) box12133_11_gram265 box12133_11_gram266
private theorem box12133_11_gram264_checked : box12133_11_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram263_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram264_run box12133_11_gram264_left_eq box12133_11_gram264_right_eq box12133_11_gram265_checked box12133_11_gram266_checked

private def box12133_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram263_right.bind (run row12133Orientation.signs 8 0xb580b198b09850989084908140818031))).map Grid.toRows)
private def box12133_11_gram267_run0 : Option (Grid 12) := box12133_11_gram267_run0Rows.map Grid.ofRows
private theorem box12133_11_gram267_run0_eq : (box12133_11_gram263_right.bind (run row12133Orientation.signs 8 0xb580b198b09850989084908140818031)) = box12133_11_gram267_run0 := by decide +kernel

private theorem box12133_11_gram267_run : box12133_11_gram263_right.bind (run row12133Orientation.signs 8 0xb580b198b09850989084908140818031) = box12133_11_gram267_run0 :=
  box12133_11_gram267_run0_eq

private def box12133_11_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram267_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram267_left : Option (Grid 12) := box12133_11_gram267_leftRows.map Grid.ofRows
private theorem box12133_11_gram267_left_eq : splitChild? row12133Orientation.signs box12133_11_gram267_run0 0 0 4 8 (44501469980220) false = box12133_11_gram267_left := by decide +kernel

private def box12133_11_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram267_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram267_right : Option (Grid 12) := box12133_11_gram267_rightRows.map Grid.ofRows
private theorem box12133_11_gram267_right_eq : splitChild? row12133Orientation.signs box12133_11_gram267_run0 0 0 4 8 (44501469980220) true = box12133_11_gram267_right := by decide +kernel

private def box12133_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram267_left.bind (run row12133Orientation.signs 20 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4b084a94154b851b8b498b1849184a841))).map Grid.toRows)
private def box12133_11_gram268_run0 : Option (Grid 12) := box12133_11_gram268_run0Rows.map Grid.ofRows
private theorem box12133_11_gram268_run0_eq : (box12133_11_gram267_left.bind (run row12133Orientation.signs 20 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4b084a94154b851b8b498b1849184a841)) = box12133_11_gram268_run0 := by decide +kernel

private theorem box12133_11_gram268_run : box12133_11_gram267_left.bind (run row12133Orientation.signs 20 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4b084a94154b851b8b498b1849184a841) = box12133_11_gram268_run0 :=
  box12133_11_gram268_run0_eq

def box12133_11_gram268 : Tree 12 := .close 20 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4b084a94154b851b8b498b1849184a841
private theorem box12133_11_gram268_checked : box12133_11_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram267_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram268_run (by decide +kernel)

private def box12133_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram267_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841))).map Grid.toRows)
private def box12133_11_gram269_run0 : Option (Grid 12) := box12133_11_gram269_run0Rows.map Grid.ofRows
private theorem box12133_11_gram269_run0_eq : (box12133_11_gram267_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841)) = box12133_11_gram269_run0 := by decide +kernel

private def box12133_11_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram269_run0.bind (run row12133Orientation.signs 4 0xba32a3b1a2b1b2a1))).map Grid.toRows)
private def box12133_11_gram269_run32 : Option (Grid 12) := box12133_11_gram269_run32Rows.map Grid.ofRows
private theorem box12133_11_gram269_run32_eq : (box12133_11_gram269_run0.bind (run row12133Orientation.signs 4 0xba32a3b1a2b1b2a1)) = box12133_11_gram269_run32 := by decide +kernel

private theorem box12133_11_gram269_run : box12133_11_gram267_right.bind (run row12133Orientation.signs 36 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841) = box12133_11_gram269_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841 box12133_11_gram269_run0_eq (box12133_11_gram269_run32_eq)

def box12133_11_gram269 : Tree 12 := .close 36 0xba32a3b1a2b1b2a1a251ba4121a0324051b8b19842a5a095ba859185a0b4b1a451a4b084ba41a941a041b5805180421054b8b498b198b0985098ba8591849084ba8143814081a841
private theorem box12133_11_gram269_checked : box12133_11_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram267_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram269_run (by decide +kernel)

def box12133_11_gram267 : Tree 12 := .split 8 0xb580b198b09850989084908140818031 4 8 (44501469980220) box12133_11_gram268 box12133_11_gram269
private theorem box12133_11_gram267_checked : box12133_11_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram263_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram267_run box12133_11_gram267_left_eq box12133_11_gram267_right_eq box12133_11_gram268_checked box12133_11_gram269_checked

def box12133_11_gram263 : Tree 12 := .split 0 0x0 1 8 (96597973334866) box12133_11_gram264 box12133_11_gram267
private theorem box12133_11_gram263_checked : box12133_11_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram262_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram263_run box12133_11_gram263_left_eq box12133_11_gram263_right_eq box12133_11_gram264_checked box12133_11_gram267_checked

private def box12133_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram262_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_11_gram270_run0 : Option (Grid 12) := box12133_11_gram270_run0Rows.map Grid.ofRows
private theorem box12133_11_gram270_run0_eq : (box12133_11_gram262_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_11_gram270_run0 := by decide +kernel

private theorem box12133_11_gram270_run : box12133_11_gram262_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_11_gram270_run0 :=
  box12133_11_gram270_run0_eq

private def box12133_11_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram270_run0 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box12133_11_gram270_left : Option (Grid 12) := box12133_11_gram270_leftRows.map Grid.ofRows
private theorem box12133_11_gram270_left_eq : splitChild? row12133Orientation.signs box12133_11_gram270_run0 0 0 1 8 (96597973334866) false = box12133_11_gram270_left := by decide +kernel

private def box12133_11_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram270_run0 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box12133_11_gram270_right : Option (Grid 12) := box12133_11_gram270_rightRows.map Grid.ofRows
private theorem box12133_11_gram270_right_eq : splitChild? row12133Orientation.signs box12133_11_gram270_run0 0 0 1 8 (96597973334866) true = box12133_11_gram270_right := by decide +kernel

private def box12133_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram270_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031))).map Grid.toRows)
private def box12133_11_gram271_run0 : Option (Grid 12) := box12133_11_gram271_run0Rows.map Grid.ofRows
private theorem box12133_11_gram271_run0_eq : (box12133_11_gram270_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031)) = box12133_11_gram271_run0 := by decide +kernel

private theorem box12133_11_gram271_run : box12133_11_gram270_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031) = box12133_11_gram271_run0 :=
  box12133_11_gram271_run0_eq

private def box12133_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram271_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram271_left : Option (Grid 12) := box12133_11_gram271_leftRows.map Grid.ofRows
private theorem box12133_11_gram271_left_eq : splitChild? row12133Orientation.signs box12133_11_gram271_run0 0 0 4 8 (44501469980220) false = box12133_11_gram271_left := by decide +kernel

private def box12133_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram271_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram271_right : Option (Grid 12) := box12133_11_gram271_rightRows.map Grid.ofRows
private theorem box12133_11_gram271_right_eq : splitChild? row12133Orientation.signs box12133_11_gram271_run0 0 0 4 8 (44501469980220) true = box12133_11_gram271_right := by decide +kernel

private def box12133_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram271_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_11_gram272_run0 : Option (Grid 12) := box12133_11_gram272_run0Rows.map Grid.ofRows
private theorem box12133_11_gram272_run0_eq : (box12133_11_gram271_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_11_gram272_run0 := by decide +kernel

private theorem box12133_11_gram272_run : box12133_11_gram271_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_11_gram272_run0 :=
  box12133_11_gram272_run0_eq

def box12133_11_gram272 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_11_gram272_checked : box12133_11_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram271_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram272_run (by decide +kernel)

private def box12133_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram271_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081))).map Grid.toRows)
private def box12133_11_gram273_run0 : Option (Grid 12) := box12133_11_gram273_run0Rows.map Grid.ofRows
private theorem box12133_11_gram273_run0_eq : (box12133_11_gram271_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081)) = box12133_11_gram273_run0 := by decide +kernel

private theorem box12133_11_gram273_run : box12133_11_gram271_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081) = box12133_11_gram273_run0 :=
  box12133_11_gram273_run0_eq

def box12133_11_gram273 : Tree 12 := .close 8 0xa054a04154a054b8b498509890844081
private theorem box12133_11_gram273_checked : box12133_11_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram271_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram273_run (by decide +kernel)

def box12133_11_gram271 : Tree 12 := .split 10 0xb58151a4a0415490b19850989084908140818031 4 8 (44501469980220) box12133_11_gram272 box12133_11_gram273
private theorem box12133_11_gram271_checked : box12133_11_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram270_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram271_run box12133_11_gram271_left_eq box12133_11_gram271_right_eq box12133_11_gram272_checked box12133_11_gram273_checked

private def box12133_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram270_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b0985098918490814081a8418031))).map Grid.toRows)
private def box12133_11_gram274_run0 : Option (Grid 12) := box12133_11_gram274_run0Rows.map Grid.ofRows
private theorem box12133_11_gram274_run0_eq : (box12133_11_gram270_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b0985098918490814081a8418031)) = box12133_11_gram274_run0 := by decide +kernel

private theorem box12133_11_gram274_run : box12133_11_gram270_right.bind (run row12133Orientation.signs 23 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b0985098918490814081a8418031) = box12133_11_gram274_run0 :=
  box12133_11_gram274_run0_eq

def box12133_11_gram274 : Tree 12 := .close 23 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b0985098918490814081a8418031
private theorem box12133_11_gram274_checked : box12133_11_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram270_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram274_run (by decide +kernel)

def box12133_11_gram270 : Tree 12 := .split 1 0x91a4 1 8 (96597973334866) box12133_11_gram271 box12133_11_gram274
private theorem box12133_11_gram270_checked : box12133_11_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram262_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram270_run box12133_11_gram270_left_eq box12133_11_gram270_right_eq box12133_11_gram271_checked box12133_11_gram274_checked

def box12133_11_gram262 : Tree 12 := .split 1 0x9184 1 10 (139699185165478) box12133_11_gram263 box12133_11_gram270
private theorem box12133_11_gram262_checked : box12133_11_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram261_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram262_run box12133_11_gram262_left_eq box12133_11_gram262_right_eq box12133_11_gram263_checked box12133_11_gram270_checked

private def box12133_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram261_right.bind (run row12133Orientation.signs 8 0x54b8b580b0849041b498b19891844081))).map Grid.toRows)
private def box12133_11_gram275_run0 : Option (Grid 12) := box12133_11_gram275_run0Rows.map Grid.ofRows
private theorem box12133_11_gram275_run0_eq : (box12133_11_gram261_right.bind (run row12133Orientation.signs 8 0x54b8b580b0849041b498b19891844081)) = box12133_11_gram275_run0 := by decide +kernel

private theorem box12133_11_gram275_run : box12133_11_gram261_right.bind (run row12133Orientation.signs 8 0x54b8b580b0849041b498b19891844081) = box12133_11_gram275_run0 :=
  box12133_11_gram275_run0_eq

private def box12133_11_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram275_run0 0 0 1 10 (139699185165478) false).map Grid.toRows)
private def box12133_11_gram275_left : Option (Grid 12) := box12133_11_gram275_leftRows.map Grid.ofRows
private theorem box12133_11_gram275_left_eq : splitChild? row12133Orientation.signs box12133_11_gram275_run0 0 0 1 10 (139699185165478) false = box12133_11_gram275_left := by decide +kernel

private def box12133_11_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram275_run0 0 0 1 10 (139699185165478) true).map Grid.toRows)
private def box12133_11_gram275_right : Option (Grid 12) := box12133_11_gram275_rightRows.map Grid.ofRows
private theorem box12133_11_gram275_right_eq : splitChild? row12133Orientation.signs box12133_11_gram275_run0 0 0 1 10 (139699185165478) true = box12133_11_gram275_right := by decide +kernel

private def box12133_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram275_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_11_gram276_run0 : Option (Grid 12) := box12133_11_gram276_run0Rows.map Grid.ofRows
private theorem box12133_11_gram276_run0_eq : (box12133_11_gram275_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_11_gram276_run0 := by decide +kernel

private theorem box12133_11_gram276_run : box12133_11_gram275_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_11_gram276_run0 :=
  box12133_11_gram276_run0_eq

private def box12133_11_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram276_run0 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box12133_11_gram276_left : Option (Grid 12) := box12133_11_gram276_leftRows.map Grid.ofRows
private theorem box12133_11_gram276_left_eq : splitChild? row12133Orientation.signs box12133_11_gram276_run0 0 0 1 8 (96597973334866) false = box12133_11_gram276_left := by decide +kernel

private def box12133_11_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram276_run0 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box12133_11_gram276_right : Option (Grid 12) := box12133_11_gram276_rightRows.map Grid.ofRows
private theorem box12133_11_gram276_right_eq : splitChild? row12133Orientation.signs box12133_11_gram276_run0 0 0 1 8 (96597973334866) true = box12133_11_gram276_right := by decide +kernel

private def box12133_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram276_left.bind (run row12133Orientation.signs 25 0x4095908550b450a4b05254a054b8b5985098a0b49054a08154a0b5809580a8505098ba85ba84b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_11_gram277_run0 : Option (Grid 12) := box12133_11_gram277_run0Rows.map Grid.ofRows
private theorem box12133_11_gram277_run0_eq : (box12133_11_gram276_left.bind (run row12133Orientation.signs 25 0x4095908550b450a4b05254a054b8b5985098a0b49054a08154a0b5809580a8505098ba85ba84b0849084a0814081a8418031)) = box12133_11_gram277_run0 := by decide +kernel

private theorem box12133_11_gram277_run : box12133_11_gram276_left.bind (run row12133Orientation.signs 25 0x4095908550b450a4b05254a054b8b5985098a0b49054a08154a0b5809580a8505098ba85ba84b0849084a0814081a8418031) = box12133_11_gram277_run0 :=
  box12133_11_gram277_run0_eq

def box12133_11_gram277 : Tree 12 := .close 25 0x4095908550b450a4b05254a054b8b5985098a0b49054a08154a0b5809580a8505098ba85ba84b0849084a0814081a8418031
private theorem box12133_11_gram277_checked : box12133_11_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram276_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram277_run (by decide +kernel)

private def box12133_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram276_right.bind (run row12133Orientation.signs 28 0xba2121b021a0ba40a210b1989185a0b4b1a451a4b05254b8b5985198ba85a041b5809580b280a850a8405098b0849084ba814081a8418031))).map Grid.toRows)
private def box12133_11_gram278_run0 : Option (Grid 12) := box12133_11_gram278_run0Rows.map Grid.ofRows
private theorem box12133_11_gram278_run0_eq : (box12133_11_gram276_right.bind (run row12133Orientation.signs 28 0xba2121b021a0ba40a210b1989185a0b4b1a451a4b05254b8b5985198ba85a041b5809580b280a850a8405098b0849084ba814081a8418031)) = box12133_11_gram278_run0 := by decide +kernel

private theorem box12133_11_gram278_run : box12133_11_gram276_right.bind (run row12133Orientation.signs 28 0xba2121b021a0ba40a210b1989185a0b4b1a451a4b05254b8b5985198ba85a041b5809580b280a850a8405098b0849084ba814081a8418031) = box12133_11_gram278_run0 :=
  box12133_11_gram278_run0_eq

def box12133_11_gram278 : Tree 12 := .close 28 0xba2121b021a0ba40a210b1989185a0b4b1a451a4b05254b8b5985198ba85a041b5809580b280a850a8405098b0849084ba814081a8418031
private theorem box12133_11_gram278_checked : box12133_11_gram278.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram276_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram278_run (by decide +kernel)

def box12133_11_gram276 : Tree 12 := .split 1 0xa041 1 8 (96597973334866) box12133_11_gram277 box12133_11_gram278
private theorem box12133_11_gram276_checked : box12133_11_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram275_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram276_run box12133_11_gram276_left_eq box12133_11_gram276_right_eq box12133_11_gram277_checked box12133_11_gram278_checked

private def box12133_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram275_right.bind (run row12133Orientation.signs 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b73151b8b1a471b3ba85b1a4a840ba8551a4ba81a841a041))).map Grid.toRows)
private def box12133_11_gram279_run0 : Option (Grid 12) := box12133_11_gram279_run0Rows.map Grid.ofRows
private theorem box12133_11_gram279_run0_eq : (box12133_11_gram275_right.bind (run row12133Orientation.signs 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b73151b8b1a471b3ba85b1a4a840ba8551a4ba81a841a041)) = box12133_11_gram279_run0 := by decide +kernel

private theorem box12133_11_gram279_run : box12133_11_gram275_right.bind (run row12133Orientation.signs 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b73151b8b1a471b3ba85b1a4a840ba8551a4ba81a841a041) = box12133_11_gram279_run0 :=
  box12133_11_gram279_run0_eq

def box12133_11_gram279 : Tree 12 := .close 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b73151b8b1a471b3ba85b1a4a840ba8551a4ba81a841a041
private theorem box12133_11_gram279_checked : box12133_11_gram279.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram275_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram279_run (by decide +kernel)

def box12133_11_gram275 : Tree 12 := .split 8 0x54b8b580b0849041b498b19891844081 1 10 (139699185165478) box12133_11_gram276 box12133_11_gram279
private theorem box12133_11_gram275_checked : box12133_11_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram261_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram275_run box12133_11_gram275_left_eq box12133_11_gram275_right_eq box12133_11_gram276_checked box12133_11_gram279_checked

def box12133_11_gram261 : Tree 12 := .split 3 0x904140818031 4 8 (63506969555342) box12133_11_gram262 box12133_11_gram275
private theorem box12133_11_gram261_checked : box12133_11_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram249_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram261_run box12133_11_gram261_left_eq box12133_11_gram261_right_eq box12133_11_gram262_checked box12133_11_gram275_checked

def box12133_11_gram249 : Tree 12 := .split 0 0x0 1 8 (74273345197498) box12133_11_gram250 box12133_11_gram261
private theorem box12133_11_gram249_checked : box12133_11_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram248_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram249_run box12133_11_gram249_left_eq box12133_11_gram249_right_eq box12133_11_gram250_checked box12133_11_gram261_checked

private def box12133_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram248_right.bind (run row12133Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box12133_11_gram280_run0 : Option (Grid 12) := box12133_11_gram280_run0Rows.map Grid.ofRows
private theorem box12133_11_gram280_run0_eq : (box12133_11_gram248_right.bind (run row12133Orientation.signs 2 0xa041a031)) = box12133_11_gram280_run0 := by decide +kernel

private theorem box12133_11_gram280_run : box12133_11_gram248_right.bind (run row12133Orientation.signs 2 0xa041a031) = box12133_11_gram280_run0 :=
  box12133_11_gram280_run0_eq

private def box12133_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram280_run0 0 0 1 8 (74273345197498) false).map Grid.toRows)
private def box12133_11_gram280_left : Option (Grid 12) := box12133_11_gram280_leftRows.map Grid.ofRows
private theorem box12133_11_gram280_left_eq : splitChild? row12133Orientation.signs box12133_11_gram280_run0 0 0 1 8 (74273345197498) false = box12133_11_gram280_left := by decide +kernel

private def box12133_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram280_run0 0 0 1 8 (74273345197498) true).map Grid.toRows)
private def box12133_11_gram280_right : Option (Grid 12) := box12133_11_gram280_rightRows.map Grid.ofRows
private theorem box12133_11_gram280_right_eq : splitChild? row12133Orientation.signs box12133_11_gram280_run0 0 0 1 8 (74273345197498) true = box12133_11_gram280_right := by decide +kernel

private def box12133_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram280_left.bind (run row12133Orientation.signs 32 0xb198904191a48073a98070a38073a3419041431091a470a34081a341a980431080734081904191a470a38073a341a980431070a34081a34190418073438170814081a8318731))).map Grid.toRows)
private def box12133_11_gram281_run0 : Option (Grid 12) := box12133_11_gram281_run0Rows.map Grid.ofRows
private theorem box12133_11_gram281_run0_eq : (box12133_11_gram280_left.bind (run row12133Orientation.signs 32 0xb198904191a48073a98070a38073a3419041431091a470a34081a341a980431080734081904191a470a38073a341a980431070a34081a34190418073438170814081a8318731)) = box12133_11_gram281_run0 := by decide +kernel

private def box12133_11_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram281_run0.bind (run row12133Orientation.signs 3 0xb198904191a4))).map Grid.toRows)
private def box12133_11_gram281_run32 : Option (Grid 12) := box12133_11_gram281_run32Rows.map Grid.ofRows
private theorem box12133_11_gram281_run32_eq : (box12133_11_gram281_run0.bind (run row12133Orientation.signs 3 0xb198904191a4)) = box12133_11_gram281_run32 := by decide +kernel

private theorem box12133_11_gram281_run : box12133_11_gram280_left.bind (run row12133Orientation.signs 35 0xb198904191a48073a98070a38073a3419041431091a470a34081a341a980431080734081904191a470a38073a341a980431070a34081a34190418073438170814081a8318731) = box12133_11_gram281_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb198904191a48073a98070a38073a3419041431091a470a34081a341a980431080734081904191a470a38073a341a980431070a34081a34190418073438170814081a8318731 box12133_11_gram281_run0_eq (box12133_11_gram281_run32_eq)

private def box12133_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram281_run32 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram281_left : Option (Grid 12) := box12133_11_gram281_leftRows.map Grid.ofRows
private theorem box12133_11_gram281_left_eq : splitChild? row12133Orientation.signs box12133_11_gram281_run32 0 0 4 8 (63506969555342) false = box12133_11_gram281_left := by decide +kernel

private def box12133_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram281_run32 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram281_right : Option (Grid 12) := box12133_11_gram281_rightRows.map Grid.ofRows
private theorem box12133_11_gram281_right_eq : splitChild? row12133Orientation.signs box12133_11_gram281_run32 0 0 4 8 (63506969555342) true = box12133_11_gram281_right := by decide +kernel

private def box12133_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram281_left.bind (run row12133Orientation.signs 32 0x908590a450a4a0434081a3415490a95043105098908550a48073a0437081408190415490509891a470a450a471b374838073a0437081a34190415490a9404310b198509891a490a470a4908471b3a04374814081a980))).map Grid.toRows)
private def box12133_11_gram282_run0 : Option (Grid 12) := box12133_11_gram282_run0Rows.map Grid.ofRows
private theorem box12133_11_gram282_run0_eq : (box12133_11_gram281_left.bind (run row12133Orientation.signs 32 0x908590a450a4a0434081a3415490a95043105098908550a48073a0437081408190415490509891a470a450a471b374838073a0437081a34190415490a9404310b198509891a490a470a4908471b3a04374814081a980)) = box12133_11_gram282_run0 := by decide +kernel

private def box12133_11_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram282_run0.bind (run row12133Orientation.signs 11 0x908590a450a4a0434081a3415490a950431050989085))).map Grid.toRows)
private def box12133_11_gram282_run32 : Option (Grid 12) := box12133_11_gram282_run32Rows.map Grid.ofRows
private theorem box12133_11_gram282_run32_eq : (box12133_11_gram282_run0.bind (run row12133Orientation.signs 11 0x908590a450a4a0434081a3415490a950431050989085)) = box12133_11_gram282_run32 := by decide +kernel

private theorem box12133_11_gram282_run : box12133_11_gram281_left.bind (run row12133Orientation.signs 43 0x908590a450a4a0434081a3415490a95043105098908550a48073a0437081408190415490509891a470a450a471b374838073a0437081a34190415490a9404310b198509891a490a470a4908471b3a04374814081a980) = box12133_11_gram282_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x908590a450a4a0434081a3415490a95043105098908550a48073a0437081408190415490509891a470a450a471b374838073a0437081a34190415490a9404310b198509891a490a470a4908471b3a04374814081a980 box12133_11_gram282_run0_eq (box12133_11_gram282_run32_eq)

def box12133_11_gram282 : Tree 12 := .close 43 0x908590a450a4a0434081a3415490a95043105098908550a48073a0437081408190415490509891a470a450a471b374838073a0437081a34190415490a9404310b198509891a490a470a4908471b3a04374814081a980
private theorem box12133_11_gram282_checked : box12133_11_gram282.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram281_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram282_run (by decide +kernel)

private def box12133_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram281_right.bind (run row12133Orientation.signs 10 0xa1b4ba73ba41a3414310b498438140818041ba31))).map Grid.toRows)
private def box12133_11_gram283_run0 : Option (Grid 12) := box12133_11_gram283_run0Rows.map Grid.ofRows
private theorem box12133_11_gram283_run0_eq : (box12133_11_gram281_right.bind (run row12133Orientation.signs 10 0xa1b4ba73ba41a3414310b498438140818041ba31)) = box12133_11_gram283_run0 := by decide +kernel

private theorem box12133_11_gram283_run : box12133_11_gram281_right.bind (run row12133Orientation.signs 10 0xa1b4ba73ba41a3414310b498438140818041ba31) = box12133_11_gram283_run0 :=
  box12133_11_gram283_run0_eq

def box12133_11_gram283 : Tree 12 := .close 10 0xa1b4ba73ba41a3414310b498438140818041ba31
private theorem box12133_11_gram283_checked : box12133_11_gram283.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram281_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram283_run (by decide +kernel)

def box12133_11_gram281 : Tree 12 := .split 35 0xb198904191a48073a98070a38073a3419041431091a470a34081a341a980431080734081904191a470a38073a341a980431070a34081a34190418073438170814081a8318731 4 8 (63506969555342) box12133_11_gram282 box12133_11_gram283
private theorem box12133_11_gram281_checked : box12133_11_gram281.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram280_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram281_run box12133_11_gram281_left_eq box12133_11_gram281_right_eq box12133_11_gram282_checked box12133_11_gram283_checked

private def box12133_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram280_right.bind (run row12133Orientation.signs 4 0x904191a440818031))).map Grid.toRows)
private def box12133_11_gram284_run0 : Option (Grid 12) := box12133_11_gram284_run0Rows.map Grid.ofRows
private theorem box12133_11_gram284_run0_eq : (box12133_11_gram280_right.bind (run row12133Orientation.signs 4 0x904191a440818031)) = box12133_11_gram284_run0 := by decide +kernel

private theorem box12133_11_gram284_run : box12133_11_gram280_right.bind (run row12133Orientation.signs 4 0x904191a440818031) = box12133_11_gram284_run0 :=
  box12133_11_gram284_run0_eq

private def box12133_11_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram284_run0 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram284_left : Option (Grid 12) := box12133_11_gram284_leftRows.map Grid.ofRows
private theorem box12133_11_gram284_left_eq : splitChild? row12133Orientation.signs box12133_11_gram284_run0 0 0 4 8 (63506969555342) false = box12133_11_gram284_left := by decide +kernel

private def box12133_11_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram284_run0 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram284_right : Option (Grid 12) := box12133_11_gram284_rightRows.map Grid.ofRows
private theorem box12133_11_gram284_right_eq : splitChild? row12133Orientation.signs box12133_11_gram284_run0 0 0 4 8 (63506969555342) true = box12133_11_gram284_right := by decide +kernel

private def box12133_11_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram284_left.bind (run row12133Orientation.signs 22 0x54b8b58151a454b8b58151a454b8b58151a454a05490b198b0985098908191a4a94191a4a941b49891849084))).map Grid.toRows)
private def box12133_11_gram285_run0 : Option (Grid 12) := box12133_11_gram285_run0Rows.map Grid.ofRows
private theorem box12133_11_gram285_run0_eq : (box12133_11_gram284_left.bind (run row12133Orientation.signs 22 0x54b8b58151a454b8b58151a454b8b58151a454a05490b198b0985098908191a4a94191a4a941b49891849084)) = box12133_11_gram285_run0 := by decide +kernel

private theorem box12133_11_gram285_run : box12133_11_gram284_left.bind (run row12133Orientation.signs 22 0x54b8b58151a454b8b58151a454b8b58151a454a05490b198b0985098908191a4a94191a4a941b49891849084) = box12133_11_gram285_run0 :=
  box12133_11_gram285_run0_eq

private def box12133_11_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram285_run0 0 0 1 10 (185315064473896) false).map Grid.toRows)
private def box12133_11_gram285_left : Option (Grid 12) := box12133_11_gram285_leftRows.map Grid.ofRows
private theorem box12133_11_gram285_left_eq : splitChild? row12133Orientation.signs box12133_11_gram285_run0 0 0 1 10 (185315064473896) false = box12133_11_gram285_left := by decide +kernel

private def box12133_11_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram285_run0 0 0 1 10 (185315064473896) true).map Grid.toRows)
private def box12133_11_gram285_right : Option (Grid 12) := box12133_11_gram285_rightRows.map Grid.ofRows
private theorem box12133_11_gram285_right_eq : splitChild? row12133Orientation.signs box12133_11_gram285_run0 0 0 1 10 (185315064473896) true = box12133_11_gram285_right := by decide +kernel

private def box12133_11_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram285_left.bind (run row12133Orientation.signs 14 0x10b3b052b2a1ba81b581a250215051a950a9ba8550a4a941a841a031))).map Grid.toRows)
private def box12133_11_gram286_run0 : Option (Grid 12) := box12133_11_gram286_run0Rows.map Grid.ofRows
private theorem box12133_11_gram286_run0_eq : (box12133_11_gram285_left.bind (run row12133Orientation.signs 14 0x10b3b052b2a1ba81b581a250215051a950a9ba8550a4a941a841a031)) = box12133_11_gram286_run0 := by decide +kernel

private theorem box12133_11_gram286_run : box12133_11_gram285_left.bind (run row12133Orientation.signs 14 0x10b3b052b2a1ba81b581a250215051a950a9ba8550a4a941a841a031) = box12133_11_gram286_run0 :=
  box12133_11_gram286_run0_eq

def box12133_11_gram286 : Tree 12 := .close 14 0x10b3b052b2a1ba81b581a250215051a950a9ba8550a4a941a841a031
private theorem box12133_11_gram286_checked : box12133_11_gram286.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram285_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram286_run (by decide +kernel)

private def box12133_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram285_right.bind (run row12133Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12133_11_gram287_run0 : Option (Grid 12) := box12133_11_gram287_run0Rows.map Grid.ofRows
private theorem box12133_11_gram287_run0_eq : (box12133_11_gram285_right.bind (run row12133Orientation.signs 1 0xa031)) = box12133_11_gram287_run0 := by decide +kernel

private theorem box12133_11_gram287_run : box12133_11_gram285_right.bind (run row12133Orientation.signs 1 0xa031) = box12133_11_gram287_run0 :=
  box12133_11_gram287_run0_eq

def box12133_11_gram287 : Tree 12 := .close 1 0xa031
private theorem box12133_11_gram287_checked : box12133_11_gram287.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram285_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram287_run (by decide +kernel)

def box12133_11_gram285 : Tree 12 := .split 22 0x54b8b58151a454b8b58151a454b8b58151a454a05490b198b0985098908191a4a94191a4a941b49891849084 1 10 (185315064473896) box12133_11_gram286 box12133_11_gram287
private theorem box12133_11_gram285_checked : box12133_11_gram285.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram284_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram285_run box12133_11_gram285_left_eq box12133_11_gram285_right_eq box12133_11_gram286_checked box12133_11_gram287_checked

private def box12133_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram284_right.bind (run row12133Orientation.signs 21 0x108551a45490908550a454b8b58151a454b8b58151a454b8b540b184b08454a0b498b198509890844081))).map Grid.toRows)
private def box12133_11_gram288_run0 : Option (Grid 12) := box12133_11_gram288_run0Rows.map Grid.ofRows
private theorem box12133_11_gram288_run0_eq : (box12133_11_gram284_right.bind (run row12133Orientation.signs 21 0x108551a45490908550a454b8b58151a454b8b58151a454b8b540b184b08454a0b498b198509890844081)) = box12133_11_gram288_run0 := by decide +kernel

private theorem box12133_11_gram288_run : box12133_11_gram284_right.bind (run row12133Orientation.signs 21 0x108551a45490908550a454b8b58151a454b8b58151a454b8b540b184b08454a0b498b198509890844081) = box12133_11_gram288_run0 :=
  box12133_11_gram288_run0_eq

def box12133_11_gram288 : Tree 12 := .close 21 0x108551a45490908550a454b8b58151a454b8b58151a454b8b540b184b08454a0b498b198509890844081
private theorem box12133_11_gram288_checked : box12133_11_gram288.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram284_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram288_run (by decide +kernel)

def box12133_11_gram284 : Tree 12 := .split 4 0x904191a440818031 4 8 (63506969555342) box12133_11_gram285 box12133_11_gram288
private theorem box12133_11_gram284_checked : box12133_11_gram284.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram280_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram284_run box12133_11_gram284_left_eq box12133_11_gram284_right_eq box12133_11_gram285_checked box12133_11_gram288_checked

def box12133_11_gram280 : Tree 12 := .split 2 0xa041a031 1 8 (74273345197498) box12133_11_gram281 box12133_11_gram284
private theorem box12133_11_gram280_checked : box12133_11_gram280.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram248_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram280_run box12133_11_gram280_left_eq box12133_11_gram280_right_eq box12133_11_gram281_checked box12133_11_gram284_checked

def box12133_11_gram248 : Tree 12 := .split 0 0x0 1 10 (162539828117554) box12133_11_gram249 box12133_11_gram280
private theorem box12133_11_gram248_checked : box12133_11_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram247_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram248_run box12133_11_gram248_left_eq box12133_11_gram248_right_eq box12133_11_gram249_checked box12133_11_gram280_checked

private def box12133_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram247_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a49184a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b49891844381))).map Grid.toRows)
private def box12133_11_gram289_run0 : Option (Grid 12) := box12133_11_gram289_run0Rows.map Grid.ofRows
private theorem box12133_11_gram289_run0_eq : (box12133_11_gram247_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a49184a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b49891844381)) = box12133_11_gram289_run0 := by decide +kernel

private def box12133_11_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram289_run0.bind (run row12133Orientation.signs 3 0xa1959185a9b4))).map Grid.toRows)
private def box12133_11_gram289_run32 : Option (Grid 12) := box12133_11_gram289_run32Rows.map Grid.ofRows
private theorem box12133_11_gram289_run32_eq : (box12133_11_gram289_run0.bind (run row12133Orientation.signs 3 0xa1959185a9b4)) = box12133_11_gram289_run32 := by decide +kernel

private theorem box12133_11_gram289_run : box12133_11_gram247_right.bind (run row12133Orientation.signs 35 0xa1959185a9b481b451b451a49184a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b49891844381) = box12133_11_gram289_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa1959185a9b481b451b451a49184a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b49891844381 box12133_11_gram289_run0_eq (box12133_11_gram289_run32_eq)

def box12133_11_gram289 : Tree 12 := .close 35 0xa1959185a9b481b451b451a49184a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b49891844381
private theorem box12133_11_gram289_checked : box12133_11_gram289.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram247_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram289_run (by decide +kernel)

def box12133_11_gram247 : Tree 12 := .split 0 0x0 4 8 (101517968705586) box12133_11_gram248 box12133_11_gram289
theorem box12133_11_gram247_checked : box12133_11_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram246_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram247_run box12133_11_gram247_left_eq box12133_11_gram247_right_eq box12133_11_gram248_checked box12133_11_gram289_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
