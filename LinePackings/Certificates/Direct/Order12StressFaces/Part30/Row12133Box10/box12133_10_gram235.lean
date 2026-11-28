module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_10_gram235_run : box12133_10_gram234_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram234_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram234_left

private def box12133_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram234_left 0 0 4 8 (100724898904024) false).map Grid.toRows)
private def box12133_10_gram235_left : Option (Grid 12) := box12133_10_gram235_leftRows.map Grid.ofRows
private theorem box12133_10_gram235_left_eq : splitChild? row12133Orientation.signs box12133_10_gram234_left 0 0 4 8 (100724898904024) false = box12133_10_gram235_left := by decide +kernel

private def box12133_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram234_left 0 0 4 8 (100724898904024) true).map Grid.toRows)
private def box12133_10_gram235_right : Option (Grid 12) := box12133_10_gram235_rightRows.map Grid.ofRows
private theorem box12133_10_gram235_right_eq : splitChild? row12133Orientation.signs box12133_10_gram234_left 0 0 4 8 (100724898904024) true = box12133_10_gram235_right := by decide +kernel

private theorem box12133_10_gram236_run : box12133_10_gram235_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram235_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram235_left

private def box12133_10_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram235_left 0 0 1 10 (161990188302143) false).map Grid.toRows)
private def box12133_10_gram236_left : Option (Grid 12) := box12133_10_gram236_leftRows.map Grid.ofRows
private theorem box12133_10_gram236_left_eq : splitChild? row12133Orientation.signs box12133_10_gram235_left 0 0 1 10 (161990188302143) false = box12133_10_gram236_left := by decide +kernel

private def box12133_10_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram235_left 0 0 1 10 (161990188302143) true).map Grid.toRows)
private def box12133_10_gram236_right : Option (Grid 12) := box12133_10_gram236_rightRows.map Grid.ofRows
private theorem box12133_10_gram236_right_eq : splitChild? row12133Orientation.signs box12133_10_gram235_left 0 0 1 10 (161990188302143) true = box12133_10_gram236_right := by decide +kernel

private theorem box12133_10_gram237_run : box12133_10_gram236_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram236_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram236_left

private def box12133_10_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram236_left 0 0 1 8 (73411554828950) false).map Grid.toRows)
private def box12133_10_gram237_left : Option (Grid 12) := box12133_10_gram237_leftRows.map Grid.ofRows
private theorem box12133_10_gram237_left_eq : splitChild? row12133Orientation.signs box12133_10_gram236_left 0 0 1 8 (73411554828950) false = box12133_10_gram237_left := by decide +kernel

private def box12133_10_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram236_left 0 0 1 8 (73411554828950) true).map Grid.toRows)
private def box12133_10_gram237_right : Option (Grid 12) := box12133_10_gram237_rightRows.map Grid.ofRows
private theorem box12133_10_gram237_right_eq : splitChild? row12133Orientation.signs box12133_10_gram236_left 0 0 1 8 (73411554828950) true = box12133_10_gram237_right := by decide +kernel

private def box12133_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram237_left.bind (run row12133Orientation.signs 5 0xa0414310618343814081))).map Grid.toRows)
private def box12133_10_gram238_run0 : Option (Grid 12) := box12133_10_gram238_run0Rows.map Grid.ofRows
private theorem box12133_10_gram238_run0_eq : (box12133_10_gram237_left.bind (run row12133Orientation.signs 5 0xa0414310618343814081)) = box12133_10_gram238_run0 := by decide +kernel

private theorem box12133_10_gram238_run : box12133_10_gram237_left.bind (run row12133Orientation.signs 5 0xa0414310618343814081) = box12133_10_gram238_run0 :=
  box12133_10_gram238_run0_eq

private def box12133_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram238_run0 0 0 4 8 (62565308884137) false).map Grid.toRows)
private def box12133_10_gram238_left : Option (Grid 12) := box12133_10_gram238_leftRows.map Grid.ofRows
private theorem box12133_10_gram238_left_eq : splitChild? row12133Orientation.signs box12133_10_gram238_run0 0 0 4 8 (62565308884137) false = box12133_10_gram238_left := by decide +kernel

private def box12133_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram238_run0 0 0 4 8 (62565308884137) true).map Grid.toRows)
private def box12133_10_gram238_right : Option (Grid 12) := box12133_10_gram238_rightRows.map Grid.ofRows
private theorem box12133_10_gram238_right_eq : splitChild? row12133Orientation.signs box12133_10_gram238_run0 0 0 4 8 (62565308884137) true = box12133_10_gram238_right := by decide +kernel

private def box12133_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram238_left.bind (run row12133Orientation.signs 3 0xb49864a74081))).map Grid.toRows)
private def box12133_10_gram239_run0 : Option (Grid 12) := box12133_10_gram239_run0Rows.map Grid.ofRows
private theorem box12133_10_gram239_run0_eq : (box12133_10_gram238_left.bind (run row12133Orientation.signs 3 0xb49864a74081)) = box12133_10_gram239_run0 := by decide +kernel

private theorem box12133_10_gram239_run : box12133_10_gram238_left.bind (run row12133Orientation.signs 3 0xb49864a74081) = box12133_10_gram239_run0 :=
  box12133_10_gram239_run0_eq

private def box12133_10_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram239_run0 0 0 1 10 (139059443395827) false).map Grid.toRows)
private def box12133_10_gram239_left : Option (Grid 12) := box12133_10_gram239_leftRows.map Grid.ofRows
private theorem box12133_10_gram239_left_eq : splitChild? row12133Orientation.signs box12133_10_gram239_run0 0 0 1 10 (139059443395827) false = box12133_10_gram239_left := by decide +kernel

private def box12133_10_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram239_run0 0 0 1 10 (139059443395827) true).map Grid.toRows)
private def box12133_10_gram239_right : Option (Grid 12) := box12133_10_gram239_rightRows.map Grid.ofRows
private theorem box12133_10_gram239_right_eq : splitChild? row12133Orientation.signs box12133_10_gram239_run0 0 0 1 10 (139059443395827) true = box12133_10_gram239_right := by decide +kernel

private def box12133_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram239_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_10_gram240_run0 : Option (Grid 12) := box12133_10_gram240_run0Rows.map Grid.ofRows
private theorem box12133_10_gram240_run0_eq : (box12133_10_gram239_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_10_gram240_run0 := by decide +kernel

private theorem box12133_10_gram240_run : box12133_10_gram239_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_10_gram240_run0 :=
  box12133_10_gram240_run0_eq

private def box12133_10_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram240_run0 0 0 1 8 (51004867614646) false).map Grid.toRows)
private def box12133_10_gram240_left : Option (Grid 12) := box12133_10_gram240_leftRows.map Grid.ofRows
private theorem box12133_10_gram240_left_eq : splitChild? row12133Orientation.signs box12133_10_gram240_run0 0 0 1 8 (51004867614646) false = box12133_10_gram240_left := by decide +kernel

private def box12133_10_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram240_run0 0 0 1 8 (51004867614646) true).map Grid.toRows)
private def box12133_10_gram240_right : Option (Grid 12) := box12133_10_gram240_rightRows.map Grid.ofRows
private theorem box12133_10_gram240_right_eq : splitChild? row12133Orientation.signs box12133_10_gram240_run0 0 0 1 8 (51004867614646) true = box12133_10_gram240_right := by decide +kernel

private def box12133_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram240_left.bind (run row12133Orientation.signs 17 0x40b3b062b27121304310321021a06084b783b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_10_gram241_run0 : Option (Grid 12) := box12133_10_gram241_run0Rows.map Grid.ofRows
private theorem box12133_10_gram241_run0_eq : (box12133_10_gram240_left.bind (run row12133Orientation.signs 17 0x40b3b062b27121304310321021a06084b783b1834381a08140818671a84180418731)) = box12133_10_gram241_run0 := by decide +kernel

private theorem box12133_10_gram241_run : box12133_10_gram240_left.bind (run row12133Orientation.signs 17 0x40b3b062b27121304310321021a06084b783b1834381a08140818671a84180418731) = box12133_10_gram241_run0 :=
  box12133_10_gram241_run0_eq

def box12133_10_gram241 : Tree 12 := .close 17 0x40b3b062b27121304310321021a06084b783b1834381a08140818671a84180418731
private theorem box12133_10_gram241_checked : box12133_10_gram241.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram240_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram241_run (by decide +kernel)

private def box12133_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram240_right.bind (run row12133Orientation.signs 32 0x6084b062b2a18671ba4032406420612042106084b062b2a121306420a28560848671ba40824032406420612042102130ba85b580324050a942a0a940a840ba81a341a041904143104210b198b08490846084438140818671a84187318031))).map Grid.toRows)
private def box12133_10_gram242_run0 : Option (Grid 12) := box12133_10_gram242_run0Rows.map Grid.ofRows
private theorem box12133_10_gram242_run0_eq : (box12133_10_gram240_right.bind (run row12133Orientation.signs 32 0x6084b062b2a18671ba4032406420612042106084b062b2a121306420a28560848671ba40824032406420612042102130ba85b580324050a942a0a940a840ba81a341a041904143104210b198b08490846084438140818671a84187318031)) = box12133_10_gram242_run0 := by decide +kernel

private def box12133_10_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram242_run0.bind (run row12133Orientation.signs 15 0x6084b062b2a18671ba4032406420612042106084b062b2a121306420a285))).map Grid.toRows)
private def box12133_10_gram242_run32 : Option (Grid 12) := box12133_10_gram242_run32Rows.map Grid.ofRows
private theorem box12133_10_gram242_run32_eq : (box12133_10_gram242_run0.bind (run row12133Orientation.signs 15 0x6084b062b2a18671ba4032406420612042106084b062b2a121306420a285)) = box12133_10_gram242_run32 := by decide +kernel

private theorem box12133_10_gram242_run : box12133_10_gram240_right.bind (run row12133Orientation.signs 47 0x6084b062b2a18671ba4032406420612042106084b062b2a121306420a28560848671ba40824032406420612042102130ba85b580324050a942a0a940a840ba81a341a041904143104210b198b08490846084438140818671a84187318031) = box12133_10_gram242_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0x6084b062b2a18671ba4032406420612042106084b062b2a121306420a28560848671ba40824032406420612042102130ba85b580324050a942a0a940a840ba81a341a041904143104210b198b08490846084438140818671a84187318031 box12133_10_gram242_run0_eq (box12133_10_gram242_run32_eq)

private def box12133_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram242_run32 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram242_left : Option (Grid 12) := box12133_10_gram242_leftRows.map Grid.ofRows
private theorem box12133_10_gram242_left_eq : splitChild? row12133Orientation.signs box12133_10_gram242_run32 0 0 4 8 (43485513874193) false = box12133_10_gram242_left := by decide +kernel

private def box12133_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram242_run32 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram242_right : Option (Grid 12) := box12133_10_gram242_rightRows.map Grid.ofRows
private theorem box12133_10_gram242_right_eq : splitChild? row12133Orientation.signs box12133_10_gram242_run32 0 0 4 8 (43485513874193) true = box12133_10_gram242_right := by decide +kernel

private def box12133_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram242_left.bind (run row12133Orientation.signs 31 0xba21b1a0ba40ba2021baba85a285b184b084b5a3a0b2b062b2a1ba408240421053a8b498b198ba85a2859184b0846084b062b2a1a841ba40a84082402130))).map Grid.toRows)
private def box12133_10_gram243_run0 : Option (Grid 12) := box12133_10_gram243_run0Rows.map Grid.ofRows
private theorem box12133_10_gram243_run0_eq : (box12133_10_gram242_left.bind (run row12133Orientation.signs 31 0xba21b1a0ba40ba2021baba85a285b184b084b5a3a0b2b062b2a1ba408240421053a8b498b198ba85a2859184b0846084b062b2a1a841ba40a84082402130)) = box12133_10_gram243_run0 := by decide +kernel

private theorem box12133_10_gram243_run : box12133_10_gram242_left.bind (run row12133Orientation.signs 31 0xba21b1a0ba40ba2021baba85a285b184b084b5a3a0b2b062b2a1ba408240421053a8b498b198ba85a2859184b0846084b062b2a1a841ba40a84082402130) = box12133_10_gram243_run0 :=
  box12133_10_gram243_run0_eq

def box12133_10_gram243 : Tree 12 := .close 31 0xba21b1a0ba40ba2021baba85a285b184b084b5a3a0b2b062b2a1ba408240421053a8b498b198ba85a2859184b0846084b062b2a1a841ba40a84082402130
private theorem box12133_10_gram243_checked : box12133_10_gram243.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram242_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram243_run (by decide +kernel)

private def box12133_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram242_right.bind (run row12133Orientation.signs 16 0xba2121b0ba40b240b498b198b098ba85918490848043b062b2a14381ba40a840))).map Grid.toRows)
private def box12133_10_gram244_run0 : Option (Grid 12) := box12133_10_gram244_run0Rows.map Grid.ofRows
private theorem box12133_10_gram244_run0_eq : (box12133_10_gram242_right.bind (run row12133Orientation.signs 16 0xba2121b0ba40b240b498b198b098ba85918490848043b062b2a14381ba40a840)) = box12133_10_gram244_run0 := by decide +kernel

private theorem box12133_10_gram244_run : box12133_10_gram242_right.bind (run row12133Orientation.signs 16 0xba2121b0ba40b240b498b198b098ba85918490848043b062b2a14381ba40a840) = box12133_10_gram244_run0 :=
  box12133_10_gram244_run0_eq

def box12133_10_gram244 : Tree 12 := .close 16 0xba2121b0ba40b240b498b198b098ba85918490848043b062b2a14381ba40a840
private theorem box12133_10_gram244_checked : box12133_10_gram244.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram242_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram244_run (by decide +kernel)

def box12133_10_gram242 : Tree 12 := .split 47 0x6084b062b2a18671ba4032406420612042106084b062b2a121306420a28560848671ba40824032406420612042102130ba85b580324050a942a0a940a840ba81a341a041904143104210b198b08490846084438140818671a84187318031 4 8 (43485513874193) box12133_10_gram243 box12133_10_gram244
private theorem box12133_10_gram242_checked : box12133_10_gram242.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram240_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram242_run box12133_10_gram242_left_eq box12133_10_gram242_right_eq box12133_10_gram243_checked box12133_10_gram244_checked

def box12133_10_gram240 : Tree 12 := .split 1 0xa041 1 8 (51004867614646) box12133_10_gram241 box12133_10_gram242
private theorem box12133_10_gram240_checked : box12133_10_gram240.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram239_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram240_run box12133_10_gram240_left_eq box12133_10_gram240_right_eq box12133_10_gram241_checked box12133_10_gram242_checked

private def box12133_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram239_right.bind (run row12133Orientation.signs 6 0x9041a840b19891a4a341a041))).map Grid.toRows)
private def box12133_10_gram245_run0 : Option (Grid 12) := box12133_10_gram245_run0Rows.map Grid.ofRows
private theorem box12133_10_gram245_run0_eq : (box12133_10_gram239_right.bind (run row12133Orientation.signs 6 0x9041a840b19891a4a341a041)) = box12133_10_gram245_run0 := by decide +kernel

private theorem box12133_10_gram245_run : box12133_10_gram239_right.bind (run row12133Orientation.signs 6 0x9041a840b19891a4a341a041) = box12133_10_gram245_run0 :=
  box12133_10_gram245_run0_eq

private def box12133_10_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram245_run0 0 0 1 8 (51004867614646) false).map Grid.toRows)
private def box12133_10_gram245_left : Option (Grid 12) := box12133_10_gram245_leftRows.map Grid.ofRows
private theorem box12133_10_gram245_left_eq : splitChild? row12133Orientation.signs box12133_10_gram245_run0 0 0 1 8 (51004867614646) false = box12133_10_gram245_left := by decide +kernel

private def box12133_10_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram245_run0 0 0 1 8 (51004867614646) true).map Grid.toRows)
private def box12133_10_gram245_right : Option (Grid 12) := box12133_10_gram245_rightRows.map Grid.ofRows
private theorem box12133_10_gram245_right_eq : splitChild? row12133Orientation.signs box12133_10_gram245_run0 0 0 1 8 (51004867614646) true = box12133_10_gram245_right := by decide +kernel

private def box12133_10_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram245_left.bind (run row12133Orientation.signs 32 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671a841a34190418731843140316480ba40a940a84064204310421053a8b0769084608471b342a3b1836183b043ba81b7814381a081708140818671a84180418731))).map Grid.toRows)
private def box12133_10_gram246_run0 : Option (Grid 12) := box12133_10_gram246_run0Rows.map Grid.ofRows
private theorem box12133_10_gram246_run0_eq : (box12133_10_gram245_left.bind (run row12133Orientation.signs 32 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671a841a34190418731843140316480ba40a940a84064204310421053a8b0769084608471b342a3b1836183b043ba81b7814381a081708140818671a84180418731)) = box12133_10_gram246_run0 := by decide +kernel

private def box12133_10_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram246_run0.bind (run row12133Orientation.signs 32 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671))).map Grid.toRows)
private def box12133_10_gram246_run32 : Option (Grid 12) := box12133_10_gram246_run32Rows.map Grid.ofRows
private theorem box12133_10_gram246_run32_eq : (box12133_10_gram246_run0.bind (run row12133Orientation.signs 32 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671)) = box12133_10_gram246_run32 := by decide +kernel

private def box12133_10_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram246_run32.bind (run row12133Orientation.signs 22 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a196814081))).map Grid.toRows)
private def box12133_10_gram246_run64 : Option (Grid 12) := box12133_10_gram246_run64Rows.map Grid.ofRows
private theorem box12133_10_gram246_run64_eq : (box12133_10_gram246_run32.bind (run row12133Orientation.signs 22 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a196814081)) = box12133_10_gram246_run64 := by decide +kernel

private theorem box12133_10_gram246_run : box12133_10_gram245_left.bind (run row12133Orientation.signs 86 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671a841a34190418731843140316480ba40a940a84064204310421053a8b0769084608471b342a3b1836183b043ba81b7814381a081708140818671a84180418731) = box12133_10_gram246_run64 :=
  run_from_eq row12133Orientation.signs 32 54 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671a841a34190418731843140316480ba40a940a84064204310421053a8b0769084608471b342a3b1836183b043ba81b7814381a081708140818671a84180418731 box12133_10_gram246_run0_eq (run_from_eq row12133Orientation.signs 32 22 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671 box12133_10_gram246_run32_eq (box12133_10_gram246_run64_eq))

def box12133_10_gram246 : Tree 12 := .close 86 0xa92192a021a0a2909180a940213032ba90ba92b6a095ba85b285a28592a4b584b5a354a3b062b2a1968140818671a841a3419041843154a06180ba40a940a840534082404310421050a996b854b8b4985098b076ba85a285618490846084b5a342a3ba73a081708140818671a841a34190418731843140316480ba40a940a84064204310421053a8b0769084608471b342a3b1836183b043ba81b7814381a081708140818671a84180418731
private theorem box12133_10_gram246_checked : box12133_10_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram245_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram246_run (by decide +kernel)

private def box12133_10_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram245_right.bind (run row12133Orientation.signs 32 0xa052a2b0b2a0a250ba40b0a950a9a095ba85b052b2a1ba81b580a250a940a84050a990a5a095ba85a940a095908550a9a940a8405098a0419041b580b08490844081a8418031))).map Grid.toRows)
private def box12133_10_gram247_run0 : Option (Grid 12) := box12133_10_gram247_run0Rows.map Grid.ofRows
private theorem box12133_10_gram247_run0_eq : (box12133_10_gram245_right.bind (run row12133Orientation.signs 32 0xa052a2b0b2a0a250ba40b0a950a9a095ba85b052b2a1ba81b580a250a940a84050a990a5a095ba85a940a095908550a9a940a8405098a0419041b580b08490844081a8418031)) = box12133_10_gram247_run0 := by decide +kernel

private def box12133_10_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram247_run0.bind (run row12133Orientation.signs 3 0xa052a2b0b2a0))).map Grid.toRows)
private def box12133_10_gram247_run32 : Option (Grid 12) := box12133_10_gram247_run32Rows.map Grid.ofRows
private theorem box12133_10_gram247_run32_eq : (box12133_10_gram247_run0.bind (run row12133Orientation.signs 3 0xa052a2b0b2a0)) = box12133_10_gram247_run32 := by decide +kernel

private theorem box12133_10_gram247_run : box12133_10_gram245_right.bind (run row12133Orientation.signs 35 0xa052a2b0b2a0a250ba40b0a950a9a095ba85b052b2a1ba81b580a250a940a84050a990a5a095ba85a940a095908550a9a940a8405098a0419041b580b08490844081a8418031) = box12133_10_gram247_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa052a2b0b2a0a250ba40b0a950a9a095ba85b052b2a1ba81b580a250a940a84050a990a5a095ba85a940a095908550a9a940a8405098a0419041b580b08490844081a8418031 box12133_10_gram247_run0_eq (box12133_10_gram247_run32_eq)

def box12133_10_gram247 : Tree 12 := .close 35 0xa052a2b0b2a0a250ba40b0a950a9a095ba85b052b2a1ba81b580a250a940a84050a990a5a095ba85a940a095908550a9a940a8405098a0419041b580b08490844081a8418031
private theorem box12133_10_gram247_checked : box12133_10_gram247.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram245_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram247_run (by decide +kernel)

def box12133_10_gram245 : Tree 12 := .split 6 0x9041a840b19891a4a341a041 1 8 (51004867614646) box12133_10_gram246 box12133_10_gram247
private theorem box12133_10_gram245_checked : box12133_10_gram245.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram239_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram245_run box12133_10_gram245_left_eq box12133_10_gram245_right_eq box12133_10_gram246_checked box12133_10_gram247_checked

def box12133_10_gram239 : Tree 12 := .split 3 0xb49864a74081 1 10 (139059443395827) box12133_10_gram240 box12133_10_gram245
private theorem box12133_10_gram239_checked : box12133_10_gram239.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram238_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram239_run box12133_10_gram239_left_eq box12133_10_gram239_right_eq box12133_10_gram240_checked box12133_10_gram245_checked

private def box12133_10_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram238_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a271a2b021b0ba40b198b276b076ba85814372b1ba81a081b27170314031b580a8404310b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041))).map Grid.toRows)
private def box12133_10_gram248_run0 : Option (Grid 12) := box12133_10_gram248_run0Rows.map Grid.ofRows
private theorem box12133_10_gram248_run0_eq : (box12133_10_gram238_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a271a2b021b0ba40b198b276b076ba85814372b1ba81a081b27170314031b580a8404310b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041)) = box12133_10_gram248_run0 := by decide +kernel

private def box12133_10_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram248_run0.bind (run row12133Orientation.signs 5 0xa2b1b2a1a271a2b021b0))).map Grid.toRows)
private def box12133_10_gram248_run32 : Option (Grid 12) := box12133_10_gram248_run32Rows.map Grid.ofRows
private theorem box12133_10_gram248_run32_eq : (box12133_10_gram248_run0.bind (run row12133Orientation.signs 5 0xa2b1b2a1a271a2b021b0)) = box12133_10_gram248_run32 := by decide +kernel

private theorem box12133_10_gram248_run : box12133_10_gram238_right.bind (run row12133Orientation.signs 37 0xa2b1b2a1a271a2b021b0ba40b198b276b076ba85814372b1ba81a081b27170314031b580a8404310b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041) = box12133_10_gram248_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xa2b1b2a1a271a2b021b0ba40b198b276b076ba85814372b1ba81a081b27170314031b580a8404310b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041 box12133_10_gram248_run0_eq (box12133_10_gram248_run32_eq)

def box12133_10_gram248 : Tree 12 := .close 37 0xa2b1b2a1a271a2b021b0ba40b198b276b076ba85814372b1ba81a081b27170314031b580a8404310b08471b372b1a0818041b7314031a8404310b498b1989184a0434381708140818041
private theorem box12133_10_gram248_checked : box12133_10_gram248.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram248_run (by decide +kernel)

def box12133_10_gram238 : Tree 12 := .split 5 0xa0414310618343814081 4 8 (62565308884137) box12133_10_gram239 box12133_10_gram248
private theorem box12133_10_gram238_checked : box12133_10_gram238.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram237_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram238_run box12133_10_gram238_left_eq box12133_10_gram238_right_eq box12133_10_gram239_checked box12133_10_gram248_checked

private def box12133_10_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram237_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_10_gram249_run0 : Option (Grid 12) := box12133_10_gram249_run0Rows.map Grid.ofRows
private theorem box12133_10_gram249_run0_eq : (box12133_10_gram237_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_10_gram249_run0 := by decide +kernel

private theorem box12133_10_gram249_run : box12133_10_gram237_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_10_gram249_run0 :=
  box12133_10_gram249_run0_eq

private def box12133_10_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram249_run0 0 0 4 8 (62565308884137) false).map Grid.toRows)
private def box12133_10_gram249_left : Option (Grid 12) := box12133_10_gram249_leftRows.map Grid.ofRows
private theorem box12133_10_gram249_left_eq : splitChild? row12133Orientation.signs box12133_10_gram249_run0 0 0 4 8 (62565308884137) false = box12133_10_gram249_left := by decide +kernel

private def box12133_10_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram249_run0 0 0 4 8 (62565308884137) true).map Grid.toRows)
private def box12133_10_gram249_right : Option (Grid 12) := box12133_10_gram249_rightRows.map Grid.ofRows
private theorem box12133_10_gram249_right_eq : splitChild? row12133Orientation.signs box12133_10_gram249_run0 0 0 4 8 (62565308884137) true = box12133_10_gram249_right := by decide +kernel

private def box12133_10_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram249_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_10_gram250_run0 : Option (Grid 12) := box12133_10_gram250_run0Rows.map Grid.ofRows
private theorem box12133_10_gram250_run0_eq : (box12133_10_gram249_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_10_gram250_run0 := by decide +kernel

private theorem box12133_10_gram250_run : box12133_10_gram249_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_10_gram250_run0 :=
  box12133_10_gram250_run0_eq

private def box12133_10_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram250_run0 0 0 1 10 (139059443395827) false).map Grid.toRows)
private def box12133_10_gram250_left : Option (Grid 12) := box12133_10_gram250_leftRows.map Grid.ofRows
private theorem box12133_10_gram250_left_eq : splitChild? row12133Orientation.signs box12133_10_gram250_run0 0 0 1 10 (139059443395827) false = box12133_10_gram250_left := by decide +kernel

private def box12133_10_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram250_run0 0 0 1 10 (139059443395827) true).map Grid.toRows)
private def box12133_10_gram250_right : Option (Grid 12) := box12133_10_gram250_rightRows.map Grid.ofRows
private theorem box12133_10_gram250_right_eq : splitChild? row12133Orientation.signs box12133_10_gram250_run0 0 0 1 10 (139059443395827) true = box12133_10_gram250_right := by decide +kernel

private theorem box12133_10_gram251_run : box12133_10_gram250_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram250_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram250_left

private def box12133_10_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram250_left 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box12133_10_gram251_left : Option (Grid 12) := box12133_10_gram251_leftRows.map Grid.ofRows
private theorem box12133_10_gram251_left_eq : splitChild? row12133Orientation.signs box12133_10_gram250_left 0 0 1 8 (95818242043254) false = box12133_10_gram251_left := by decide +kernel

private def box12133_10_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram250_left 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box12133_10_gram251_right : Option (Grid 12) := box12133_10_gram251_rightRows.map Grid.ofRows
private theorem box12133_10_gram251_right_eq : splitChild? row12133Orientation.signs box12133_10_gram250_left 0 0 1 8 (95818242043254) true = box12133_10_gram251_right := by decide +kernel

private def box12133_10_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram251_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031))).map Grid.toRows)
private def box12133_10_gram252_run0 : Option (Grid 12) := box12133_10_gram252_run0Rows.map Grid.ofRows
private theorem box12133_10_gram252_run0_eq : (box12133_10_gram251_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031)) = box12133_10_gram252_run0 := by decide +kernel

private theorem box12133_10_gram252_run : box12133_10_gram251_left.bind (run row12133Orientation.signs 6 0xa0414210b198908140818031) = box12133_10_gram252_run0 :=
  box12133_10_gram252_run0_eq

private def box12133_10_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram252_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram252_left : Option (Grid 12) := box12133_10_gram252_leftRows.map Grid.ofRows
private theorem box12133_10_gram252_left_eq : splitChild? row12133Orientation.signs box12133_10_gram252_run0 0 0 4 8 (43485513874193) false = box12133_10_gram252_left := by decide +kernel

private def box12133_10_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram252_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram252_right : Option (Grid 12) := box12133_10_gram252_rightRows.map Grid.ofRows
private theorem box12133_10_gram252_right_eq : splitChild? row12133Orientation.signs box12133_10_gram252_run0 0 0 4 8 (43485513874193) true = box12133_10_gram252_right := by decide +kernel

private def box12133_10_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram252_left.bind (run row12133Orientation.signs 32 0xa2b1a2412130321021ba42b8ba85a285b2a18240213042a5a2858240324054b842a5b58050a954b8ba85b084b580a94050a9b498b198b09882a5a98491849084ba814381a841a840))).map Grid.toRows)
private def box12133_10_gram253_run0 : Option (Grid 12) := box12133_10_gram253_run0Rows.map Grid.ofRows
private theorem box12133_10_gram253_run0_eq : (box12133_10_gram252_left.bind (run row12133Orientation.signs 32 0xa2b1a2412130321021ba42b8ba85a285b2a18240213042a5a2858240324054b842a5b58050a954b8ba85b084b580a94050a9b498b198b09882a5a98491849084ba814381a841a840)) = box12133_10_gram253_run0 := by decide +kernel

private def box12133_10_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram253_run0.bind (run row12133Orientation.signs 4 0xa2b1a24121303210))).map Grid.toRows)
private def box12133_10_gram253_run32 : Option (Grid 12) := box12133_10_gram253_run32Rows.map Grid.ofRows
private theorem box12133_10_gram253_run32_eq : (box12133_10_gram253_run0.bind (run row12133Orientation.signs 4 0xa2b1a24121303210)) = box12133_10_gram253_run32 := by decide +kernel

private theorem box12133_10_gram253_run : box12133_10_gram252_left.bind (run row12133Orientation.signs 36 0xa2b1a2412130321021ba42b8ba85a285b2a18240213042a5a2858240324054b842a5b58050a954b8ba85b084b580a94050a9b498b198b09882a5a98491849084ba814381a841a840) = box12133_10_gram253_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xa2b1a2412130321021ba42b8ba85a285b2a18240213042a5a2858240324054b842a5b58050a954b8ba85b084b580a94050a9b498b198b09882a5a98491849084ba814381a841a840 box12133_10_gram253_run0_eq (box12133_10_gram253_run32_eq)

def box12133_10_gram253 : Tree 12 := .close 36 0xa2b1a2412130321021ba42b8ba85a285b2a18240213042a5a2858240324054b842a5b58050a954b8ba85b084b580a94050a9b498b198b09882a5a98491849084ba814381a841a840
private theorem box12133_10_gram253_checked : box12133_10_gram253.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram252_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram253_run (by decide +kernel)

private def box12133_10_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram252_right.bind (run row12133Orientation.signs 23 0xba21a2b0b2a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940b498b098509890844081a841))).map Grid.toRows)
private def box12133_10_gram254_run0 : Option (Grid 12) := box12133_10_gram254_run0Rows.map Grid.ofRows
private theorem box12133_10_gram254_run0_eq : (box12133_10_gram252_right.bind (run row12133Orientation.signs 23 0xba21a2b0b2a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940b498b098509890844081a841)) = box12133_10_gram254_run0 := by decide +kernel

private theorem box12133_10_gram254_run : box12133_10_gram252_right.bind (run row12133Orientation.signs 23 0xba21a2b0b2a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940b498b098509890844081a841) = box12133_10_gram254_run0 :=
  box12133_10_gram254_run0_eq

def box12133_10_gram254 : Tree 12 := .close 23 0xba21a2b0b2a0b280a250ba40824050a942a5a095ba8550a4b184b0845490b580a940b498b098509890844081a841
private theorem box12133_10_gram254_checked : box12133_10_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram252_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram254_run (by decide +kernel)

def box12133_10_gram252 : Tree 12 := .split 6 0xa0414210b198908140818031 4 8 (43485513874193) box12133_10_gram253 box12133_10_gram254
private theorem box12133_10_gram252_checked : box12133_10_gram252.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram251_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram252_run box12133_10_gram252_left_eq box12133_10_gram252_right_eq box12133_10_gram253_checked box12133_10_gram254_checked

private def box12133_10_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram251_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031))).map Grid.toRows)
private def box12133_10_gram255_run0 : Option (Grid 12) := box12133_10_gram255_run0Rows.map Grid.ofRows
private theorem box12133_10_gram255_run0_eq : (box12133_10_gram251_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031)) = box12133_10_gram255_run0 := by decide +kernel

private theorem box12133_10_gram255_run : box12133_10_gram251_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031) = box12133_10_gram255_run0 :=
  box12133_10_gram255_run0_eq

private def box12133_10_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram255_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram255_left : Option (Grid 12) := box12133_10_gram255_leftRows.map Grid.ofRows
private theorem box12133_10_gram255_left_eq : splitChild? row12133Orientation.signs box12133_10_gram255_run0 0 0 4 8 (43485513874193) false = box12133_10_gram255_left := by decide +kernel

private def box12133_10_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram255_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram255_right : Option (Grid 12) := box12133_10_gram255_rightRows.map Grid.ofRows
private theorem box12133_10_gram255_right_eq : splitChild? row12133Orientation.signs box12133_10_gram255_run0 0 0 4 8 (43485513874193) true = box12133_10_gram255_right := by decide +kernel

private def box12133_10_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram255_left.bind (run row12133Orientation.signs 19 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4a941a84054b851b8b498b1849184))).map Grid.toRows)
private def box12133_10_gram256_run0 : Option (Grid 12) := box12133_10_gram256_run0Rows.map Grid.ofRows
private theorem box12133_10_gram256_run0_eq : (box12133_10_gram255_left.bind (run row12133Orientation.signs 19 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4a941a84054b851b8b498b1849184)) = box12133_10_gram256_run0 := by decide +kernel

private theorem box12133_10_gram256_run : box12133_10_gram255_left.bind (run row12133Orientation.signs 19 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4a941a84054b851b8b498b1849184) = box12133_10_gram256_run0 :=
  box12133_10_gram256_run0_eq

def box12133_10_gram256 : Tree 12 := .close 19 0xb052b2a1ba81b5815081a251ba8551a454b8b58151a951a4a941a84054b851b8b498b1849184
private theorem box12133_10_gram256_checked : box12133_10_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram255_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram256_run (by decide +kernel)

private def box12133_10_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram255_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1ba41a2b021a0b280a2508240324050a9b19842a590a5a095ba859185a0b4b1a451a450a4b084ba41a941a041b5805180a840421054b8b498b198b0985098ba8591849084ba8143814081a841))).map Grid.toRows)
private def box12133_10_gram257_run0 : Option (Grid 12) := box12133_10_gram257_run0Rows.map Grid.ofRows
private theorem box12133_10_gram257_run0_eq : (box12133_10_gram255_right.bind (run row12133Orientation.signs 32 0xba32a3b1a2b1b2a1ba41a2b021a0b280a2508240324050a9b19842a590a5a095ba859185a0b4b1a451a450a4b084ba41a941a041b5805180a840421054b8b498b198b0985098ba8591849084ba8143814081a841)) = box12133_10_gram257_run0 := by decide +kernel

private def box12133_10_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram257_run0.bind (run row12133Orientation.signs 10 0xba32a3b1a2b1b2a1ba41a2b021a0b280a2508240))).map Grid.toRows)
private def box12133_10_gram257_run32 : Option (Grid 12) := box12133_10_gram257_run32Rows.map Grid.ofRows
private theorem box12133_10_gram257_run32_eq : (box12133_10_gram257_run0.bind (run row12133Orientation.signs 10 0xba32a3b1a2b1b2a1ba41a2b021a0b280a2508240)) = box12133_10_gram257_run32 := by decide +kernel

private theorem box12133_10_gram257_run : box12133_10_gram255_right.bind (run row12133Orientation.signs 42 0xba32a3b1a2b1b2a1ba41a2b021a0b280a2508240324050a9b19842a590a5a095ba859185a0b4b1a451a450a4b084ba41a941a041b5805180a840421054b8b498b198b0985098ba8591849084ba8143814081a841) = box12133_10_gram257_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0xba32a3b1a2b1b2a1ba41a2b021a0b280a2508240324050a9b19842a590a5a095ba859185a0b4b1a451a450a4b084ba41a941a041b5805180a840421054b8b498b198b0985098ba8591849084ba8143814081a841 box12133_10_gram257_run0_eq (box12133_10_gram257_run32_eq)

def box12133_10_gram257 : Tree 12 := .close 42 0xba32a3b1a2b1b2a1ba41a2b021a0b280a2508240324050a9b19842a590a5a095ba859185a0b4b1a451a450a4b084ba41a941a041b5805180a840421054b8b498b198b0985098ba8591849084ba8143814081a841
private theorem box12133_10_gram257_checked : box12133_10_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram255_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram257_run (by decide +kernel)

def box12133_10_gram255 : Tree 12 := .split 9 0xa041b580b198b09850989084908140818031 4 8 (43485513874193) box12133_10_gram256 box12133_10_gram257
private theorem box12133_10_gram255_checked : box12133_10_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram251_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram255_run box12133_10_gram255_left_eq box12133_10_gram255_right_eq box12133_10_gram256_checked box12133_10_gram257_checked

def box12133_10_gram251 : Tree 12 := .split 0 0x0 1 8 (95818242043254) box12133_10_gram252 box12133_10_gram255
private theorem box12133_10_gram251_checked : box12133_10_gram251.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram250_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram251_run box12133_10_gram251_left_eq box12133_10_gram251_right_eq box12133_10_gram252_checked box12133_10_gram255_checked

private def box12133_10_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram250_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_10_gram258_run0 : Option (Grid 12) := box12133_10_gram258_run0Rows.map Grid.ofRows
private theorem box12133_10_gram258_run0_eq : (box12133_10_gram250_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_10_gram258_run0 := by decide +kernel

private theorem box12133_10_gram258_run : box12133_10_gram250_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_10_gram258_run0 :=
  box12133_10_gram258_run0_eq

private def box12133_10_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram258_run0 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box12133_10_gram258_left : Option (Grid 12) := box12133_10_gram258_leftRows.map Grid.ofRows
private theorem box12133_10_gram258_left_eq : splitChild? row12133Orientation.signs box12133_10_gram258_run0 0 0 1 8 (95818242043254) false = box12133_10_gram258_left := by decide +kernel

private def box12133_10_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram258_run0 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box12133_10_gram258_right : Option (Grid 12) := box12133_10_gram258_rightRows.map Grid.ofRows
private theorem box12133_10_gram258_right_eq : splitChild? row12133Orientation.signs box12133_10_gram258_run0 0 0 1 8 (95818242043254) true = box12133_10_gram258_right := by decide +kernel

private def box12133_10_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram258_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031))).map Grid.toRows)
private def box12133_10_gram259_run0 : Option (Grid 12) := box12133_10_gram259_run0Rows.map Grid.ofRows
private theorem box12133_10_gram259_run0_eq : (box12133_10_gram258_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031)) = box12133_10_gram259_run0 := by decide +kernel

private theorem box12133_10_gram259_run : box12133_10_gram258_left.bind (run row12133Orientation.signs 10 0xb58151a4a0415490b19850989084908140818031) = box12133_10_gram259_run0 :=
  box12133_10_gram259_run0_eq

private def box12133_10_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram259_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram259_left : Option (Grid 12) := box12133_10_gram259_leftRows.map Grid.ofRows
private theorem box12133_10_gram259_left_eq : splitChild? row12133Orientation.signs box12133_10_gram259_run0 0 0 4 8 (43485513874193) false = box12133_10_gram259_left := by decide +kernel

private def box12133_10_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram259_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram259_right : Option (Grid 12) := box12133_10_gram259_rightRows.map Grid.ofRows
private theorem box12133_10_gram259_right_eq : splitChild? row12133Orientation.signs box12133_10_gram259_run0 0 0 4 8 (43485513874193) true = box12133_10_gram259_right := by decide +kernel

private def box12133_10_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram259_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_10_gram260_run0 : Option (Grid 12) := box12133_10_gram260_run0Rows.map Grid.ofRows
private theorem box12133_10_gram260_run0_eq : (box12133_10_gram259_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_10_gram260_run0 := by decide +kernel

private theorem box12133_10_gram260_run : box12133_10_gram259_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_10_gram260_run0 :=
  box12133_10_gram260_run0_eq

def box12133_10_gram260 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_10_gram260_checked : box12133_10_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram259_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram260_run (by decide +kernel)

private def box12133_10_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram259_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081))).map Grid.toRows)
private def box12133_10_gram261_run0 : Option (Grid 12) := box12133_10_gram261_run0Rows.map Grid.ofRows
private theorem box12133_10_gram261_run0_eq : (box12133_10_gram259_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081)) = box12133_10_gram261_run0 := by decide +kernel

private theorem box12133_10_gram261_run : box12133_10_gram259_right.bind (run row12133Orientation.signs 8 0xa054a04154a054b8b498509890844081) = box12133_10_gram261_run0 :=
  box12133_10_gram261_run0_eq

def box12133_10_gram261 : Tree 12 := .close 8 0xa054a04154a054b8b498509890844081
private theorem box12133_10_gram261_checked : box12133_10_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram259_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram261_run (by decide +kernel)

def box12133_10_gram259 : Tree 12 := .split 10 0xb58151a4a0415490b19850989084908140818031 4 8 (43485513874193) box12133_10_gram260 box12133_10_gram261
private theorem box12133_10_gram259_checked : box12133_10_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram258_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram259_run box12133_10_gram259_left_eq box12133_10_gram259_right_eq box12133_10_gram260_checked box12133_10_gram261_checked

private def box12133_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram258_right.bind (run row12133Orientation.signs 22 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b098509891849081a8418031))).map Grid.toRows)
private def box12133_10_gram262_run0 : Option (Grid 12) := box12133_10_gram262_run0Rows.map Grid.ofRows
private theorem box12133_10_gram262_run0_eq : (box12133_10_gram258_right.bind (run row12133Orientation.signs 22 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b098509891849081a8418031)) = box12133_10_gram262_run0 := by decide +kernel

private theorem box12133_10_gram262_run : box12133_10_gram258_right.bind (run row12133Orientation.signs 22 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b098509891849081a8418031) = box12133_10_gram262_run0 :=
  box12133_10_gram262_run0_eq

def box12133_10_gram262 : Tree 12 := .close 22 0xb052b2a1b5815081a25151a9ba8551a4b084ba81b481a941b580548051b8b198b098509891849081a8418031
private theorem box12133_10_gram262_checked : box12133_10_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram258_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram262_run (by decide +kernel)

def box12133_10_gram258 : Tree 12 := .split 1 0x91a4 1 8 (95818242043254) box12133_10_gram259 box12133_10_gram262
private theorem box12133_10_gram258_checked : box12133_10_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram250_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram258_run box12133_10_gram258_left_eq box12133_10_gram258_right_eq box12133_10_gram259_checked box12133_10_gram262_checked

def box12133_10_gram250 : Tree 12 := .split 1 0x9184 1 10 (139059443395827) box12133_10_gram251 box12133_10_gram258
private theorem box12133_10_gram250_checked : box12133_10_gram250.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram249_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram250_run box12133_10_gram250_left_eq box12133_10_gram250_right_eq box12133_10_gram251_checked box12133_10_gram258_checked

private def box12133_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram249_right.bind (run row12133Orientation.signs 7 0xb580b0849041b498b19891844081))).map Grid.toRows)
private def box12133_10_gram263_run0 : Option (Grid 12) := box12133_10_gram263_run0Rows.map Grid.ofRows
private theorem box12133_10_gram263_run0_eq : (box12133_10_gram249_right.bind (run row12133Orientation.signs 7 0xb580b0849041b498b19891844081)) = box12133_10_gram263_run0 := by decide +kernel

private theorem box12133_10_gram263_run : box12133_10_gram249_right.bind (run row12133Orientation.signs 7 0xb580b0849041b498b19891844081) = box12133_10_gram263_run0 :=
  box12133_10_gram263_run0_eq

private def box12133_10_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram263_run0 0 0 1 10 (139059443395827) false).map Grid.toRows)
private def box12133_10_gram263_left : Option (Grid 12) := box12133_10_gram263_leftRows.map Grid.ofRows
private theorem box12133_10_gram263_left_eq : splitChild? row12133Orientation.signs box12133_10_gram263_run0 0 0 1 10 (139059443395827) false = box12133_10_gram263_left := by decide +kernel

private def box12133_10_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram263_run0 0 0 1 10 (139059443395827) true).map Grid.toRows)
private def box12133_10_gram263_right : Option (Grid 12) := box12133_10_gram263_rightRows.map Grid.ofRows
private theorem box12133_10_gram263_right_eq : splitChild? row12133Orientation.signs box12133_10_gram263_run0 0 0 1 10 (139059443395827) true = box12133_10_gram263_right := by decide +kernel

private def box12133_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram263_left.bind (run row12133Orientation.signs 3 0xba81a841a041))).map Grid.toRows)
private def box12133_10_gram264_run0 : Option (Grid 12) := box12133_10_gram264_run0Rows.map Grid.ofRows
private theorem box12133_10_gram264_run0_eq : (box12133_10_gram263_left.bind (run row12133Orientation.signs 3 0xba81a841a041)) = box12133_10_gram264_run0 := by decide +kernel

private theorem box12133_10_gram264_run : box12133_10_gram263_left.bind (run row12133Orientation.signs 3 0xba81a841a041) = box12133_10_gram264_run0 :=
  box12133_10_gram264_run0_eq

private def box12133_10_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram264_run0 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box12133_10_gram264_left : Option (Grid 12) := box12133_10_gram264_leftRows.map Grid.ofRows
private theorem box12133_10_gram264_left_eq : splitChild? row12133Orientation.signs box12133_10_gram264_run0 0 0 1 8 (95818242043254) false = box12133_10_gram264_left := by decide +kernel

private def box12133_10_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram264_run0 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box12133_10_gram264_right : Option (Grid 12) := box12133_10_gram264_rightRows.map Grid.ofRows
private theorem box12133_10_gram264_right_eq : splitChild? row12133Orientation.signs box12133_10_gram264_run0 0 0 1 8 (95818242043254) true = box12133_10_gram264_right := by decide +kernel

private def box12133_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram264_left.bind (run row12133Orientation.signs 20 0x4095908550a454a054b8b59850989054a08154a0b5809580a8505098b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_10_gram265_run0 : Option (Grid 12) := box12133_10_gram265_run0Rows.map Grid.ofRows
private theorem box12133_10_gram265_run0_eq : (box12133_10_gram264_left.bind (run row12133Orientation.signs 20 0x4095908550a454a054b8b59850989054a08154a0b5809580a8505098b0849084a0814081a8418031)) = box12133_10_gram265_run0 := by decide +kernel

private theorem box12133_10_gram265_run : box12133_10_gram264_left.bind (run row12133Orientation.signs 20 0x4095908550a454a054b8b59850989054a08154a0b5809580a8505098b0849084a0814081a8418031) = box12133_10_gram265_run0 :=
  box12133_10_gram265_run0_eq

def box12133_10_gram265 : Tree 12 := .close 20 0x4095908550a454a054b8b59850989054a08154a0b5809580a8505098b0849084a0814081a8418031
private theorem box12133_10_gram265_checked : box12133_10_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram264_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram265_run (by decide +kernel)

private def box12133_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram264_right.bind (run row12133Orientation.signs 19 0x81b991b89185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031))).map Grid.toRows)
private def box12133_10_gram266_run0 : Option (Grid 12) := box12133_10_gram266_run0Rows.map Grid.ofRows
private theorem box12133_10_gram266_run0_eq : (box12133_10_gram264_right.bind (run row12133Orientation.signs 19 0x81b991b89185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031)) = box12133_10_gram266_run0 := by decide +kernel

private theorem box12133_10_gram266_run : box12133_10_gram264_right.bind (run row12133Orientation.signs 19 0x81b991b89185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031) = box12133_10_gram266_run0 :=
  box12133_10_gram266_run0_eq

def box12133_10_gram266 : Tree 12 := .close 19 0x81b991b89185b1a451a454b8b5985198ba85b5809580a850a8405098b08490844081a8418031
private theorem box12133_10_gram266_checked : box12133_10_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram264_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram266_run (by decide +kernel)

def box12133_10_gram264 : Tree 12 := .split 3 0xba81a841a041 1 8 (95818242043254) box12133_10_gram265 box12133_10_gram266
private theorem box12133_10_gram264_checked : box12133_10_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram263_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram264_run box12133_10_gram264_left_eq box12133_10_gram264_right_eq box12133_10_gram265_checked box12133_10_gram266_checked

private def box12133_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram263_right.bind (run row12133Orientation.signs 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b731b1a451a471b354b8ba85b1a4a840ba85ba81a841a041))).map Grid.toRows)
private def box12133_10_gram267_run0 : Option (Grid 12) := box12133_10_gram267_run0Rows.map Grid.ofRows
private theorem box12133_10_gram267_run0_eq : (box12133_10_gram263_right.bind (run row12133Orientation.signs 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b731b1a451a471b354b8ba85b1a4a840ba85ba81a841a041)) = box12133_10_gram267_run0 := by decide +kernel

private theorem box12133_10_gram267_run : box12133_10_gram263_right.bind (run row12133Orientation.signs 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b731b1a451a471b354b8ba85b1a4a840ba85ba81a841a041) = box12133_10_gram267_run0 :=
  box12133_10_gram267_run0_eq

def box12133_10_gram267 : Tree 12 := .close 27 0xb2a1a271ba212130321021a7b276ba8571b3a273a3b172b1b5a1b271ba41b731b1a451a471b354b8ba85b1a4a840ba85ba81a841a041
private theorem box12133_10_gram267_checked : box12133_10_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram263_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram267_run (by decide +kernel)

def box12133_10_gram263 : Tree 12 := .split 7 0xb580b0849041b498b19891844081 1 10 (139059443395827) box12133_10_gram264 box12133_10_gram267
private theorem box12133_10_gram263_checked : box12133_10_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram249_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram263_run box12133_10_gram263_left_eq box12133_10_gram263_right_eq box12133_10_gram264_checked box12133_10_gram267_checked

def box12133_10_gram249 : Tree 12 := .split 3 0x904140818031 4 8 (62565308884137) box12133_10_gram250 box12133_10_gram263
private theorem box12133_10_gram249_checked : box12133_10_gram249.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram237_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram249_run box12133_10_gram249_left_eq box12133_10_gram249_right_eq box12133_10_gram250_checked box12133_10_gram263_checked

def box12133_10_gram237 : Tree 12 := .split 0 0x0 1 8 (73411554828950) box12133_10_gram238 box12133_10_gram249
private theorem box12133_10_gram237_checked : box12133_10_gram237.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram236_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram237_run box12133_10_gram237_left_eq box12133_10_gram237_right_eq box12133_10_gram238_checked box12133_10_gram249_checked

private def box12133_10_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram236_right.bind (run row12133Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box12133_10_gram268_run0 : Option (Grid 12) := box12133_10_gram268_run0Rows.map Grid.ofRows
private theorem box12133_10_gram268_run0_eq : (box12133_10_gram236_right.bind (run row12133Orientation.signs 2 0xa041a031)) = box12133_10_gram268_run0 := by decide +kernel

private theorem box12133_10_gram268_run : box12133_10_gram236_right.bind (run row12133Orientation.signs 2 0xa041a031) = box12133_10_gram268_run0 :=
  box12133_10_gram268_run0_eq

private def box12133_10_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram268_run0 0 0 1 8 (73411554828950) false).map Grid.toRows)
private def box12133_10_gram268_left : Option (Grid 12) := box12133_10_gram268_leftRows.map Grid.ofRows
private theorem box12133_10_gram268_left_eq : splitChild? row12133Orientation.signs box12133_10_gram268_run0 0 0 1 8 (73411554828950) false = box12133_10_gram268_left := by decide +kernel

private def box12133_10_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram268_run0 0 0 1 8 (73411554828950) true).map Grid.toRows)
private def box12133_10_gram268_right : Option (Grid 12) := box12133_10_gram268_rightRows.map Grid.ofRows
private theorem box12133_10_gram268_right_eq : splitChild? row12133Orientation.signs box12133_10_gram268_run0 0 0 1 8 (73411554828950) true = box12133_10_gram268_right := by decide +kernel

private def box12133_10_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram268_left.bind (run row12133Orientation.signs 2 0x43818731))).map Grid.toRows)
private def box12133_10_gram269_run0 : Option (Grid 12) := box12133_10_gram269_run0Rows.map Grid.ofRows
private theorem box12133_10_gram269_run0_eq : (box12133_10_gram268_left.bind (run row12133Orientation.signs 2 0x43818731)) = box12133_10_gram269_run0 := by decide +kernel

private theorem box12133_10_gram269_run : box12133_10_gram268_left.bind (run row12133Orientation.signs 2 0x43818731) = box12133_10_gram269_run0 :=
  box12133_10_gram269_run0_eq

private def box12133_10_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram269_run0 0 0 4 8 (62565308884137) false).map Grid.toRows)
private def box12133_10_gram269_left : Option (Grid 12) := box12133_10_gram269_leftRows.map Grid.ofRows
private theorem box12133_10_gram269_left_eq : splitChild? row12133Orientation.signs box12133_10_gram269_run0 0 0 4 8 (62565308884137) false = box12133_10_gram269_left := by decide +kernel

private def box12133_10_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram269_run0 0 0 4 8 (62565308884137) true).map Grid.toRows)
private def box12133_10_gram269_right : Option (Grid 12) := box12133_10_gram269_rightRows.map Grid.ofRows
private theorem box12133_10_gram269_right_eq : splitChild? row12133Orientation.signs box12133_10_gram269_run0 0 0 4 8 (62565308884137) true = box12133_10_gram269_right := by decide +kernel

private def box12133_10_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram269_left.bind (run row12133Orientation.signs 31 0xa950a94090a5a095908550a45490a940509850a49084a043408190415490509891a48073a3419041a940431091a490a470a4a9849084748170814081a841))).map Grid.toRows)
private def box12133_10_gram270_run0 : Option (Grid 12) := box12133_10_gram270_run0Rows.map Grid.ofRows
private theorem box12133_10_gram270_run0_eq : (box12133_10_gram269_left.bind (run row12133Orientation.signs 31 0xa950a94090a5a095908550a45490a940509850a49084a043408190415490509891a48073a3419041a940431091a490a470a4a9849084748170814081a841)) = box12133_10_gram270_run0 := by decide +kernel

private theorem box12133_10_gram270_run : box12133_10_gram269_left.bind (run row12133Orientation.signs 31 0xa950a94090a5a095908550a45490a940509850a49084a043408190415490509891a48073a3419041a940431091a490a470a4a9849084748170814081a841) = box12133_10_gram270_run0 :=
  box12133_10_gram270_run0_eq

def box12133_10_gram270 : Tree 12 := .close 31 0xa950a94090a5a095908550a45490a940509850a49084a043408190415490509891a48073a3419041a940431091a490a470a4a9849084748170814081a841
private theorem box12133_10_gram270_checked : box12133_10_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram269_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram270_run (by decide +kernel)

private def box12133_10_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram269_right.bind (run row12133Orientation.signs 4 0x10a771b3b1989184))).map Grid.toRows)
private def box12133_10_gram271_run0 : Option (Grid 12) := box12133_10_gram271_run0Rows.map Grid.ofRows
private theorem box12133_10_gram271_run0_eq : (box12133_10_gram269_right.bind (run row12133Orientation.signs 4 0x10a771b3b1989184)) = box12133_10_gram271_run0 := by decide +kernel

private theorem box12133_10_gram271_run : box12133_10_gram269_right.bind (run row12133Orientation.signs 4 0x10a771b3b1989184) = box12133_10_gram271_run0 :=
  box12133_10_gram271_run0_eq

def box12133_10_gram271 : Tree 12 := .close 4 0x10a771b3b1989184
private theorem box12133_10_gram271_checked : box12133_10_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram269_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram271_run (by decide +kernel)

def box12133_10_gram269 : Tree 12 := .split 2 0x43818731 4 8 (62565308884137) box12133_10_gram270 box12133_10_gram271
private theorem box12133_10_gram269_checked : box12133_10_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram268_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram269_run box12133_10_gram269_left_eq box12133_10_gram269_right_eq box12133_10_gram270_checked box12133_10_gram271_checked

private def box12133_10_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram268_right.bind (run row12133Orientation.signs 5 0x904191a4918440818031))).map Grid.toRows)
private def box12133_10_gram272_run0 : Option (Grid 12) := box12133_10_gram272_run0Rows.map Grid.ofRows
private theorem box12133_10_gram272_run0_eq : (box12133_10_gram268_right.bind (run row12133Orientation.signs 5 0x904191a4918440818031)) = box12133_10_gram272_run0 := by decide +kernel

private theorem box12133_10_gram272_run : box12133_10_gram268_right.bind (run row12133Orientation.signs 5 0x904191a4918440818031) = box12133_10_gram272_run0 :=
  box12133_10_gram272_run0_eq

private def box12133_10_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram272_run0 0 0 4 8 (62565308884137) false).map Grid.toRows)
private def box12133_10_gram272_left : Option (Grid 12) := box12133_10_gram272_leftRows.map Grid.ofRows
private theorem box12133_10_gram272_left_eq : splitChild? row12133Orientation.signs box12133_10_gram272_run0 0 0 4 8 (62565308884137) false = box12133_10_gram272_left := by decide +kernel

private def box12133_10_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram272_run0 0 0 4 8 (62565308884137) true).map Grid.toRows)
private def box12133_10_gram272_right : Option (Grid 12) := box12133_10_gram272_rightRows.map Grid.ofRows
private theorem box12133_10_gram272_right_eq : splitChild? row12133Orientation.signs box12133_10_gram272_run0 0 0 4 8 (62565308884137) true = box12133_10_gram272_right := by decide +kernel

private def box12133_10_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram272_left.bind (run row12133Orientation.signs 21 0x54b8b58151a454a054b8b58151a45490b198b098509891a49081a94191a4a941b49891a491849084a941))).map Grid.toRows)
private def box12133_10_gram273_run0 : Option (Grid 12) := box12133_10_gram273_run0Rows.map Grid.ofRows
private theorem box12133_10_gram273_run0_eq : (box12133_10_gram272_left.bind (run row12133Orientation.signs 21 0x54b8b58151a454a054b8b58151a45490b198b098509891a49081a94191a4a941b49891a491849084a941)) = box12133_10_gram273_run0 := by decide +kernel

private theorem box12133_10_gram273_run : box12133_10_gram272_left.bind (run row12133Orientation.signs 21 0x54b8b58151a454a054b8b58151a45490b198b098509891a49081a94191a4a941b49891a491849084a941) = box12133_10_gram273_run0 :=
  box12133_10_gram273_run0_eq

private def box12133_10_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram273_run0 0 0 1 10 (184898350448536) false).map Grid.toRows)
private def box12133_10_gram273_left : Option (Grid 12) := box12133_10_gram273_leftRows.map Grid.ofRows
private theorem box12133_10_gram273_left_eq : splitChild? row12133Orientation.signs box12133_10_gram273_run0 0 0 1 10 (184898350448536) false = box12133_10_gram273_left := by decide +kernel

private def box12133_10_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram273_run0 0 0 1 10 (184898350448536) true).map Grid.toRows)
private def box12133_10_gram273_right : Option (Grid 12) := box12133_10_gram273_rightRows.map Grid.ofRows
private theorem box12133_10_gram273_right_eq : splitChild? row12133Orientation.signs box12133_10_gram273_run0 0 0 1 10 (184898350448536) true = box12133_10_gram273_right := by decide +kernel

private def box12133_10_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram273_left.bind (run row12133Orientation.signs 17 0x10b3b052b2a1ba81b581a250215051a950a9b198ba8591a451a450a4a941a841a031))).map Grid.toRows)
private def box12133_10_gram274_run0 : Option (Grid 12) := box12133_10_gram274_run0Rows.map Grid.ofRows
private theorem box12133_10_gram274_run0_eq : (box12133_10_gram273_left.bind (run row12133Orientation.signs 17 0x10b3b052b2a1ba81b581a250215051a950a9b198ba8591a451a450a4a941a841a031)) = box12133_10_gram274_run0 := by decide +kernel

private theorem box12133_10_gram274_run : box12133_10_gram273_left.bind (run row12133Orientation.signs 17 0x10b3b052b2a1ba81b581a250215051a950a9b198ba8591a451a450a4a941a841a031) = box12133_10_gram274_run0 :=
  box12133_10_gram274_run0_eq

def box12133_10_gram274 : Tree 12 := .close 17 0x10b3b052b2a1ba81b581a250215051a950a9b198ba8591a451a450a4a941a841a031
private theorem box12133_10_gram274_checked : box12133_10_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram273_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram274_run (by decide +kernel)

private def box12133_10_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram273_right.bind (run row12133Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12133_10_gram275_run0 : Option (Grid 12) := box12133_10_gram275_run0Rows.map Grid.ofRows
private theorem box12133_10_gram275_run0_eq : (box12133_10_gram273_right.bind (run row12133Orientation.signs 1 0xa031)) = box12133_10_gram275_run0 := by decide +kernel

private theorem box12133_10_gram275_run : box12133_10_gram273_right.bind (run row12133Orientation.signs 1 0xa031) = box12133_10_gram275_run0 :=
  box12133_10_gram275_run0_eq

def box12133_10_gram275 : Tree 12 := .close 1 0xa031
private theorem box12133_10_gram275_checked : box12133_10_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram273_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram275_run (by decide +kernel)

def box12133_10_gram273 : Tree 12 := .split 21 0x54b8b58151a454a054b8b58151a45490b198b098509891a49081a94191a4a941b49891a491849084a941 1 10 (184898350448536) box12133_10_gram274 box12133_10_gram275
private theorem box12133_10_gram273_checked : box12133_10_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram272_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram273_run box12133_10_gram273_left_eq box12133_10_gram273_right_eq box12133_10_gram274_checked box12133_10_gram275_checked

private def box12133_10_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram272_right.bind (run row12133Orientation.signs 24 0x108551a454b8b598b581958051a450a454b8b58151a454b8b58151a454b8b580b184b08454a0b498b198509890844081))).map Grid.toRows)
private def box12133_10_gram276_run0 : Option (Grid 12) := box12133_10_gram276_run0Rows.map Grid.ofRows
private theorem box12133_10_gram276_run0_eq : (box12133_10_gram272_right.bind (run row12133Orientation.signs 24 0x108551a454b8b598b581958051a450a454b8b58151a454b8b58151a454b8b580b184b08454a0b498b198509890844081)) = box12133_10_gram276_run0 := by decide +kernel

private theorem box12133_10_gram276_run : box12133_10_gram272_right.bind (run row12133Orientation.signs 24 0x108551a454b8b598b581958051a450a454b8b58151a454b8b58151a454b8b580b184b08454a0b498b198509890844081) = box12133_10_gram276_run0 :=
  box12133_10_gram276_run0_eq

def box12133_10_gram276 : Tree 12 := .close 24 0x108551a454b8b598b581958051a450a454b8b58151a454b8b58151a454b8b580b184b08454a0b498b198509890844081
private theorem box12133_10_gram276_checked : box12133_10_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram272_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram276_run (by decide +kernel)

def box12133_10_gram272 : Tree 12 := .split 5 0x904191a4918440818031 4 8 (62565308884137) box12133_10_gram273 box12133_10_gram276
private theorem box12133_10_gram272_checked : box12133_10_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram268_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram272_run box12133_10_gram272_left_eq box12133_10_gram272_right_eq box12133_10_gram273_checked box12133_10_gram276_checked

def box12133_10_gram268 : Tree 12 := .split 2 0xa041a031 1 8 (73411554828950) box12133_10_gram269 box12133_10_gram272
private theorem box12133_10_gram268_checked : box12133_10_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram236_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram268_run box12133_10_gram268_left_eq box12133_10_gram268_right_eq box12133_10_gram269_checked box12133_10_gram272_checked

def box12133_10_gram236 : Tree 12 := .split 0 0x0 1 10 (161990188302143) box12133_10_gram237 box12133_10_gram268
private theorem box12133_10_gram236_checked : box12133_10_gram236.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram235_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram236_run box12133_10_gram236_left_eq box12133_10_gram236_right_eq box12133_10_gram237_checked box12133_10_gram268_checked

private def box12133_10_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram235_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4b1849184908440819580b54084b954b8b498509881b4ba84b084908484b9b498b19840819041403184b9b49891844381))).map Grid.toRows)
private def box12133_10_gram277_run0 : Option (Grid 12) := box12133_10_gram277_run0Rows.map Grid.ofRows
private theorem box12133_10_gram277_run0_eq : (box12133_10_gram235_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4b1849184908440819580b54084b954b8b498509881b4ba84b084908484b9b498b19840819041403184b9b49891844381)) = box12133_10_gram277_run0 := by decide +kernel

private def box12133_10_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram277_run0.bind (run row12133Orientation.signs 6 0xa1959185a9b481b451b451a4))).map Grid.toRows)
private def box12133_10_gram277_run32 : Option (Grid 12) := box12133_10_gram277_run32Rows.map Grid.ofRows
private theorem box12133_10_gram277_run32_eq : (box12133_10_gram277_run0.bind (run row12133Orientation.signs 6 0xa1959185a9b481b451b451a4)) = box12133_10_gram277_run32 := by decide +kernel

private theorem box12133_10_gram277_run : box12133_10_gram235_right.bind (run row12133Orientation.signs 38 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4b1849184908440819580b54084b954b8b498509881b4ba84b084908484b9b498b19840819041403184b9b49891844381) = box12133_10_gram277_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4b1849184908440819580b54084b954b8b498509881b4ba84b084908484b9b498b19840819041403184b9b49891844381 box12133_10_gram277_run0_eq (box12133_10_gram277_run32_eq)

def box12133_10_gram277 : Tree 12 := .close 38 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4b1849184908440819580b54084b954b8b498509881b4ba84b084908484b9b498b19840819041403184b9b49891844381
private theorem box12133_10_gram277_checked : box12133_10_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram277_run (by decide +kernel)

def box12133_10_gram235 : Tree 12 := .split 0 0x0 4 8 (100724898904024) box12133_10_gram236 box12133_10_gram277
theorem box12133_10_gram235_checked : box12133_10_gram235.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram234_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram235_run box12133_10_gram235_left_eq box12133_10_gram235_right_eq box12133_10_gram236_checked box12133_10_gram277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
