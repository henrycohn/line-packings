module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram1235_run : box27686_19_gram1213_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1213_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1213_right

private def box27686_19_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1213_right 0 0 1 10 (184529626984456) false).map Grid.toRows)
private def box27686_19_gram1235_left : Option (Grid 12) := box27686_19_gram1235_leftRows.map Grid.ofRows
private theorem box27686_19_gram1235_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1213_right 0 0 1 10 (184529626984456) false = box27686_19_gram1235_left := by decide +kernel

private def box27686_19_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1213_right 0 0 1 10 (184529626984456) true).map Grid.toRows)
private def box27686_19_gram1235_right : Option (Grid 12) := box27686_19_gram1235_rightRows.map Grid.ofRows
private theorem box27686_19_gram1235_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1213_right 0 0 1 10 (184529626984456) true = box27686_19_gram1235_right := by decide +kernel

private theorem box27686_19_gram1236_run : box27686_19_gram1235_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1235_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1235_left

private def box27686_19_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1235_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram1236_left : Option (Grid 12) := box27686_19_gram1236_leftRows.map Grid.ofRows
private theorem box27686_19_gram1236_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1235_left 0 0 1 7 (-92719166090921) false = box27686_19_gram1236_left := by decide +kernel

private def box27686_19_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1235_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram1236_right : Option (Grid 12) := box27686_19_gram1236_rightRows.map Grid.ofRows
private theorem box27686_19_gram1236_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1235_left 0 0 1 7 (-92719166090921) true = box27686_19_gram1236_right := by decide +kernel

private def box27686_19_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1236_left.bind (run row27686Orientation.signs 9 0x43a7a3419240507375a1a471973175317031))).map Grid.toRows)
private def box27686_19_gram1237_run0 : Option (Grid 12) := box27686_19_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1237_run0_eq : (box27686_19_gram1236_left.bind (run row27686Orientation.signs 9 0x43a7a3419240507375a1a471973175317031)) = box27686_19_gram1237_run0 := by decide +kernel

private theorem box27686_19_gram1237_run : box27686_19_gram1236_left.bind (run row27686Orientation.signs 9 0x43a7a3419240507375a1a471973175317031) = box27686_19_gram1237_run0 :=
  box27686_19_gram1237_run0_eq

private def box27686_19_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1237_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1237_left : Option (Grid 12) := box27686_19_gram1237_leftRows.map Grid.ofRows
private theorem box27686_19_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1237_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1237_left := by decide +kernel

private def box27686_19_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1237_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1237_right : Option (Grid 12) := box27686_19_gram1237_rightRows.map Grid.ofRows
private theorem box27686_19_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1237_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1237_right := by decide +kernel

private def box27686_19_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1237_left.bind (run row27686Orientation.signs 4 0xa17575a3a3417531))).map Grid.toRows)
private def box27686_19_gram1238_run0 : Option (Grid 12) := box27686_19_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1238_run0_eq : (box27686_19_gram1237_left.bind (run row27686Orientation.signs 4 0xa17575a3a3417531)) = box27686_19_gram1238_run0 := by decide +kernel

private theorem box27686_19_gram1238_run : box27686_19_gram1237_left.bind (run row27686Orientation.signs 4 0xa17575a3a3417531) = box27686_19_gram1238_run0 :=
  box27686_19_gram1238_run0_eq

def box27686_19_gram1238 : Tree 12 := .close 4 0xa17575a3a3417531
private theorem box27686_19_gram1238_checked : box27686_19_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1237_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1238_run (by decide +kernel)

private def box27686_19_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1237_right.bind (run row27686Orientation.signs 32 0x75a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a051a341503132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a043a775a3a273547153717351a05175a3a341a471637153714371))).map Grid.toRows)
private def box27686_19_gram1239_run0 : Option (Grid 12) := box27686_19_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1239_run0_eq : (box27686_19_gram1237_right.bind (run row27686Orientation.signs 32 0x75a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a051a341503132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a043a775a3a273547153717351a05175a3a341a471637153714371)) = box27686_19_gram1239_run0 := by decide +kernel

private def box27686_19_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1239_run0.bind (run row27686Orientation.signs 18 0x75a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a051))).map Grid.toRows)
private def box27686_19_gram1239_run32 : Option (Grid 12) := box27686_19_gram1239_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1239_run32_eq : (box27686_19_gram1239_run0.bind (run row27686Orientation.signs 18 0x75a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a051)) = box27686_19_gram1239_run32 := by decide +kernel

private theorem box27686_19_gram1239_run : box27686_19_gram1237_right.bind (run row27686Orientation.signs 50 0x75a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a051a341503132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a043a775a3a273547153717351a05175a3a341a471637153714371) = box27686_19_gram1239_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x75a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a051a341503132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a043a775a3a273547153717351a05175a3a341a471637153714371 box27686_19_gram1239_run0_eq (box27686_19_gram1239_run32_eq)

private def box27686_19_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1239_run32 0 0 1 10 (173053319372764) false).map Grid.toRows)
private def box27686_19_gram1239_left : Option (Grid 12) := box27686_19_gram1239_leftRows.map Grid.ofRows
private theorem box27686_19_gram1239_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1239_run32 0 0 1 10 (173053319372764) false = box27686_19_gram1239_left := by decide +kernel

private def box27686_19_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1239_run32 0 0 1 10 (173053319372764) true).map Grid.toRows)
private def box27686_19_gram1239_right : Option (Grid 12) := box27686_19_gram1239_rightRows.map Grid.ofRows
private theorem box27686_19_gram1239_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1239_run32 0 0 1 10 (173053319372764) true = box27686_19_gram1239_right := by decide +kernel

private def box27686_19_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1239_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273527376a26372537173514351a0517051a3415031403132a0a940984084a743a787a375a390a380a3a27380a1a4715471537173514351a051a341503132a0a940))).map Grid.toRows)
private def box27686_19_gram1240_run0 : Option (Grid 12) := box27686_19_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1240_run0_eq : (box27686_19_gram1239_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273527376a26372537173514351a0517051a3415031403132a0a940984084a743a787a375a390a380a3a27380a1a4715471537173514351a051a341503132a0a940)) = box27686_19_gram1240_run0 := by decide +kernel

private def box27686_19_gram1240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1240_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273))).map Grid.toRows)
private def box27686_19_gram1240_run32 : Option (Grid 12) := box27686_19_gram1240_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1240_run32_eq : (box27686_19_gram1240_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273)) = box27686_19_gram1240_run32 := by decide +kernel

private def box27686_19_gram1240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1240_run32.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a3))).map Grid.toRows)
private def box27686_19_gram1240_run64 : Option (Grid 12) := box27686_19_gram1240_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1240_run64_eq : (box27686_19_gram1240_run32.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a3)) = box27686_19_gram1240_run64 := by decide +kernel

private def box27686_19_gram1240_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1240_run64.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_19_gram1240_run96 : Option (Grid 12) := box27686_19_gram1240_run96Rows.map Grid.ofRows
private theorem box27686_19_gram1240_run96_eq : (box27686_19_gram1240_run64.bind (run row27686Orientation.signs 1 0x8621)) = box27686_19_gram1240_run96 := by decide +kernel

private theorem box27686_19_gram1240_run : box27686_19_gram1239_left.bind (run row27686Orientation.signs 97 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273527376a26372537173514351a0517051a3415031403132a0a940984084a743a787a375a390a380a3a27380a1a4715471537173514351a051a341503132a0a940) = box27686_19_gram1240_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273527376a26372537173514351a0517051a3415031403132a0a940984084a743a787a375a390a380a3a27380a1a4715471537173514351a051a341503132a0a940 box27686_19_gram1240_run0_eq (run_from_eq row27686Orientation.signs 32 33 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273 box27686_19_gram1240_run32_eq (run_from_eq row27686Orientation.signs 32 1 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a3 box27686_19_gram1240_run64_eq (box27686_19_gram1240_run96_eq)))

def box27686_19_gram1240 : Tree 12 := .close 97 0x862186b996b898b661a5967575a381a395738273217353717351a341a6218621762132a098409740954086b984a743a761a5a67587a396a395a375a381a390a380a38493a27382732173a65376929672635253717351a0517051a341543170315031403192a032a0a9409840974084a743a7a67587a375a392a390a380a38493a273527376a26372537173514351a0517051a3415031403132a0a940984084a743a787a375a390a380a3a27380a1a4715471537173514351a051a341503132a0a940
private theorem box27686_19_gram1240_checked : box27686_19_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1239_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1240_run (by decide +kernel)

private def box27686_19_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1239_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1241_run0 : Option (Grid 12) := box27686_19_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1241_run0_eq : (box27686_19_gram1239_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1241_run0 := by decide +kernel

private theorem box27686_19_gram1241_run : box27686_19_gram1239_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1241_run0 :=
  box27686_19_gram1241_run0_eq

def box27686_19_gram1241 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1241_checked : box27686_19_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1239_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1241_run (by decide +kernel)

def box27686_19_gram1239 : Tree 12 := .split 50 0x75a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a051a341503132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a043a775a3a273547153717351a05175a3a341a471637153714371 1 10 (173053319372764) box27686_19_gram1240 box27686_19_gram1241
private theorem box27686_19_gram1239_checked : box27686_19_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1237_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1239_run box27686_19_gram1239_left_eq box27686_19_gram1239_right_eq box27686_19_gram1240_checked box27686_19_gram1241_checked

def box27686_19_gram1237 : Tree 12 := .split 9 0x43a7a3419240507375a1a471973175317031 1 7 (-104195473702613) box27686_19_gram1238 box27686_19_gram1239
private theorem box27686_19_gram1237_checked : box27686_19_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1236_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1237_run box27686_19_gram1237_left_eq box27686_19_gram1237_right_eq box27686_19_gram1238_checked box27686_19_gram1239_checked

private def box27686_19_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1236_right.bind (run row27686Orientation.signs 6 0x9230954175a1a47154719731))).map Grid.toRows)
private def box27686_19_gram1242_run0 : Option (Grid 12) := box27686_19_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1242_run0_eq : (box27686_19_gram1236_right.bind (run row27686Orientation.signs 6 0x9230954175a1a47154719731)) = box27686_19_gram1242_run0 := by decide +kernel

private theorem box27686_19_gram1242_run : box27686_19_gram1236_right.bind (run row27686Orientation.signs 6 0x9230954175a1a47154719731) = box27686_19_gram1242_run0 :=
  box27686_19_gram1242_run0_eq

private def box27686_19_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1242_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram1242_left : Option (Grid 12) := box27686_19_gram1242_leftRows.map Grid.ofRows
private theorem box27686_19_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1242_run0 0 0 3 7 (52854312531021) false = box27686_19_gram1242_left := by decide +kernel

private def box27686_19_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1242_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram1242_right : Option (Grid 12) := box27686_19_gram1242_rightRows.map Grid.ofRows
private theorem box27686_19_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1242_run0 0 0 3 7 (52854312531021) true = box27686_19_gram1242_right := by decide +kernel

private def box27686_19_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1242_left.bind (run row27686Orientation.signs 13 0x84a787a187a381a3a34143a7a34143a7a34143a7a34143a7a341))).map Grid.toRows)
private def box27686_19_gram1243_run0 : Option (Grid 12) := box27686_19_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1243_run0_eq : (box27686_19_gram1242_left.bind (run row27686Orientation.signs 13 0x84a787a187a381a3a34143a7a34143a7a34143a7a34143a7a341)) = box27686_19_gram1243_run0 := by decide +kernel

private theorem box27686_19_gram1243_run : box27686_19_gram1242_left.bind (run row27686Orientation.signs 13 0x84a787a187a381a3a34143a7a34143a7a34143a7a34143a7a341) = box27686_19_gram1243_run0 :=
  box27686_19_gram1243_run0_eq

private def box27686_19_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1243_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1243_left : Option (Grid 12) := box27686_19_gram1243_leftRows.map Grid.ofRows
private theorem box27686_19_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1243_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1243_left := by decide +kernel

private def box27686_19_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1243_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1243_right : Option (Grid 12) := box27686_19_gram1243_rightRows.map Grid.ofRows
private theorem box27686_19_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1243_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1243_right := by decide +kernel

private def box27686_19_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1243_left.bind (run row27686Orientation.signs 26 0x92a3527353715031a94075a3904376a25371a34143a775a3a2736372a051a34140313270984043a780735073a471847163717031))).map Grid.toRows)
private def box27686_19_gram1244_run0 : Option (Grid 12) := box27686_19_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1244_run0_eq : (box27686_19_gram1243_left.bind (run row27686Orientation.signs 26 0x92a3527353715031a94075a3904376a25371a34143a775a3a2736372a051a34140313270984043a780735073a471847163717031)) = box27686_19_gram1244_run0 := by decide +kernel

private theorem box27686_19_gram1244_run : box27686_19_gram1243_left.bind (run row27686Orientation.signs 26 0x92a3527353715031a94075a3904376a25371a34143a775a3a2736372a051a34140313270984043a780735073a471847163717031) = box27686_19_gram1244_run0 :=
  box27686_19_gram1244_run0_eq

private def box27686_19_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1244_run0 0 0 1 10 (173053319372764) false).map Grid.toRows)
private def box27686_19_gram1244_left : Option (Grid 12) := box27686_19_gram1244_leftRows.map Grid.ofRows
private theorem box27686_19_gram1244_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1244_run0 0 0 1 10 (173053319372764) false = box27686_19_gram1244_left := by decide +kernel

private def box27686_19_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1244_run0 0 0 1 10 (173053319372764) true).map Grid.toRows)
private def box27686_19_gram1244_right : Option (Grid 12) := box27686_19_gram1244_rightRows.map Grid.ofRows
private theorem box27686_19_gram1244_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1244_run0 0 0 1 10 (173053319372764) true = box27686_19_gram1244_right := by decide +kernel

private def box27686_19_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1244_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371862176219740914086b961a596a390a3987382732173914363524031a62132a0a940974043a761a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051))).map Grid.toRows)
private def box27686_19_gram1245_run0 : Option (Grid 12) := box27686_19_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1245_run0_eq : (box27686_19_gram1244_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371862176219740914086b961a596a390a3987382732173914363524031a62132a0a940974043a761a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051)) = box27686_19_gram1245_run0 := by decide +kernel

private def box27686_19_gram1245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1245_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b6637575a3987396715371862176219740914086b961a596a3))).map Grid.toRows)
private def box27686_19_gram1245_run32 : Option (Grid 12) := box27686_19_gram1245_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1245_run32_eq : (box27686_19_gram1245_run0.bind (run row27686Orientation.signs 15 0x63b8b39898b6637575a3987396715371862176219740914086b961a596a3)) = box27686_19_gram1245_run32 := by decide +kernel

private theorem box27686_19_gram1245_run : box27686_19_gram1244_left.bind (run row27686Orientation.signs 47 0x63b8b39898b6637575a3987396715371862176219740914086b961a596a390a3987382732173914363524031a62132a0a940974043a761a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051) = box27686_19_gram1245_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b8b39898b6637575a3987396715371862176219740914086b961a596a390a3987382732173914363524031a62132a0a940974043a761a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051 box27686_19_gram1245_run0_eq (box27686_19_gram1245_run32_eq)

def box27686_19_gram1245 : Tree 12 := .close 47 0x63b8b39898b6637575a3987396715371862176219740914086b961a596a390a3987382732173914363524031a62132a0a940974043a761a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051
private theorem box27686_19_gram1245_checked : box27686_19_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1244_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1245_run (by decide +kernel)

private def box27686_19_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1244_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1246_run0 : Option (Grid 12) := box27686_19_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1246_run0_eq : (box27686_19_gram1244_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1246_run0 := by decide +kernel

private theorem box27686_19_gram1246_run : box27686_19_gram1244_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1246_run0 :=
  box27686_19_gram1246_run0_eq

def box27686_19_gram1246 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1246_checked : box27686_19_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1244_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1246_run (by decide +kernel)

def box27686_19_gram1244 : Tree 12 := .split 26 0x92a3527353715031a94075a3904376a25371a34143a775a3a2736372a051a34140313270984043a780735073a471847163717031 1 10 (173053319372764) box27686_19_gram1245 box27686_19_gram1246
private theorem box27686_19_gram1244_checked : box27686_19_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1243_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1244_run box27686_19_gram1244_left_eq box27686_19_gram1244_right_eq box27686_19_gram1245_checked box27686_19_gram1246_checked

private def box27686_19_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1243_right.bind (run row27686Orientation.signs 32 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273914376a25371a341403132a09840974043a797a375a392a380a3a2736372a47184715371a341a03140313270a940a173a073a07287a1a471a371437170314031))).map Grid.toRows)
private def box27686_19_gram1247_run0 : Option (Grid 12) := box27686_19_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1247_run0_eq : (box27686_19_gram1243_right.bind (run row27686Orientation.signs 32 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273914376a25371a341403132a09840974043a797a375a392a380a3a2736372a47184715371a341a03140313270a940a173a073a07287a1a471a371437170314031)) = box27686_19_gram1247_run0 := by decide +kernel

private def box27686_19_gram1247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1247_run0.bind (run row27686Orientation.signs 32 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273))).map Grid.toRows)
private def box27686_19_gram1247_run32 : Option (Grid 12) := box27686_19_gram1247_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1247_run32_eq : (box27686_19_gram1247_run0.bind (run row27686Orientation.signs 32 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273)) = box27686_19_gram1247_run32 := by decide +kernel

private def box27686_19_gram1247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1247_run32.bind (run row27686Orientation.signs 22 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a5))).map Grid.toRows)
private def box27686_19_gram1247_run64 : Option (Grid 12) := box27686_19_gram1247_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1247_run64_eq : (box27686_19_gram1247_run32.bind (run row27686Orientation.signs 22 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a5)) = box27686_19_gram1247_run64 := by decide +kernel

private theorem box27686_19_gram1247_run : box27686_19_gram1243_right.bind (run row27686Orientation.signs 86 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273914376a25371a341403132a09840974043a797a375a392a380a3a2736372a47184715371a341a03140313270a940a173a073a07287a1a471a371437170314031) = box27686_19_gram1247_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273914376a25371a341403132a09840974043a797a375a392a380a3a2736372a47184715371a341a03140313270a940a173a073a07287a1a471a371437170314031 box27686_19_gram1247_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273 box27686_19_gram1247_run32_eq (box27686_19_gram1247_run64_eq))

private def box27686_19_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1247_run64 0 0 1 10 (172546880873993) false).map Grid.toRows)
private def box27686_19_gram1247_left : Option (Grid 12) := box27686_19_gram1247_leftRows.map Grid.ofRows
private theorem box27686_19_gram1247_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1247_run64 0 0 1 10 (172546880873993) false = box27686_19_gram1247_left := by decide +kernel

private def box27686_19_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1247_run64 0 0 1 10 (172546880873993) true).map Grid.toRows)
private def box27686_19_gram1247_right : Option (Grid 12) := box27686_19_gram1247_rightRows.map Grid.ofRows
private theorem box27686_19_gram1247_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1247_run64 0 0 1 10 (172546880873993) true = box27686_19_gram1247_right := by decide +kernel

private def box27686_19_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1247_left.bind (run row27686Orientation.signs 32 0x862186b996b821a798b661a581a39873a273827321739671a651a341a6218621762132a09740914086b943a721a761a597a387a381a390a39873a2738273217391439671a3414031a621762132a0a9409740914043a721a761a5a67597a387a390a3a273769275a19671a471a341a621))).map Grid.toRows)
private def box27686_19_gram1248_run0 : Option (Grid 12) := box27686_19_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1248_run0_eq : (box27686_19_gram1247_left.bind (run row27686Orientation.signs 32 0x862186b996b821a798b661a581a39873a273827321739671a651a341a6218621762132a09740914086b943a721a761a597a387a381a390a39873a2738273217391439671a3414031a621762132a0a9409740914043a721a761a5a67597a387a390a3a273769275a19671a471a341a621)) = box27686_19_gram1248_run0 := by decide +kernel

private def box27686_19_gram1248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1248_run0.bind (run row27686Orientation.signs 24 0x862186b996b821a798b661a581a39873a273827321739671a651a341a6218621762132a09740914086b943a721a761a5))).map Grid.toRows)
private def box27686_19_gram1248_run32 : Option (Grid 12) := box27686_19_gram1248_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1248_run32_eq : (box27686_19_gram1248_run0.bind (run row27686Orientation.signs 24 0x862186b996b821a798b661a581a39873a273827321739671a651a341a6218621762132a09740914086b943a721a761a5)) = box27686_19_gram1248_run32 := by decide +kernel

private theorem box27686_19_gram1248_run : box27686_19_gram1247_left.bind (run row27686Orientation.signs 56 0x862186b996b821a798b661a581a39873a273827321739671a651a341a6218621762132a09740914086b943a721a761a597a387a381a390a39873a2738273217391439671a3414031a621762132a0a9409740914043a721a761a5a67597a387a390a3a273769275a19671a471a341a621) = box27686_19_gram1248_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x862186b996b821a798b661a581a39873a273827321739671a651a341a6218621762132a09740914086b943a721a761a597a387a381a390a39873a2738273217391439671a3414031a621762132a0a9409740914043a721a761a5a67597a387a390a3a273769275a19671a471a341a621 box27686_19_gram1248_run0_eq (box27686_19_gram1248_run32_eq)

def box27686_19_gram1248 : Tree 12 := .close 56 0x862186b996b821a798b661a581a39873a273827321739671a651a341a6218621762132a09740914086b943a721a761a597a387a381a390a39873a2738273217391439671a3414031a621762132a0a9409740914043a721a761a5a67597a387a390a3a273769275a19671a471a341a621
private theorem box27686_19_gram1248_checked : box27686_19_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1247_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1248_run (by decide +kernel)

private def box27686_19_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1247_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1249_run0 : Option (Grid 12) := box27686_19_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1249_run0_eq : (box27686_19_gram1247_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1249_run0 := by decide +kernel

private theorem box27686_19_gram1249_run : box27686_19_gram1247_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1249_run0 :=
  box27686_19_gram1249_run0_eq

def box27686_19_gram1249 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1249_checked : box27686_19_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1247_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1249_run (by decide +kernel)

def box27686_19_gram1247 : Tree 12 := .split 86 0x61a576929671a62161a592a37692a621a94061a597a392a390a3a2732173a62132a0a9409740914021a761a590a3a273a62161a52173a62132a0a94061a5a62161a5a62121a761a5a67575a3a2732173a653635232a090a3a27352739672537132a0a940974075a3a973a273914376a25371a341403132a09840974043a797a375a392a380a3a2736372a47184715371a341a03140313270a940a173a073a07287a1a471a371437170314031 1 10 (172546880873993) box27686_19_gram1248 box27686_19_gram1249
private theorem box27686_19_gram1247_checked : box27686_19_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1243_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1247_run box27686_19_gram1247_left_eq box27686_19_gram1247_right_eq box27686_19_gram1248_checked box27686_19_gram1249_checked

def box27686_19_gram1243 : Tree 12 := .split 13 0x84a787a187a381a3a34143a7a34143a7a34143a7a34143a7a341 1 7 (-81242858479229) box27686_19_gram1244 box27686_19_gram1247
private theorem box27686_19_gram1243_checked : box27686_19_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1242_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1243_run box27686_19_gram1243_left_eq box27686_19_gram1243_right_eq box27686_19_gram1244_checked box27686_19_gram1247_checked

private def box27686_19_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1242_right.bind (run row27686Orientation.signs 9 0x403143a787a387a1a34143a7a34150737031))).map Grid.toRows)
private def box27686_19_gram1250_run0 : Option (Grid 12) := box27686_19_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1250_run0_eq : (box27686_19_gram1242_right.bind (run row27686Orientation.signs 9 0x403143a787a387a1a34143a7a34150737031)) = box27686_19_gram1250_run0 := by decide +kernel

private theorem box27686_19_gram1250_run : box27686_19_gram1242_right.bind (run row27686Orientation.signs 9 0x403143a787a387a1a34143a7a34150737031) = box27686_19_gram1250_run0 :=
  box27686_19_gram1250_run0_eq

private def box27686_19_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1250_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1250_left : Option (Grid 12) := box27686_19_gram1250_leftRows.map Grid.ofRows
private theorem box27686_19_gram1250_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1250_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1250_left := by decide +kernel

private def box27686_19_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1250_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1250_right : Option (Grid 12) := box27686_19_gram1250_rightRows.map Grid.ofRows
private theorem box27686_19_gram1250_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1250_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1250_right := by decide +kernel

private def box27686_19_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1250_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a973a2732173a621327061a5a273a65391436352537170515431503175a352732173637253713270a940974032a7a67575a3904376a253717051a3415031403143a775a3a273a0735371a451a34154313270984084a743a787a375a38073a471a371637153717031))).map Grid.toRows)
private def box27686_19_gram1251_run0 : Option (Grid 12) := box27686_19_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1251_run0_eq : (box27686_19_gram1250_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a973a2732173a621327061a5a273a65391436352537170515431503175a352732173637253713270a940974032a7a67575a3904376a253717051a3415031403143a775a3a273a0735371a451a34154313270984084a743a787a375a38073a471a371637153717031)) = box27686_19_gram1251_run0 := by decide +kernel

private def box27686_19_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1251_run0.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a973a2732173a621327061a5a273a65391436352537170515431503175a352732173637253713270))).map Grid.toRows)
private def box27686_19_gram1251_run32 : Option (Grid 12) := box27686_19_gram1251_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1251_run32_eq : (box27686_19_gram1251_run0.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a973a2732173a621327061a5a273a65391436352537170515431503175a352732173637253713270)) = box27686_19_gram1251_run32 := by decide +kernel

private theorem box27686_19_gram1251_run : box27686_19_gram1250_left.bind (run row27686Orientation.signs 59 0x61a5a62161a5a62161a5a62161a5a973a2732173a621327061a5a273a65391436352537170515431503175a352732173637253713270a940974032a7a67575a3904376a253717051a3415031403143a775a3a273a0735371a451a34154313270984084a743a787a375a38073a471a371637153717031) = box27686_19_gram1251_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x61a5a62161a5a62161a5a62161a5a973a2732173a621327061a5a273a65391436352537170515431503175a352732173637253713270a940974032a7a67575a3904376a253717051a3415031403143a775a3a273a0735371a451a34154313270984084a743a787a375a38073a471a371637153717031 box27686_19_gram1251_run0_eq (box27686_19_gram1251_run32_eq)

private def box27686_19_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1251_run32 0 0 1 10 (173053319372764) false).map Grid.toRows)
private def box27686_19_gram1251_left : Option (Grid 12) := box27686_19_gram1251_leftRows.map Grid.ofRows
private theorem box27686_19_gram1251_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1251_run32 0 0 1 10 (173053319372764) false = box27686_19_gram1251_left := by decide +kernel

private def box27686_19_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1251_run32 0 0 1 10 (173053319372764) true).map Grid.toRows)
private def box27686_19_gram1251_right : Option (Grid 12) := box27686_19_gram1251_rightRows.map Grid.ofRows
private theorem box27686_19_gram1251_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1251_run32 0 0 1 10 (173053319372764) true = box27686_19_gram1251_right := by decide +kernel

private def box27686_19_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1251_left.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a390a38193987382732173a65391439671a451a34154314031a621762132a0a9409740914043a761a587a390a376a2a471a451a051a621))).map Grid.toRows)
private def box27686_19_gram1252_run0 : Option (Grid 12) := box27686_19_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1252_run0_eq : (box27686_19_gram1251_left.bind (run row27686Orientation.signs 32 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a390a38193987382732173a65391439671a451a34154314031a621762132a0a9409740914043a761a587a390a376a2a471a451a051a621)) = box27686_19_gram1252_run0 := by decide +kernel

private def box27686_19_gram1252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1252_run0.bind (run row27686Orientation.signs 15 0x63a996b898b6637575a3987396715371a651a34186217621a94097409140))).map Grid.toRows)
private def box27686_19_gram1252_run32 : Option (Grid 12) := box27686_19_gram1252_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1252_run32_eq : (box27686_19_gram1252_run0.bind (run row27686Orientation.signs 15 0x63a996b898b6637575a3987396715371a651a34186217621a94097409140)) = box27686_19_gram1252_run32 := by decide +kernel

private theorem box27686_19_gram1252_run : box27686_19_gram1251_left.bind (run row27686Orientation.signs 47 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a390a38193987382732173a65391439671a451a34154314031a621762132a0a9409740914043a761a587a390a376a2a471a451a051a621) = box27686_19_gram1252_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a390a38193987382732173a65391439671a451a34154314031a621762132a0a9409740914043a761a587a390a376a2a471a451a051a621 box27686_19_gram1252_run0_eq (box27686_19_gram1252_run32_eq)

def box27686_19_gram1252 : Tree 12 := .close 47 0x63a996b898b6637575a3987396715371a651a34186217621a9409740914086b943a761a587a375a390a38193987382732173a65391439671a451a34154314031a621762132a0a9409740914043a761a587a390a376a2a471a451a051a621
private theorem box27686_19_gram1252_checked : box27686_19_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1251_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1252_run (by decide +kernel)

private def box27686_19_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1251_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1253_run0 : Option (Grid 12) := box27686_19_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1253_run0_eq : (box27686_19_gram1251_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1253_run0 := by decide +kernel

private theorem box27686_19_gram1253_run : box27686_19_gram1251_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1253_run0 :=
  box27686_19_gram1253_run0_eq

def box27686_19_gram1253 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1253_checked : box27686_19_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1251_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1253_run (by decide +kernel)

def box27686_19_gram1251 : Tree 12 := .split 59 0x61a5a62161a5a62161a5a62161a5a973a2732173a621327061a5a273a65391436352537170515431503175a352732173637253713270a940974032a7a67575a3904376a253717051a3415031403143a775a3a273a0735371a451a34154313270984084a743a787a375a38073a471a371637153717031 1 10 (173053319372764) box27686_19_gram1252 box27686_19_gram1253
private theorem box27686_19_gram1251_checked : box27686_19_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1250_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1251_run box27686_19_gram1251_left_eq box27686_19_gram1251_right_eq box27686_19_gram1252_checked box27686_19_gram1253_checked

private def box27686_19_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1250_right.bind (run row27686Orientation.signs 12 0x5031637253714031327032a775a3a3716371537143717031))).map Grid.toRows)
private def box27686_19_gram1254_run0 : Option (Grid 12) := box27686_19_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1254_run0_eq : (box27686_19_gram1250_right.bind (run row27686Orientation.signs 12 0x5031637253714031327032a775a3a3716371537143717031)) = box27686_19_gram1254_run0 := by decide +kernel

private theorem box27686_19_gram1254_run : box27686_19_gram1250_right.bind (run row27686Orientation.signs 12 0x5031637253714031327032a775a3a3716371537143717031) = box27686_19_gram1254_run0 :=
  box27686_19_gram1254_run0_eq

private def box27686_19_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1254_run0 0 0 1 10 (173053319372764) false).map Grid.toRows)
private def box27686_19_gram1254_left : Option (Grid 12) := box27686_19_gram1254_leftRows.map Grid.ofRows
private theorem box27686_19_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1254_run0 0 0 1 10 (173053319372764) false = box27686_19_gram1254_left := by decide +kernel

private def box27686_19_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1254_run0 0 0 1 10 (173053319372764) true).map Grid.toRows)
private def box27686_19_gram1254_right : Option (Grid 12) := box27686_19_gram1254_rightRows.map Grid.ofRows
private theorem box27686_19_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1254_run0 0 0 1 10 (173053319372764) true = box27686_19_gram1254_right := by decide +kernel

private def box27686_19_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1254_left.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a94043a732a721a761a597a387a396a392a381a390a3a2732173a65363525371a34132a0a94043a7a675a273527375a180a1a471a051))).map Grid.toRows)
private def box27686_19_gram1255_run0 : Option (Grid 12) := box27686_19_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1255_run0_eq : (box27686_19_gram1254_left.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a94043a732a721a761a597a387a396a392a381a390a3a2732173a65363525371a34132a0a94043a7a675a273527375a180a1a471a051)) = box27686_19_gram1255_run0 := by decide +kernel

private def box27686_19_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1255_run0.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a341))).map Grid.toRows)
private def box27686_19_gram1255_run32 : Option (Grid 12) := box27686_19_gram1255_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1255_run32_eq : (box27686_19_gram1255_run0.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a341)) = box27686_19_gram1255_run32 := by decide +kernel

private def box27686_19_gram1255_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1255_run32.bind (run row27686Orientation.signs 13 0x976276919671976196b898b661a59671a651a621862176219840))).map Grid.toRows)
private def box27686_19_gram1255_run64 : Option (Grid 12) := box27686_19_gram1255_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1255_run64_eq : (box27686_19_gram1255_run32.bind (run row27686Orientation.signs 13 0x976276919671976196b898b661a59671a651a621862176219840)) = box27686_19_gram1255_run64 := by decide +kernel

private theorem box27686_19_gram1255_run : box27686_19_gram1254_left.bind (run row27686Orientation.signs 77 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a94043a732a721a761a597a387a396a392a381a390a3a2732173a65363525371a34132a0a94043a7a675a273527375a180a1a471a051) = box27686_19_gram1255_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a94043a732a721a761a597a387a396a392a381a390a3a2732173a65363525371a34132a0a94043a7a675a273527375a180a1a471a051 box27686_19_gram1255_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a341 box27686_19_gram1255_run32_eq (box27686_19_gram1255_run64_eq))

def box27686_19_gram1255 : Tree 12 := .close 77 0x976276919671976196b898b661a59671a651a62186217621984086b921a79675617597a392a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a581a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a94043a732a721a761a597a387a396a392a381a390a3a2732173a65363525371a34132a0a94043a7a675a273527375a180a1a471a051
private theorem box27686_19_gram1255_checked : box27686_19_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1254_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1255_run (by decide +kernel)

private def box27686_19_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1254_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1256_run0 : Option (Grid 12) := box27686_19_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1256_run0_eq : (box27686_19_gram1254_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1256_run0 := by decide +kernel

private theorem box27686_19_gram1256_run : box27686_19_gram1254_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1256_run0 :=
  box27686_19_gram1256_run0_eq

def box27686_19_gram1256 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1256_checked : box27686_19_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1254_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1256_run (by decide +kernel)

def box27686_19_gram1254 : Tree 12 := .split 12 0x5031637253714031327032a775a3a3716371537143717031 1 10 (173053319372764) box27686_19_gram1255 box27686_19_gram1256
private theorem box27686_19_gram1254_checked : box27686_19_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1250_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1254_run box27686_19_gram1254_left_eq box27686_19_gram1254_right_eq box27686_19_gram1255_checked box27686_19_gram1256_checked

def box27686_19_gram1250 : Tree 12 := .split 9 0x403143a787a387a1a34143a7a34150737031 1 7 (-81242858479229) box27686_19_gram1251 box27686_19_gram1254
private theorem box27686_19_gram1250_checked : box27686_19_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1242_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1250_run box27686_19_gram1250_left_eq box27686_19_gram1250_right_eq box27686_19_gram1251_checked box27686_19_gram1254_checked

def box27686_19_gram1242 : Tree 12 := .split 6 0x9230954175a1a47154719731 3 7 (52854312531021) box27686_19_gram1243 box27686_19_gram1250
private theorem box27686_19_gram1242_checked : box27686_19_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1236_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1242_run box27686_19_gram1242_left_eq box27686_19_gram1242_right_eq box27686_19_gram1243_checked box27686_19_gram1250_checked

def box27686_19_gram1236 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram1237 box27686_19_gram1242
private theorem box27686_19_gram1236_checked : box27686_19_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1235_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1236_run box27686_19_gram1236_left_eq box27686_19_gram1236_right_eq box27686_19_gram1237_checked box27686_19_gram1242_checked

private def box27686_19_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1235_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1257_run0 : Option (Grid 12) := box27686_19_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1257_run0_eq : (box27686_19_gram1235_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1257_run0 := by decide +kernel

private theorem box27686_19_gram1257_run : box27686_19_gram1235_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1257_run0 :=
  box27686_19_gram1257_run0_eq

def box27686_19_gram1257 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1257_checked : box27686_19_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1235_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1257_run (by decide +kernel)

def box27686_19_gram1235 : Tree 12 := .split 0 0x0 1 10 (184529626984456) box27686_19_gram1236 box27686_19_gram1257
theorem box27686_19_gram1235_checked : box27686_19_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1213_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1235_run box27686_19_gram1235_left_eq box27686_19_gram1235_right_eq box27686_19_gram1236_checked box27686_19_gram1257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
