module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1267_right.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_20_gram1287_run0 : Option (Grid 12) := box27686_20_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1287_run0_eq : (box27686_20_gram1267_right.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_20_gram1287_run0 := by decide +kernel

private theorem box27686_20_gram1287_run : box27686_20_gram1267_right.bind (run row27686Orientation.signs 1 0x75a3) = box27686_20_gram1287_run0 :=
  box27686_20_gram1287_run0_eq

private def box27686_20_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1287_run0 0 0 1 10 (184759304999174) false).map Grid.toRows)
private def box27686_20_gram1287_left : Option (Grid 12) := box27686_20_gram1287_leftRows.map Grid.ofRows
private theorem box27686_20_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1287_run0 0 0 1 10 (184759304999174) false = box27686_20_gram1287_left := by decide +kernel

private def box27686_20_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1287_run0 0 0 1 10 (184759304999174) true).map Grid.toRows)
private def box27686_20_gram1287_right : Option (Grid 12) := box27686_20_gram1287_rightRows.map Grid.ofRows
private theorem box27686_20_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1287_run0 0 0 1 10 (184759304999174) true = box27686_20_gram1287_right := by decide +kernel

private theorem box27686_20_gram1288_run : box27686_20_gram1287_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1287_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1287_left

private def box27686_20_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1287_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram1288_left : Option (Grid 12) := box27686_20_gram1288_leftRows.map Grid.ofRows
private theorem box27686_20_gram1288_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1287_left 0 0 1 7 (-93128684350647) false = box27686_20_gram1288_left := by decide +kernel

private def box27686_20_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1287_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram1288_right : Option (Grid 12) := box27686_20_gram1288_rightRows.map Grid.ofRows
private theorem box27686_20_gram1288_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1287_left 0 0 1 7 (-93128684350647) true = box27686_20_gram1288_right := by decide +kernel

private def box27686_20_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1288_left.bind (run row27686Orientation.signs 18 0x75a3a351537175a39741a3419230321043a79574917321735073a4715471537175317031))).map Grid.toRows)
private def box27686_20_gram1289_run0 : Option (Grid 12) := box27686_20_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1289_run0_eq : (box27686_20_gram1288_left.bind (run row27686Orientation.signs 18 0x75a3a351537175a39741a3419230321043a79574917321735073a4715471537175317031)) = box27686_20_gram1289_run0 := by decide +kernel

private theorem box27686_20_gram1289_run : box27686_20_gram1288_left.bind (run row27686Orientation.signs 18 0x75a3a351537175a39741a3419230321043a79574917321735073a4715471537175317031) = box27686_20_gram1289_run0 :=
  box27686_20_gram1289_run0_eq

private def box27686_20_gram1289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1289_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram1289_left : Option (Grid 12) := box27686_20_gram1289_leftRows.map Grid.ofRows
private theorem box27686_20_gram1289_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1289_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram1289_left := by decide +kernel

private def box27686_20_gram1289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1289_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram1289_right : Option (Grid 12) := box27686_20_gram1289_rightRows.map Grid.ofRows
private theorem box27686_20_gram1289_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1289_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram1289_right := by decide +kernel

private def box27686_20_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1289_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_20_gram1290_run0 : Option (Grid 12) := box27686_20_gram1290_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1290_run0_eq : (box27686_20_gram1289_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_20_gram1290_run0 := by decide +kernel

private theorem box27686_20_gram1290_run : box27686_20_gram1289_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_20_gram1290_run0 :=
  box27686_20_gram1290_run0_eq

def box27686_20_gram1290 : Tree 12 := .close 2 0xa1757531
private theorem box27686_20_gram1290_checked : box27686_20_gram1290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1289_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1290_run (by decide +kernel)

private def box27686_20_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1289_right.bind (run row27686Orientation.signs 32 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a075a35471537173514351a051a34175a35471537173514351a34175a35471537173514351a34143a775a3a273a4715471637153717351))).map Grid.toRows)
private def box27686_20_gram1291_run0 : Option (Grid 12) := box27686_20_gram1291_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1291_run0_eq : (box27686_20_gram1289_right.bind (run row27686Orientation.signs 32 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a075a35471537173514351a051a34175a35471537173514351a34175a35471537173514351a34143a775a3a273a4715471637153717351)) = box27686_20_gram1291_run0 := by decide +kernel

private def box27686_20_gram1291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1291_run0.bind (run row27686Orientation.signs 32 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471))).map Grid.toRows)
private def box27686_20_gram1291_run32 : Option (Grid 12) := box27686_20_gram1291_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1291_run32_eq : (box27686_20_gram1291_run0.bind (run row27686Orientation.signs 32 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471)) = box27686_20_gram1291_run32 := by decide +kernel

private def box27686_20_gram1291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1291_run32.bind (run row27686Orientation.signs 32 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051))).map Grid.toRows)
private def box27686_20_gram1291_run64 : Option (Grid 12) := box27686_20_gram1291_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1291_run64_eq : (box27686_20_gram1291_run32.bind (run row27686Orientation.signs 32 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051)) = box27686_20_gram1291_run64 := by decide +kernel

private def box27686_20_gram1291_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1291_run64.bind (run row27686Orientation.signs 25 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351))).map Grid.toRows)
private def box27686_20_gram1291_run96 : Option (Grid 12) := box27686_20_gram1291_run96Rows.map Grid.ofRows
private theorem box27686_20_gram1291_run96_eq : (box27686_20_gram1291_run64.bind (run row27686Orientation.signs 25 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351)) = box27686_20_gram1291_run96 := by decide +kernel

private theorem box27686_20_gram1291_run : box27686_20_gram1289_right.bind (run row27686Orientation.signs 121 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a075a35471537173514351a051a34175a35471537173514351a34175a35471537173514351a34143a775a3a273a4715471637153717351) = box27686_20_gram1291_run96 :=
  run_from_eq row27686Orientation.signs 32 89 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a075a35471537173514351a051a34175a35471537173514351a34175a35471537173514351a34143a775a3a273a4715471637153717351 box27686_20_gram1291_run0_eq (run_from_eq row27686Orientation.signs 32 57 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471 box27686_20_gram1291_run32_eq (run_from_eq row27686Orientation.signs 32 25 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051 box27686_20_gram1291_run64_eq (box27686_20_gram1291_run96_eq)))

private def box27686_20_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1291_run96 0 0 1 10 (173305477418108) false).map Grid.toRows)
private def box27686_20_gram1291_left : Option (Grid 12) := box27686_20_gram1291_leftRows.map Grid.ofRows
private theorem box27686_20_gram1291_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1291_run96 0 0 1 10 (173305477418108) false = box27686_20_gram1291_left := by decide +kernel

private def box27686_20_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1291_run96 0 0 1 10 (173305477418108) true).map Grid.toRows)
private def box27686_20_gram1291_right : Option (Grid 12) := box27686_20_gram1291_rightRows.map Grid.ofRows
private theorem box27686_20_gram1291_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1291_run96 0 0 1 10 (173305477418108) true = box27686_20_gram1291_right := by decide +kernel

private def box27686_20_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1291_left.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a45173514351a051a34154315031403132a0a940984084a743a787a375a390a380a3a973a27380a1a47154715371a45173514351a051a34154315031403132a0a9409740))).map Grid.toRows)
private def box27686_20_gram1292_run0 : Option (Grid 12) := box27686_20_gram1292_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1292_run0_eq : (box27686_20_gram1291_left.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a45173514351a051a34154315031403132a0a940984084a743a787a375a390a380a3a973a27380a1a47154715371a45173514351a051a34154315031403132a0a9409740)) = box27686_20_gram1292_run0 := by decide +kernel

private def box27686_20_gram1292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1292_run0.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a4517351))).map Grid.toRows)
private def box27686_20_gram1292_run32 : Option (Grid 12) := box27686_20_gram1292_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1292_run32_eq : (box27686_20_gram1292_run0.bind (run row27686Orientation.signs 32 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a4517351)) = box27686_20_gram1292_run32 := by decide +kernel

private def box27686_20_gram1292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1292_run32.bind (run row27686Orientation.signs 30 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a65376929672))).map Grid.toRows)
private def box27686_20_gram1292_run64 : Option (Grid 12) := box27686_20_gram1292_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1292_run64_eq : (box27686_20_gram1292_run32.bind (run row27686Orientation.signs 30 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a65376929672)) = box27686_20_gram1292_run64 := by decide +kernel

private theorem box27686_20_gram1292_run : box27686_20_gram1291_left.bind (run row27686Orientation.signs 94 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a45173514351a051a34154315031403132a0a940984084a743a787a375a390a380a3a973a27380a1a47154715371a45173514351a051a34154315031403132a0a9409740) = box27686_20_gram1292_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a45173514351a051a34154315031403132a0a940984084a743a787a375a390a380a3a973a27380a1a47154715371a45173514351a051a34154315031403132a0a9409740 box27686_20_gram1292_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a4517351 box27686_20_gram1292_run32_eq (box27686_20_gram1292_run64_eq))

def box27686_20_gram1292 : Tree 12 := .close 94 0x96b898b6967575a3957353717351a3418621762198409740954086b984a743a761a5a67587a396a375a381a390a380a3849382732173a6537692967263525371a45173514351a0517051a341543170315031403132a0a940984084a743a7a67587a375a392a390a380a38493a273527376a2637254715371a45173514351a051a34154315031403132a0a940984084a743a787a375a390a380a3a973a27380a1a47154715371a45173514351a051a34154315031403132a0a9409740
private theorem box27686_20_gram1292_checked : box27686_20_gram1292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1291_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1292_run (by decide +kernel)

private def box27686_20_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1291_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1293_run0 : Option (Grid 12) := box27686_20_gram1293_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1293_run0_eq : (box27686_20_gram1291_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1293_run0 := by decide +kernel

private theorem box27686_20_gram1293_run : box27686_20_gram1291_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1293_run0 :=
  box27686_20_gram1293_run0_eq

def box27686_20_gram1293 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1293_checked : box27686_20_gram1293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1291_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1293_run (by decide +kernel)

def box27686_20_gram1291 : Tree 12 := .split 121 0x43a775a390a3a973a27354715371a45173514351a051a341543170315031403132a043a775a3a27354715371a45173514351a051a3415431503132a0a940974043a775a390a3a27354715371a45173514351a0517051a341543170315031403132a0a94043a775a35471537173514351a051a341503175a3a2735471537173514351a34132a075a3a2735471537173514351a051a3415031403132a075a3a2735471537173514351a34132a075a3a2735471537173514351a34132a075a35471537173514351a051a34175a35471537173514351a34175a35471537173514351a34143a775a3a273a4715471637153717351 1 10 (173305477418108) box27686_20_gram1292 box27686_20_gram1293
private theorem box27686_20_gram1291_checked : box27686_20_gram1291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1289_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1291_run box27686_20_gram1291_left_eq box27686_20_gram1291_right_eq box27686_20_gram1292_checked box27686_20_gram1293_checked

def box27686_20_gram1289 : Tree 12 := .split 18 0x75a3a351537175a39741a3419230321043a79574917321735073a4715471537175317031 1 7 (-104582511931713) box27686_20_gram1290 box27686_20_gram1291
private theorem box27686_20_gram1289_checked : box27686_20_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1288_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1289_run box27686_20_gram1289_left_eq box27686_20_gram1289_right_eq box27686_20_gram1290_checked box27686_20_gram1291_checked

private def box27686_20_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1288_right.bind (run row27686Orientation.signs 6 0x923095413270a47154717031))).map Grid.toRows)
private def box27686_20_gram1294_run0 : Option (Grid 12) := box27686_20_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1294_run0_eq : (box27686_20_gram1288_right.bind (run row27686Orientation.signs 6 0x923095413270a47154717031)) = box27686_20_gram1294_run0 := by decide +kernel

private theorem box27686_20_gram1294_run : box27686_20_gram1288_right.bind (run row27686Orientation.signs 6 0x923095413270a47154717031) = box27686_20_gram1294_run0 :=
  box27686_20_gram1294_run0_eq

private def box27686_20_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1294_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram1294_left : Option (Grid 12) := box27686_20_gram1294_leftRows.map Grid.ofRows
private theorem box27686_20_gram1294_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1294_run0 0 0 3 7 (53227133008841) false = box27686_20_gram1294_left := by decide +kernel

private def box27686_20_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1294_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram1294_right : Option (Grid 12) := box27686_20_gram1294_rightRows.map Grid.ofRows
private theorem box27686_20_gram1294_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1294_run0 0 0 3 7 (53227133008841) true = box27686_20_gram1294_right := by decide +kernel

private def box27686_20_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1294_left.bind (run row27686Orientation.signs 8 0x84a787a381a387a1a34143a7a34143a7))).map Grid.toRows)
private def box27686_20_gram1295_run0 : Option (Grid 12) := box27686_20_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1295_run0_eq : (box27686_20_gram1294_left.bind (run row27686Orientation.signs 8 0x84a787a381a387a1a34143a7a34143a7)) = box27686_20_gram1295_run0 := by decide +kernel

private theorem box27686_20_gram1295_run : box27686_20_gram1294_left.bind (run row27686Orientation.signs 8 0x84a787a381a387a1a34143a7a34143a7) = box27686_20_gram1295_run0 :=
  box27686_20_gram1295_run0_eq

private def box27686_20_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1295_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1295_left : Option (Grid 12) := box27686_20_gram1295_leftRows.map Grid.ofRows
private theorem box27686_20_gram1295_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1295_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1295_left := by decide +kernel

private def box27686_20_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1295_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1295_right : Option (Grid 12) := box27686_20_gram1295_rightRows.map Grid.ofRows
private theorem box27686_20_gram1295_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1295_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1295_right := by decide +kernel

private def box27686_20_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1295_left.bind (run row27686Orientation.signs 27 0x92a35031527376a2537197a375a3a27363725371a34140313270a940984043a775a3a07380735073a4718471a3716371537170314031))).map Grid.toRows)
private def box27686_20_gram1296_run0 : Option (Grid 12) := box27686_20_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1296_run0_eq : (box27686_20_gram1295_left.bind (run row27686Orientation.signs 27 0x92a35031527376a2537197a375a3a27363725371a34140313270a940984043a775a3a07380735073a4718471a3716371537170314031)) = box27686_20_gram1296_run0 := by decide +kernel

private theorem box27686_20_gram1296_run : box27686_20_gram1295_left.bind (run row27686Orientation.signs 27 0x92a35031527376a2537197a375a3a27363725371a34140313270a940984043a775a3a07380735073a4718471a3716371537170314031) = box27686_20_gram1296_run0 :=
  box27686_20_gram1296_run0_eq

private def box27686_20_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1296_run0 0 0 1 10 (173305477418108) false).map Grid.toRows)
private def box27686_20_gram1296_left : Option (Grid 12) := box27686_20_gram1296_leftRows.map Grid.ofRows
private theorem box27686_20_gram1296_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1296_run0 0 0 1 10 (173305477418108) false = box27686_20_gram1296_left := by decide +kernel

private def box27686_20_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1296_run0 0 0 1 10 (173305477418108) true).map Grid.toRows)
private def box27686_20_gram1296_right : Option (Grid 12) := box27686_20_gram1296_rightRows.map Grid.ofRows
private theorem box27686_20_gram1296_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1296_run0 0 0 1 10 (173305477418108) true = box27686_20_gram1296_right := by decide +kernel

private def box27686_20_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1296_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621914086b961a596a398738273217391436352a62132a0a940974061a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051))).map Grid.toRows)
private def box27686_20_gram1297_run0 : Option (Grid 12) := box27686_20_gram1297_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1297_run0_eq : (box27686_20_gram1296_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621914086b961a596a398738273217391436352a62132a0a940974061a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051)) = box27686_20_gram1297_run0 := by decide +kernel

private def box27686_20_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1297_run0.bind (run row27686Orientation.signs 6 0x96b898b69671862176219140))).map Grid.toRows)
private def box27686_20_gram1297_run32 : Option (Grid 12) := box27686_20_gram1297_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1297_run32_eq : (box27686_20_gram1297_run0.bind (run row27686Orientation.signs 6 0x96b898b69671862176219140)) = box27686_20_gram1297_run32 := by decide +kernel

private theorem box27686_20_gram1297_run : box27686_20_gram1296_left.bind (run row27686Orientation.signs 38 0x96b898b6967186217621914086b961a596a398738273217391436352a62132a0a940974061a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051) = box27686_20_gram1297_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b6967186217621914086b961a596a398738273217391436352a62132a0a940974061a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051 box27686_20_gram1297_run0_eq (box27686_20_gram1297_run32_eq)

def box27686_20_gram1297 : Tree 12 := .close 38 0x96b898b6967186217621914086b961a596a398738273217391436352a62132a0a940974061a5a67587a375a381a390a3a27352732173a65396726352a341403132a0a940974043a7a471a051
private theorem box27686_20_gram1297_checked : box27686_20_gram1297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1296_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1297_run (by decide +kernel)

private def box27686_20_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1296_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1298_run0 : Option (Grid 12) := box27686_20_gram1298_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1298_run0_eq : (box27686_20_gram1296_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1298_run0 := by decide +kernel

private theorem box27686_20_gram1298_run : box27686_20_gram1296_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1298_run0 :=
  box27686_20_gram1298_run0_eq

def box27686_20_gram1298 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1298_checked : box27686_20_gram1298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1296_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1298_run (by decide +kernel)

def box27686_20_gram1296 : Tree 12 := .split 27 0x92a35031527376a2537197a375a3a27363725371a34140313270a940984043a775a3a07380735073a4718471a3716371537170314031 1 10 (173305477418108) box27686_20_gram1297 box27686_20_gram1298
private theorem box27686_20_gram1296_checked : box27686_20_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1295_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1296_run box27686_20_gram1296_left_eq box27686_20_gram1296_right_eq box27686_20_gram1297_checked box27686_20_gram1298_checked

private def box27686_20_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1295_right.bind (run row27686Orientation.signs 32 0x32a0a94021a761a5a67575a3a2732173a653635232a0a273527376a25371a341403132a075a3a27391436372a4715371a341327075a3a173a072a471a37153714371a0317031))).map Grid.toRows)
private def box27686_20_gram1299_run0 : Option (Grid 12) := box27686_20_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1299_run0_eq : (box27686_20_gram1295_right.bind (run row27686Orientation.signs 32 0x32a0a94021a761a5a67575a3a2732173a653635232a0a273527376a25371a341403132a075a3a27391436372a4715371a341327075a3a173a072a471a37153714371a0317031)) = box27686_20_gram1299_run0 := by decide +kernel

private def box27686_20_gram1299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1299_run0.bind (run row27686Orientation.signs 3 0x32a0a94021a7))).map Grid.toRows)
private def box27686_20_gram1299_run32 : Option (Grid 12) := box27686_20_gram1299_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1299_run32_eq : (box27686_20_gram1299_run0.bind (run row27686Orientation.signs 3 0x32a0a94021a7)) = box27686_20_gram1299_run32 := by decide +kernel

private theorem box27686_20_gram1299_run : box27686_20_gram1295_right.bind (run row27686Orientation.signs 35 0x32a0a94021a761a5a67575a3a2732173a653635232a0a273527376a25371a341403132a075a3a27391436372a4715371a341327075a3a173a072a471a37153714371a0317031) = box27686_20_gram1299_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x32a0a94021a761a5a67575a3a2732173a653635232a0a273527376a25371a341403132a075a3a27391436372a4715371a341327075a3a173a072a471a37153714371a0317031 box27686_20_gram1299_run0_eq (box27686_20_gram1299_run32_eq)

private def box27686_20_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1299_run32 0 0 1 10 (172487822401552) false).map Grid.toRows)
private def box27686_20_gram1299_left : Option (Grid 12) := box27686_20_gram1299_leftRows.map Grid.ofRows
private theorem box27686_20_gram1299_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1299_run32 0 0 1 10 (172487822401552) false = box27686_20_gram1299_left := by decide +kernel

private def box27686_20_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1299_run32 0 0 1 10 (172487822401552) true).map Grid.toRows)
private def box27686_20_gram1299_right : Option (Grid 12) := box27686_20_gram1299_rightRows.map Grid.ofRows
private theorem box27686_20_gram1299_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1299_run32 0 0 1 10 (172487822401552) true = box27686_20_gram1299_right := by decide +kernel

private def box27686_20_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1299_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a743a721a761a597a387a381a390a380a3a2732173914376929671a3414031a62192a032a0a940974043a721a761a5a67597a392a390a3a27375a1a471a341a621))).map Grid.toRows)
private def box27686_20_gram1300_run0 : Option (Grid 12) := box27686_20_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1300_run0_eq : (box27686_20_gram1299_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a743a721a761a597a387a381a390a380a3a2732173914376929671a3414031a62192a032a0a940974043a721a761a5a67597a392a390a3a27375a1a471a341a621)) = box27686_20_gram1300_run0 := by decide +kernel

private def box27686_20_gram1300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1300_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a7))).map Grid.toRows)
private def box27686_20_gram1300_run32 : Option (Grid 12) := box27686_20_gram1300_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1300_run32_eq : (box27686_20_gram1300_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a7)) = box27686_20_gram1300_run32 := by decide +kernel

private def box27686_20_gram1300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1300_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696718621))).map Grid.toRows)
private def box27686_20_gram1300_run64 : Option (Grid 12) := box27686_20_gram1300_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1300_run64_eq : (box27686_20_gram1300_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696718621)) = box27686_20_gram1300_run64 := by decide +kernel

private theorem box27686_20_gram1300_run : box27686_20_gram1299_left.bind (run row27686Orientation.signs 69 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a743a721a761a597a387a381a390a380a3a2732173914376929671a3414031a62192a032a0a940974043a721a761a5a67597a392a390a3a27375a1a471a341a621) = box27686_20_gram1300_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a743a721a761a597a387a381a390a380a3a2732173914376929671a3414031a62192a032a0a940974043a721a761a5a67597a392a390a3a27375a1a471a341a621 box27686_20_gram1300_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a7 box27686_20_gram1300_run32_eq (box27686_20_gram1300_run64_eq))

def box27686_20_gram1300 : Tree 12 := .close 69 0x86b996b898b696718621762198409740914086b984a721a761a597a387a381a390a380a39873a273827321738073914387a19671a341a0314031a621762132a0a94098409740914084a743a721a761a597a387a381a390a380a3a2732173914376929671a3414031a62192a032a0a940974043a721a761a5a67597a392a390a3a27375a1a471a341a621
private theorem box27686_20_gram1300_checked : box27686_20_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1299_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1300_run (by decide +kernel)

private def box27686_20_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1299_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1301_run0 : Option (Grid 12) := box27686_20_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1301_run0_eq : (box27686_20_gram1299_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1301_run0 := by decide +kernel

private theorem box27686_20_gram1301_run : box27686_20_gram1299_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1301_run0 :=
  box27686_20_gram1301_run0_eq

def box27686_20_gram1301 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1301_checked : box27686_20_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1299_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1301_run (by decide +kernel)

def box27686_20_gram1299 : Tree 12 := .split 35 0x32a0a94021a761a5a67575a3a2732173a653635232a0a273527376a25371a341403132a075a3a27391436372a4715371a341327075a3a173a072a471a37153714371a0317031 1 10 (172487822401552) box27686_20_gram1300 box27686_20_gram1301
private theorem box27686_20_gram1299_checked : box27686_20_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1295_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1299_run box27686_20_gram1299_left_eq box27686_20_gram1299_right_eq box27686_20_gram1300_checked box27686_20_gram1301_checked

def box27686_20_gram1295 : Tree 12 := .split 8 0x84a787a381a387a1a34143a7a34143a7 1 7 (-81674856769581) box27686_20_gram1296 box27686_20_gram1299
private theorem box27686_20_gram1295_checked : box27686_20_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1294_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1295_run box27686_20_gram1295_left_eq box27686_20_gram1295_right_eq box27686_20_gram1296_checked box27686_20_gram1299_checked

private def box27686_20_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1294_right.bind (run row27686Orientation.signs 6 0x87a3a341403143a750739753))).map Grid.toRows)
private def box27686_20_gram1302_run0 : Option (Grid 12) := box27686_20_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1302_run0_eq : (box27686_20_gram1294_right.bind (run row27686Orientation.signs 6 0x87a3a341403143a750739753)) = box27686_20_gram1302_run0 := by decide +kernel

private theorem box27686_20_gram1302_run : box27686_20_gram1294_right.bind (run row27686Orientation.signs 6 0x87a3a341403143a750739753) = box27686_20_gram1302_run0 :=
  box27686_20_gram1302_run0_eq

private def box27686_20_gram1302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1302_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1302_left : Option (Grid 12) := box27686_20_gram1302_leftRows.map Grid.ofRows
private theorem box27686_20_gram1302_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1302_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1302_left := by decide +kernel

private def box27686_20_gram1302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1302_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1302_right : Option (Grid 12) := box27686_20_gram1302_rightRows.map Grid.ofRows
private theorem box27686_20_gram1302_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1302_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1302_right := by decide +kernel

private def box27686_20_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1302_left.bind (run row27686Orientation.signs 32 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a35170515371503175a3904363725371a3414031327043a732a7a67575a381a3a27376535371a4517051a34154315031984084a743a787a375a380736372a471a371637153717031))).map Grid.toRows)
private def box27686_20_gram1303_run0 : Option (Grid 12) := box27686_20_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1303_run0_eq : (box27686_20_gram1302_left.bind (run row27686Orientation.signs 32 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a35170515371503175a3904363725371a3414031327043a732a7a67575a381a3a27376535371a4517051a34154315031984084a743a787a375a380736372a471a371637153717031)) = box27686_20_gram1303_run0 := by decide +kernel

private def box27686_20_gram1303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1303_run0.bind (run row27686Orientation.signs 32 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a351705153715031))).map Grid.toRows)
private def box27686_20_gram1303_run32 : Option (Grid 12) := box27686_20_gram1303_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1303_run32_eq : (box27686_20_gram1303_run0.bind (run row27686Orientation.signs 32 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a351705153715031)) = box27686_20_gram1303_run32 := by decide +kernel

private def box27686_20_gram1303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1303_run32.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_20_gram1303_run64 : Option (Grid 12) := box27686_20_gram1303_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1303_run64_eq : (box27686_20_gram1303_run32.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_20_gram1303_run64 := by decide +kernel

private theorem box27686_20_gram1303_run : box27686_20_gram1302_left.bind (run row27686Orientation.signs 65 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a35170515371503175a3904363725371a3414031327043a732a7a67575a381a3a27376535371a4517051a34154315031984084a743a787a375a380736372a471a371637153717031) = box27686_20_gram1303_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a35170515371503175a3904363725371a3414031327043a732a7a67575a381a3a27376535371a4517051a34154315031984084a743a787a375a380736372a471a371637153717031 box27686_20_gram1303_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a351705153715031 box27686_20_gram1303_run32_eq (box27686_20_gram1303_run64_eq))

private def box27686_20_gram1303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1303_run64 0 0 1 10 (173305477418108) false).map Grid.toRows)
private def box27686_20_gram1303_left : Option (Grid 12) := box27686_20_gram1303_leftRows.map Grid.ofRows
private theorem box27686_20_gram1303_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1303_run64 0 0 1 10 (173305477418108) false = box27686_20_gram1303_left := by decide +kernel

private def box27686_20_gram1303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1303_run64 0 0 1 10 (173305477418108) true).map Grid.toRows)
private def box27686_20_gram1303_right : Option (Grid 12) := box27686_20_gram1303_rightRows.map Grid.ofRows
private theorem box27686_20_gram1303_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1303_run64 0 0 1 10 (173305477418108) true = box27686_20_gram1303_right := by decide +kernel

private def box27686_20_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1303_left.bind (run row27686Orientation.signs 32 0x63a996b898b696756375975475a39873954354715371a651a34186217621a9409740954086b943a761a5967587a375a381a390a3987382732173a653954387a154715371a451a34154314031a621762132a0a9409740954043a732a761a587a396a375a390a3a973a27376a2a471a451a351a0515031a621a9409740))).map Grid.toRows)
private def box27686_20_gram1304_run0 : Option (Grid 12) := box27686_20_gram1304_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1304_run0_eq : (box27686_20_gram1303_left.bind (run row27686Orientation.signs 32 0x63a996b898b696756375975475a39873954354715371a651a34186217621a9409740954086b943a761a5967587a375a381a390a3987382732173a653954387a154715371a451a34154314031a621762132a0a9409740954043a732a761a587a396a375a390a3a973a27376a2a471a451a351a0515031a621a9409740)) = box27686_20_gram1304_run0 := by decide +kernel

private def box27686_20_gram1304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1304_run0.bind (run row27686Orientation.signs 30 0x63a996b898b696756375975475a39873954354715371a651a34186217621a9409740954086b943a761a5967587a375a381a390a3987382732173a653))).map Grid.toRows)
private def box27686_20_gram1304_run32 : Option (Grid 12) := box27686_20_gram1304_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1304_run32_eq : (box27686_20_gram1304_run0.bind (run row27686Orientation.signs 30 0x63a996b898b696756375975475a39873954354715371a651a34186217621a9409740954086b943a761a5967587a375a381a390a3987382732173a653)) = box27686_20_gram1304_run32 := by decide +kernel

private theorem box27686_20_gram1304_run : box27686_20_gram1303_left.bind (run row27686Orientation.signs 62 0x63a996b898b696756375975475a39873954354715371a651a34186217621a9409740954086b943a761a5967587a375a381a390a3987382732173a653954387a154715371a451a34154314031a621762132a0a9409740954043a732a761a587a396a375a390a3a973a27376a2a471a451a351a0515031a621a9409740) = box27686_20_gram1304_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63a996b898b696756375975475a39873954354715371a651a34186217621a9409740954086b943a761a5967587a375a381a390a3987382732173a653954387a154715371a451a34154314031a621762132a0a9409740954043a732a761a587a396a375a390a3a973a27376a2a471a451a351a0515031a621a9409740 box27686_20_gram1304_run0_eq (box27686_20_gram1304_run32_eq)

def box27686_20_gram1304 : Tree 12 := .close 62 0x63a996b898b696756375975475a39873954354715371a651a34186217621a9409740954086b943a761a5967587a375a381a390a3987382732173a653954387a154715371a451a34154314031a621762132a0a9409740954043a732a761a587a396a375a390a3a973a27376a2a471a451a351a0515031a621a9409740
private theorem box27686_20_gram1304_checked : box27686_20_gram1304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1303_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1304_run (by decide +kernel)

private def box27686_20_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1303_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1305_run0 : Option (Grid 12) := box27686_20_gram1305_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1305_run0_eq : (box27686_20_gram1303_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1305_run0 := by decide +kernel

private theorem box27686_20_gram1305_run : box27686_20_gram1303_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1305_run0 :=
  box27686_20_gram1305_run0_eq

def box27686_20_gram1305 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1305_checked : box27686_20_gram1305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1303_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1305_run (by decide +kernel)

def box27686_20_gram1303 : Tree 12 := .split 65 0x61a5a27321735371a621327061a570515031a62132a761a575a3a2732173a65363525371a351a051327075a35273537170515031327032a775a3a35170515371503175a3904363725371a3414031327043a732a7a67575a381a3a27376535371a4517051a34154315031984084a743a787a375a380736372a471a371637153717031 1 10 (173305477418108) box27686_20_gram1304 box27686_20_gram1305
private theorem box27686_20_gram1303_checked : box27686_20_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1302_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1303_run box27686_20_gram1303_left_eq box27686_20_gram1303_right_eq box27686_20_gram1304_checked box27686_20_gram1305_checked

private def box27686_20_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1302_right.bind (run row27686Orientation.signs 14 0x637250317653637253714031327043a732a775a3a371637153717031))).map Grid.toRows)
private def box27686_20_gram1306_run0 : Option (Grid 12) := box27686_20_gram1306_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1306_run0_eq : (box27686_20_gram1302_right.bind (run row27686Orientation.signs 14 0x637250317653637253714031327043a732a775a3a371637153717031)) = box27686_20_gram1306_run0 := by decide +kernel

private theorem box27686_20_gram1306_run : box27686_20_gram1302_right.bind (run row27686Orientation.signs 14 0x637250317653637253714031327043a732a775a3a371637153717031) = box27686_20_gram1306_run0 :=
  box27686_20_gram1306_run0_eq

private def box27686_20_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1306_run0 0 0 1 10 (173305477418108) false).map Grid.toRows)
private def box27686_20_gram1306_left : Option (Grid 12) := box27686_20_gram1306_leftRows.map Grid.ofRows
private theorem box27686_20_gram1306_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1306_run0 0 0 1 10 (173305477418108) false = box27686_20_gram1306_left := by decide +kernel

private def box27686_20_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1306_run0 0 0 1 10 (173305477418108) true).map Grid.toRows)
private def box27686_20_gram1306_right : Option (Grid 12) := box27686_20_gram1306_rightRows.map Grid.ofRows
private theorem box27686_20_gram1306_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1306_run0 0 0 1 10 (173305477418108) true = box27686_20_gram1306_right := by decide +kernel

private def box27686_20_gram1307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1306_left.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a940213043a732a721a761a597a396a392a381a390a3a273a65363525371a341403132a0a94043a7a675a273527375a180a1a471a051))).map Grid.toRows)
private def box27686_20_gram1307_run0 : Option (Grid 12) := box27686_20_gram1307_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1307_run0_eq : (box27686_20_gram1306_left.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a940213043a732a721a761a597a396a392a381a390a3a273a65363525371a341403132a0a94043a7a675a273527375a180a1a471a051)) = box27686_20_gram1307_run0 := by decide +kernel

private def box27686_20_gram1307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1307_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a341))).map Grid.toRows)
private def box27686_20_gram1307_run32 : Option (Grid 12) := box27686_20_gram1307_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1307_run32_eq : (box27686_20_gram1307_run0.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a341)) = box27686_20_gram1307_run32 := by decide +kernel

private def box27686_20_gram1307_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1307_run32.bind (run row27686Orientation.signs 22 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b9))).map Grid.toRows)
private def box27686_20_gram1307_run64 : Option (Grid 12) := box27686_20_gram1307_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1307_run64_eq : (box27686_20_gram1307_run32.bind (run row27686Orientation.signs 22 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b9)) = box27686_20_gram1307_run64 := by decide +kernel

private theorem box27686_20_gram1307_run : box27686_20_gram1306_left.bind (run row27686Orientation.signs 86 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a940213043a732a721a761a597a396a392a381a390a3a273a65363525371a341403132a0a94043a7a675a273527375a180a1a471a051) = box27686_20_gram1307_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a940213043a732a721a761a597a396a392a381a390a3a273a65363525371a341403132a0a94043a7a675a273527375a180a1a471a051 box27686_20_gram1307_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a341 box27686_20_gram1307_run32_eq (box27686_20_gram1307_run64_eq))

def box27686_20_gram1307 : Tree 12 := .close 86 0x409884a798b68732967182618621762186b996b898b661a5827321739671a651a6218621762132a0984086b921a79675617597a390a3a2738273217396719571762132a0a94098409740914084a732a721a761a597a387a381a390a380a3a27321739143769287a1a051a34150314031a62192a032a0a940213043a732a721a761a597a396a392a381a390a3a273a65363525371a341403132a0a94043a7a675a273527375a180a1a471a051
private theorem box27686_20_gram1307_checked : box27686_20_gram1307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1306_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1307_run (by decide +kernel)

private def box27686_20_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1306_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1308_run0 : Option (Grid 12) := box27686_20_gram1308_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1308_run0_eq : (box27686_20_gram1306_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1308_run0 := by decide +kernel

private theorem box27686_20_gram1308_run : box27686_20_gram1306_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1308_run0 :=
  box27686_20_gram1308_run0_eq

def box27686_20_gram1308 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1308_checked : box27686_20_gram1308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1306_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1308_run (by decide +kernel)

def box27686_20_gram1306 : Tree 12 := .split 14 0x637250317653637253714031327043a732a775a3a371637153717031 1 10 (173305477418108) box27686_20_gram1307 box27686_20_gram1308
private theorem box27686_20_gram1306_checked : box27686_20_gram1306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1302_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1306_run box27686_20_gram1306_left_eq box27686_20_gram1306_right_eq box27686_20_gram1307_checked box27686_20_gram1308_checked

def box27686_20_gram1302 : Tree 12 := .split 6 0x87a3a341403143a750739753 1 7 (-81674856769581) box27686_20_gram1303 box27686_20_gram1306
private theorem box27686_20_gram1302_checked : box27686_20_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1294_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1302_run box27686_20_gram1302_left_eq box27686_20_gram1302_right_eq box27686_20_gram1303_checked box27686_20_gram1306_checked

def box27686_20_gram1294 : Tree 12 := .split 6 0x923095413270a47154717031 3 7 (53227133008841) box27686_20_gram1295 box27686_20_gram1302
private theorem box27686_20_gram1294_checked : box27686_20_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1288_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1294_run box27686_20_gram1294_left_eq box27686_20_gram1294_right_eq box27686_20_gram1295_checked box27686_20_gram1302_checked

def box27686_20_gram1288 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram1289 box27686_20_gram1294
private theorem box27686_20_gram1288_checked : box27686_20_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1287_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1288_run box27686_20_gram1288_left_eq box27686_20_gram1288_right_eq box27686_20_gram1289_checked box27686_20_gram1294_checked

private def box27686_20_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1287_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram1309_run0 : Option (Grid 12) := box27686_20_gram1309_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1309_run0_eq : (box27686_20_gram1287_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram1309_run0 := by decide +kernel

private theorem box27686_20_gram1309_run : box27686_20_gram1287_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram1309_run0 :=
  box27686_20_gram1309_run0_eq

def box27686_20_gram1309 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram1309_checked : box27686_20_gram1309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1287_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1309_run (by decide +kernel)

def box27686_20_gram1287 : Tree 12 := .split 1 0x75a3 1 10 (184759304999174) box27686_20_gram1288 box27686_20_gram1309
theorem box27686_20_gram1287_checked : box27686_20_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1267_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1287_run box27686_20_gram1287_left_eq box27686_20_gram1287_right_eq box27686_20_gram1288_checked box27686_20_gram1309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
