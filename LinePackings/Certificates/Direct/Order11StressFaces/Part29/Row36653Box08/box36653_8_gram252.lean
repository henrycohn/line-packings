module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_8_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram251_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram252_run0 : Option (Grid 11) := box36653_8_gram252_run0Rows.map Grid.ofRows
private theorem box36653_8_gram252_run0_eq : (box36653_8_gram251_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram252_run0 := by decide +kernel

private theorem box36653_8_gram252_run : box36653_8_gram251_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram252_run0 :=
  box36653_8_gram252_run0_eq

private def box36653_8_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram252_run0 0 0 0 8 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram252_left : Option (Grid 11) := box36653_8_gram252_leftRows.map Grid.ofRows
private theorem box36653_8_gram252_left_eq : splitChild? row36653Orientation.signs box36653_8_gram252_run0 0 0 0 8 (46612339976207) false = box36653_8_gram252_left := by decide +kernel

private def box36653_8_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram252_run0 0 0 0 8 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram252_right : Option (Grid 11) := box36653_8_gram252_rightRows.map Grid.ofRows
private theorem box36653_8_gram252_right_eq : splitChild? row36653Orientation.signs box36653_8_gram252_run0 0 0 0 8 (46612339976207) true = box36653_8_gram252_right := by decide +kernel

private def box36653_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram252_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram253_run0 : Option (Grid 11) := box36653_8_gram253_run0Rows.map Grid.ofRows
private theorem box36653_8_gram253_run0_eq : (box36653_8_gram252_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram253_run0 := by decide +kernel

private theorem box36653_8_gram253_run : box36653_8_gram252_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_8_gram253_run0 :=
  box36653_8_gram253_run0_eq

private def box36653_8_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram253_run0 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram253_left : Option (Grid 11) := box36653_8_gram253_leftRows.map Grid.ofRows
private theorem box36653_8_gram253_left_eq : splitChild? row36653Orientation.signs box36653_8_gram253_run0 0 0 5 8 (-46612339976207) false = box36653_8_gram253_left := by decide +kernel

private def box36653_8_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram253_run0 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram253_right : Option (Grid 11) := box36653_8_gram253_rightRows.map Grid.ofRows
private theorem box36653_8_gram253_right_eq : splitChild? row36653Orientation.signs box36653_8_gram253_run0 0 0 5 8 (-46612339976207) true = box36653_8_gram253_right := by decide +kernel

private def box36653_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram253_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_8_gram254_run0 : Option (Grid 11) := box36653_8_gram254_run0Rows.map Grid.ofRows
private theorem box36653_8_gram254_run0_eq : (box36653_8_gram253_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_8_gram254_run0 := by decide +kernel

private theorem box36653_8_gram254_run : box36653_8_gram253_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_8_gram254_run0 :=
  box36653_8_gram254_run0_eq

private def box36653_8_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram254_run0 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram254_left : Option (Grid 11) := box36653_8_gram254_leftRows.map Grid.ofRows
private theorem box36653_8_gram254_left_eq : splitChild? row36653Orientation.signs box36653_8_gram254_run0 0 0 0 5 (122349429750258) false = box36653_8_gram254_left := by decide +kernel

private def box36653_8_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram254_run0 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram254_right : Option (Grid 11) := box36653_8_gram254_rightRows.map Grid.ofRows
private theorem box36653_8_gram254_right_eq : splitChild? row36653Orientation.signs box36653_8_gram254_run0 0 0 0 5 (122349429750258) true = box36653_8_gram254_right := by decide +kernel

private def box36653_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram254_left.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210a0856085658240813180825081502150))).map Grid.toRows)
private def box36653_8_gram255_run0 : Option (Grid 11) := box36653_8_gram255_run0Rows.map Grid.ofRows
private theorem box36653_8_gram255_run0_eq : (box36653_8_gram254_left.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210a0856085658240813180825081502150)) = box36653_8_gram255_run0 := by decide +kernel

private def box36653_8_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram255_run0.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210))).map Grid.toRows)
private def box36653_8_gram255_run8 : Option (Grid 11) := box36653_8_gram255_run8Rows.map Grid.ofRows
private theorem box36653_8_gram255_run8_eq : (box36653_8_gram255_run0.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210)) = box36653_8_gram255_run8 := by decide +kernel

private def box36653_8_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram255_run8.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a6854051))).map Grid.toRows)
private def box36653_8_gram255_run16 : Option (Grid 11) := box36653_8_gram255_run16Rows.map Grid.ofRows
private theorem box36653_8_gram255_run16_eq : (box36653_8_gram255_run8.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a6854051)) = box36653_8_gram255_run16 := by decide +kernel

private def box36653_8_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram255_run16.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8))).map Grid.toRows)
private def box36653_8_gram255_run24 : Option (Grid 11) := box36653_8_gram255_run24Rows.map Grid.ofRows
private theorem box36653_8_gram255_run24_eq : (box36653_8_gram255_run16.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8)) = box36653_8_gram255_run24 := by decide +kernel

private def box36653_8_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram255_run24.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165))).map Grid.toRows)
private def box36653_8_gram255_run32 : Option (Grid 11) := box36653_8_gram255_run32Rows.map Grid.ofRows
private theorem box36653_8_gram255_run32_eq : (box36653_8_gram255_run24.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165)) = box36653_8_gram255_run32 := by decide +kernel

private def box36653_8_gram255_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram255_run32.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032))).map Grid.toRows)
private def box36653_8_gram255_run40 : Option (Grid 11) := box36653_8_gram255_run40Rows.map Grid.ofRows
private theorem box36653_8_gram255_run40_eq : (box36653_8_gram255_run32.bind (run row36653Orientation.signs 8 0x6021216021306120316561a46084a65365326032)) = box36653_8_gram255_run40 := by decide +kernel

private def box36653_8_gram255_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram255_run40.bind (run row36653Orientation.signs 2 0x60212160))).map Grid.toRows)
private def box36653_8_gram255_run48 : Option (Grid 11) := box36653_8_gram255_run48Rows.map Grid.ofRows
private theorem box36653_8_gram255_run48_eq : (box36653_8_gram255_run40.bind (run row36653Orientation.signs 2 0x60212160)) = box36653_8_gram255_run48 := by decide +kernel

private theorem box36653_8_gram255_run : box36653_8_gram254_left.bind (run row36653Orientation.signs 50 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210a0856085658240813180825081502150) = box36653_8_gram255_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210a0856085658240813180825081502150 box36653_8_gram255_run0_eq (run_from_eq row36653Orientation.signs 8 34 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210 box36653_8_gram255_run8_eq (run_from_eq row36653Orientation.signs 8 26 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a6854051 box36653_8_gram255_run16_eq (run_from_eq row36653Orientation.signs 8 18 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8 box36653_8_gram255_run24_eq (run_from_eq row36653Orientation.signs 8 10 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165 box36653_8_gram255_run32_eq (run_from_eq row36653Orientation.signs 8 2 0x6021216021306120316561a46084a65365326032 box36653_8_gram255_run40_eq (box36653_8_gram255_run48_eq))))))

def box36653_8_gram255 : Tree 11 := .close 50 0x6021216021306120316561a46084a65365326032405164805480645053203210a685a165618465324051a68054806450315053a8a685a36565324051548053a8a68540515480a380a18065205320612031203210a0856085658240813180825081502150
private theorem box36653_8_gram255_checked : box36653_8_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram254_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram255_run (by decide +kernel)

private def box36653_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram254_right.bind (run row36653Orientation.signs 8 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a18065203210a085608565824081318082508150))).map Grid.toRows)
private def box36653_8_gram256_run0 : Option (Grid 11) := box36653_8_gram256_run0Rows.map Grid.ofRows
private theorem box36653_8_gram256_run0_eq : (box36653_8_gram254_right.bind (run row36653Orientation.signs 8 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a18065203210a085608565824081318082508150)) = box36653_8_gram256_run0 := by decide +kernel

private def box36653_8_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram256_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a1806520))).map Grid.toRows)
private def box36653_8_gram256_run8 : Option (Grid 11) := box36653_8_gram256_run8Rows.map Grid.ofRows
private theorem box36653_8_gram256_run8_eq : (box36653_8_gram256_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a1806520)) = box36653_8_gram256_run8 := by decide +kernel

private def box36653_8_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram256_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542042866084425140515480645040515480))).map Grid.toRows)
private def box36653_8_gram256_run16 : Option (Grid 11) := box36653_8_gram256_run16Rows.map Grid.ofRows
private theorem box36653_8_gram256_run16_eq : (box36653_8_gram256_run8.bind (run row36653Orientation.signs 8 0x542054104286408660844051648064506520542042866084425140515480645040515480)) = box36653_8_gram256_run16 := by decide +kernel

private def box36653_8_gram256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram256_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480645065205420))).map Grid.toRows)
private def box36653_8_gram256_run24 : Option (Grid 11) := box36653_8_gram256_run24Rows.map Grid.ofRows
private theorem box36653_8_gram256_run24_eq : (box36653_8_gram256_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608440516480645065205420)) = box36653_8_gram256_run24 := by decide +kernel

private def box36653_8_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram256_run24.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_8_gram256_run32 : Option (Grid 11) := box36653_8_gram256_run32Rows.map Grid.ofRows
private theorem box36653_8_gram256_run32_eq : (box36653_8_gram256_run24.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_8_gram256_run32 := by decide +kernel

private theorem box36653_8_gram256_run : box36653_8_gram254_right.bind (run row36653Orientation.signs 34 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a18065203210a085608565824081318082508150) = box36653_8_gram256_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a18065203210a085608565824081318082508150 box36653_8_gram256_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a1806520 box36653_8_gram256_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x542054104286408660844051648064506520542042866084425140515480645040515480 box36653_8_gram256_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5420541042864086608440516480645065205420 box36653_8_gram256_run24_eq (box36653_8_gram256_run32_eq))))

def box36653_8_gram256 : Tree 11 := .close 34 0x54205410428640866084405164806450652054204286608442514051548064504051548065206085603254a140515480a18065203210a085608565824081318082508150
private theorem box36653_8_gram256_checked : box36653_8_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram254_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram256_run (by decide +kernel)

def box36653_8_gram254 : Tree 11 := .split 3 0xa052a2858250 0 5 (122349429750258) box36653_8_gram255 box36653_8_gram256
private theorem box36653_8_gram254_checked : box36653_8_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram253_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram254_run box36653_8_gram254_left_eq box36653_8_gram254_right_eq box36653_8_gram255_checked box36653_8_gram256_checked

private def box36653_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram253_right.bind (run row36653Orientation.signs 8 0x60846052405164805480654064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150))).map Grid.toRows)
private def box36653_8_gram257_run0 : Option (Grid 11) := box36653_8_gram257_run0Rows.map Grid.ofRows
private theorem box36653_8_gram257_run0_eq : (box36653_8_gram253_right.bind (run row36653Orientation.signs 8 0x60846052405164805480654064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150)) = box36653_8_gram257_run0 := by decide +kernel

private def box36653_8_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram257_run0.bind (run row36653Orientation.signs 8 0x60846052405164805480654064204286608454a1425140515480645065206085a154603240515480))).map Grid.toRows)
private def box36653_8_gram257_run8 : Option (Grid 11) := box36653_8_gram257_run8Rows.map Grid.ofRows
private theorem box36653_8_gram257_run8_eq : (box36653_8_gram257_run0.bind (run row36653Orientation.signs 8 0x60846052405164805480654064204286608454a1425140515480645065206085a154603240515480)) = box36653_8_gram257_run8 := by decide +kernel

private def box36653_8_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram257_run8.bind (run row36653Orientation.signs 8 0x60846052405164805480654064204286608454a142514051))).map Grid.toRows)
private def box36653_8_gram257_run16 : Option (Grid 11) := box36653_8_gram257_run16Rows.map Grid.ofRows
private theorem box36653_8_gram257_run16_eq : (box36653_8_gram257_run8.bind (run row36653Orientation.signs 8 0x60846052405164805480654064204286608454a142514051)) = box36653_8_gram257_run16 := by decide +kernel

private def box36653_8_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram257_run16.bind (run row36653Orientation.signs 4 0x6084605240516480))).map Grid.toRows)
private def box36653_8_gram257_run24 : Option (Grid 11) := box36653_8_gram257_run24Rows.map Grid.ofRows
private theorem box36653_8_gram257_run24_eq : (box36653_8_gram257_run16.bind (run row36653Orientation.signs 4 0x6084605240516480)) = box36653_8_gram257_run24 := by decide +kernel

private theorem box36653_8_gram257_run : box36653_8_gram253_right.bind (run row36653Orientation.signs 28 0x60846052405164805480654064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150) = box36653_8_gram257_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x60846052405164805480654064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150 box36653_8_gram257_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x60846052405164805480654064204286608454a1425140515480645065206085a154603240515480 box36653_8_gram257_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x60846052405164805480654064204286608454a142514051 box36653_8_gram257_run16_eq (box36653_8_gram257_run24_eq)))

def box36653_8_gram257 : Tree 11 := .close 28 0x60846052405164805480654064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150
private theorem box36653_8_gram257_checked : box36653_8_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram253_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram257_run (by decide +kernel)

def box36653_8_gram253 : Tree 11 := .split 1 0xa083 5 8 (-46612339976207) box36653_8_gram254 box36653_8_gram257
private theorem box36653_8_gram253_checked : box36653_8_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram252_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram253_run box36653_8_gram253_left_eq box36653_8_gram253_right_eq box36653_8_gram254_checked box36653_8_gram257_checked

private theorem box36653_8_gram258_run : box36653_8_gram252_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram252_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram252_right

private def box36653_8_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram252_right 0 0 5 8 (-46612339976207) false).map Grid.toRows)
private def box36653_8_gram258_left : Option (Grid 11) := box36653_8_gram258_leftRows.map Grid.ofRows
private theorem box36653_8_gram258_left_eq : splitChild? row36653Orientation.signs box36653_8_gram252_right 0 0 5 8 (-46612339976207) false = box36653_8_gram258_left := by decide +kernel

private def box36653_8_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram252_right 0 0 5 8 (-46612339976207) true).map Grid.toRows)
private def box36653_8_gram258_right : Option (Grid 11) := box36653_8_gram258_rightRows.map Grid.ofRows
private theorem box36653_8_gram258_right_eq : splitChild? row36653Orientation.signs box36653_8_gram252_right 0 0 5 8 (-46612339976207) true = box36653_8_gram258_right := by decide +kernel

private theorem box36653_8_gram259_run : box36653_8_gram258_left.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram258_left :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram258_left

private def box36653_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram258_left 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram259_left : Option (Grid 11) := box36653_8_gram259_leftRows.map Grid.ofRows
private theorem box36653_8_gram259_left_eq : splitChild? row36653Orientation.signs box36653_8_gram258_left 0 0 0 5 (122349429750258) false = box36653_8_gram259_left := by decide +kernel

private def box36653_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram258_left 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram259_right : Option (Grid 11) := box36653_8_gram259_rightRows.map Grid.ofRows
private theorem box36653_8_gram259_right_eq : splitChild? row36653Orientation.signs box36653_8_gram258_left 0 0 0 5 (122349429750258) true = box36653_8_gram259_right := by decide +kernel

private def box36653_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram259_left.bind (run row36653Orientation.signs 5 0x53103120318081502150))).map Grid.toRows)
private def box36653_8_gram260_run0 : Option (Grid 11) := box36653_8_gram260_run0Rows.map Grid.ofRows
private theorem box36653_8_gram260_run0_eq : (box36653_8_gram259_left.bind (run row36653Orientation.signs 5 0x53103120318081502150)) = box36653_8_gram260_run0 := by decide +kernel

private theorem box36653_8_gram260_run : box36653_8_gram259_left.bind (run row36653Orientation.signs 5 0x53103120318081502150) = box36653_8_gram260_run0 :=
  box36653_8_gram260_run0_eq

private def box36653_8_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram260_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram260_left : Option (Grid 11) := box36653_8_gram260_leftRows.map Grid.ofRows
private theorem box36653_8_gram260_left_eq : splitChild? row36653Orientation.signs box36653_8_gram260_run0 0 0 0 8 (71858036567557) false = box36653_8_gram260_left := by decide +kernel

private def box36653_8_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram260_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram260_right : Option (Grid 11) := box36653_8_gram260_rightRows.map Grid.ofRows
private theorem box36653_8_gram260_right_eq : splitChild? row36653Orientation.signs box36653_8_gram260_run0 0 0 0 8 (71858036567557) true = box36653_8_gram260_right := by decide +kernel

private def box36653_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram260_left.bind (run row36653Orientation.signs 8 0xa08585a3a083a380a34053a8a3844380a085a0524051548053805310a285a0834081318082508150))).map Grid.toRows)
private def box36653_8_gram261_run0 : Option (Grid 11) := box36653_8_gram261_run0Rows.map Grid.ofRows
private theorem box36653_8_gram261_run0_eq : (box36653_8_gram260_left.bind (run row36653Orientation.signs 8 0xa08585a3a083a380a34053a8a3844380a085a0524051548053805310a285a0834081318082508150)) = box36653_8_gram261_run0 := by decide +kernel

private def box36653_8_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram261_run0.bind (run row36653Orientation.signs 8 0xa08585a3a083a380a34053a8a3844380a085a05240515480))).map Grid.toRows)
private def box36653_8_gram261_run8 : Option (Grid 11) := box36653_8_gram261_run8Rows.map Grid.ofRows
private theorem box36653_8_gram261_run8_eq : (box36653_8_gram261_run0.bind (run row36653Orientation.signs 8 0xa08585a3a083a380a34053a8a3844380a085a05240515480)) = box36653_8_gram261_run8 := by decide +kernel

private def box36653_8_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram261_run8.bind (run row36653Orientation.signs 4 0xa08585a3a083a380))).map Grid.toRows)
private def box36653_8_gram261_run16 : Option (Grid 11) := box36653_8_gram261_run16Rows.map Grid.ofRows
private theorem box36653_8_gram261_run16_eq : (box36653_8_gram261_run8.bind (run row36653Orientation.signs 4 0xa08585a3a083a380)) = box36653_8_gram261_run16 := by decide +kernel

private theorem box36653_8_gram261_run : box36653_8_gram260_left.bind (run row36653Orientation.signs 20 0xa08585a3a083a380a34053a8a3844380a085a0524051548053805310a285a0834081318082508150) = box36653_8_gram261_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa08585a3a083a380a34053a8a3844380a085a0524051548053805310a285a0834081318082508150 box36653_8_gram261_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa08585a3a083a380a34053a8a3844380a085a05240515480 box36653_8_gram261_run8_eq (box36653_8_gram261_run16_eq))

def box36653_8_gram261 : Tree 11 := .close 20 0xa08585a3a083a380a34053a8a3844380a085a0524051548053805310a285a0834081318082508150
private theorem box36653_8_gram261_checked : box36653_8_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram260_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram261_run (by decide +kernel)

private def box36653_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram260_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_8_gram262_run0 : Option (Grid 11) := box36653_8_gram262_run0Rows.map Grid.ofRows
private theorem box36653_8_gram262_run0_eq : (box36653_8_gram260_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_8_gram262_run0 := by decide +kernel

private theorem box36653_8_gram262_run : box36653_8_gram260_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_8_gram262_run0 :=
  box36653_8_gram262_run0_eq

private def box36653_8_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram262_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram262_left : Option (Grid 11) := box36653_8_gram262_leftRows.map Grid.ofRows
private theorem box36653_8_gram262_left_eq : splitChild? row36653Orientation.signs box36653_8_gram262_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram262_left := by decide +kernel

private def box36653_8_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram262_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram262_right : Option (Grid 11) := box36653_8_gram262_rightRows.map Grid.ofRows
private theorem box36653_8_gram262_right_eq : splitChild? row36653Orientation.signs box36653_8_gram262_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram262_right := by decide +kernel

private def box36653_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram262_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380))).map Grid.toRows)
private def box36653_8_gram263_run0 : Option (Grid 11) := box36653_8_gram263_run0Rows.map Grid.ofRows
private theorem box36653_8_gram263_run0_eq : (box36653_8_gram262_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380)) = box36653_8_gram263_run0 := by decide +kernel

private theorem box36653_8_gram263_run : box36653_8_gram262_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380) = box36653_8_gram263_run0 :=
  box36653_8_gram263_run0_eq

def box36653_8_gram263 : Tree 11 := .close 4 0xa083a350a0855380
private theorem box36653_8_gram263_checked : box36653_8_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram262_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram263_run (by decide +kernel)

private def box36653_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram262_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_8_gram264_run0 : Option (Grid 11) := box36653_8_gram264_run0Rows.map Grid.ofRows
private theorem box36653_8_gram264_run0_eq : (box36653_8_gram262_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_8_gram264_run0 := by decide +kernel

private theorem box36653_8_gram264_run : box36653_8_gram262_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_8_gram264_run0 :=
  box36653_8_gram264_run0_eq

def box36653_8_gram264 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_8_gram264_checked : box36653_8_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram264_run (by decide +kernel)

def box36653_8_gram262 : Tree 11 := .split 3 0xa052a2858250 5 8 (-71858036567558) box36653_8_gram263 box36653_8_gram264
private theorem box36653_8_gram262_checked : box36653_8_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram260_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram262_run box36653_8_gram262_left_eq box36653_8_gram262_right_eq box36653_8_gram263_checked box36653_8_gram264_checked

def box36653_8_gram260 : Tree 11 := .split 5 0x53103120318081502150 0 8 (71858036567557) box36653_8_gram261 box36653_8_gram262
private theorem box36653_8_gram260_checked : box36653_8_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram259_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram260_run box36653_8_gram260_left_eq box36653_8_gram260_right_eq box36653_8_gram261_checked box36653_8_gram262_checked

private def box36653_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram259_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_8_gram265_run0 : Option (Grid 11) := box36653_8_gram265_run0Rows.map Grid.ofRows
private theorem box36653_8_gram265_run0_eq : (box36653_8_gram259_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_8_gram265_run0 := by decide +kernel

private theorem box36653_8_gram265_run : box36653_8_gram259_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_8_gram265_run0 :=
  box36653_8_gram265_run0_eq

private def box36653_8_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram265_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram265_left : Option (Grid 11) := box36653_8_gram265_leftRows.map Grid.ofRows
private theorem box36653_8_gram265_left_eq : splitChild? row36653Orientation.signs box36653_8_gram265_run0 0 0 0 8 (71858036567557) false = box36653_8_gram265_left := by decide +kernel

private def box36653_8_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram265_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram265_right : Option (Grid 11) := box36653_8_gram265_rightRows.map Grid.ofRows
private theorem box36653_8_gram265_right_eq : splitChild? row36653Orientation.signs box36653_8_gram265_run0 0 0 0 8 (71858036567557) true = box36653_8_gram265_right := by decide +kernel

private def box36653_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram265_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285a083405154808250))).map Grid.toRows)
private def box36653_8_gram266_run0 : Option (Grid 11) := box36653_8_gram266_run0Rows.map Grid.ofRows
private theorem box36653_8_gram266_run0_eq : (box36653_8_gram265_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285a083405154808250)) = box36653_8_gram266_run0 := by decide +kernel

private def box36653_8_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram266_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_8_gram266_run8 : Option (Grid 11) := box36653_8_gram266_run8Rows.map Grid.ofRows
private theorem box36653_8_gram266_run8_eq : (box36653_8_gram266_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_8_gram266_run8 := by decide +kernel

private theorem box36653_8_gram266_run : box36653_8_gram265_left.bind (run row36653Orientation.signs 11 0x80a5a083a340a085a0524380a285a083405154808250) = box36653_8_gram266_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a085a0524380a285a083405154808250 box36653_8_gram266_run0_eq (box36653_8_gram266_run8_eq)

def box36653_8_gram266 : Tree 11 := .close 11 0x80a5a083a340a085a0524380a285a083405154808250
private theorem box36653_8_gram266_checked : box36653_8_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram265_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram266_run (by decide +kernel)

private def box36653_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram265_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_8_gram267_run0 : Option (Grid 11) := box36653_8_gram267_run0Rows.map Grid.ofRows
private theorem box36653_8_gram267_run0_eq : (box36653_8_gram265_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_8_gram267_run0 := by decide +kernel

private theorem box36653_8_gram267_run : box36653_8_gram265_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_8_gram267_run0 :=
  box36653_8_gram267_run0_eq

private def box36653_8_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram267_run0 0 0 5 8 (-71858036567558) false).map Grid.toRows)
private def box36653_8_gram267_left : Option (Grid 11) := box36653_8_gram267_leftRows.map Grid.ofRows
private theorem box36653_8_gram267_left_eq : splitChild? row36653Orientation.signs box36653_8_gram267_run0 0 0 5 8 (-71858036567558) false = box36653_8_gram267_left := by decide +kernel

private def box36653_8_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram267_run0 0 0 5 8 (-71858036567558) true).map Grid.toRows)
private def box36653_8_gram267_right : Option (Grid 11) := box36653_8_gram267_rightRows.map Grid.ofRows
private theorem box36653_8_gram267_right_eq : splitChild? row36653Orientation.signs box36653_8_gram267_run0 0 0 5 8 (-71858036567558) true = box36653_8_gram267_right := by decide +kernel

private def box36653_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram267_left.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_8_gram268_run0 : Option (Grid 11) := box36653_8_gram268_run0Rows.map Grid.ofRows
private theorem box36653_8_gram268_run0_eq : (box36653_8_gram267_left.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a083a350a085a052a28553808250)) = box36653_8_gram268_run0 := by decide +kernel

private def box36653_8_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram268_run0.bind (run row36653Orientation.signs 6 0x31a0a380a1803180815050a8))).map Grid.toRows)
private def box36653_8_gram268_run8 : Option (Grid 11) := box36653_8_gram268_run8Rows.map Grid.ofRows
private theorem box36653_8_gram268_run8_eq : (box36653_8_gram268_run0.bind (run row36653Orientation.signs 6 0x31a0a380a1803180815050a8)) = box36653_8_gram268_run8 := by decide +kernel

private theorem box36653_8_gram268_run : box36653_8_gram267_left.bind (run row36653Orientation.signs 14 0x31a0a380a1803180815050a880a5a083a350a085a052a28553808250) = box36653_8_gram268_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x31a0a380a1803180815050a880a5a083a350a085a052a28553808250 box36653_8_gram268_run0_eq (box36653_8_gram268_run8_eq)

def box36653_8_gram268 : Tree 11 := .close 14 0x31a0a380a1803180815050a880a5a083a350a085a052a28553808250
private theorem box36653_8_gram268_checked : box36653_8_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram267_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram268_run (by decide +kernel)

private def box36653_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram267_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380))).map Grid.toRows)
private def box36653_8_gram269_run0 : Option (Grid 11) := box36653_8_gram269_run0Rows.map Grid.ofRows
private theorem box36653_8_gram269_run0_eq : (box36653_8_gram267_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380)) = box36653_8_gram269_run0 := by decide +kernel

private theorem box36653_8_gram269_run : box36653_8_gram267_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380) = box36653_8_gram269_run0 :=
  box36653_8_gram269_run0_eq

def box36653_8_gram269 : Tree 11 := .close 7 0x853053a8a3844380405154805380
private theorem box36653_8_gram269_checked : box36653_8_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram267_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram269_run (by decide +kernel)

def box36653_8_gram267 : Tree 11 := .split 3 0x531031808150 5 8 (-71858036567558) box36653_8_gram268 box36653_8_gram269
private theorem box36653_8_gram267_checked : box36653_8_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram265_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram267_run box36653_8_gram267_left_eq box36653_8_gram267_right_eq box36653_8_gram268_checked box36653_8_gram269_checked

def box36653_8_gram265 : Tree 11 := .split 1 0x4051 0 8 (71858036567557) box36653_8_gram266 box36653_8_gram267
private theorem box36653_8_gram265_checked : box36653_8_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram259_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram265_run box36653_8_gram265_left_eq box36653_8_gram265_right_eq box36653_8_gram266_checked box36653_8_gram267_checked

def box36653_8_gram259 : Tree 11 := .split 0 0x0 0 5 (122349429750258) box36653_8_gram260 box36653_8_gram265
private theorem box36653_8_gram259_checked : box36653_8_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram258_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram259_run box36653_8_gram259_left_eq box36653_8_gram259_right_eq box36653_8_gram260_checked box36653_8_gram265_checked

private theorem box36653_8_gram270_run : box36653_8_gram258_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram258_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram258_right

private def box36653_8_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram258_right 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram270_left : Option (Grid 11) := box36653_8_gram270_leftRows.map Grid.ofRows
private theorem box36653_8_gram270_left_eq : splitChild? row36653Orientation.signs box36653_8_gram258_right 0 0 0 5 (122349429750258) false = box36653_8_gram270_left := by decide +kernel

private def box36653_8_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram258_right 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram270_right : Option (Grid 11) := box36653_8_gram270_rightRows.map Grid.ofRows
private theorem box36653_8_gram270_right_eq : splitChild? row36653Orientation.signs box36653_8_gram258_right 0 0 0 5 (122349429750258) true = box36653_8_gram270_right := by decide +kernel

private def box36653_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram270_left.bind (run row36653Orientation.signs 8 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a0524051548043803210a285405154803180825081502150))).map Grid.toRows)
private def box36653_8_gram271_run0 : Option (Grid 11) := box36653_8_gram271_run0Rows.map Grid.ofRows
private theorem box36653_8_gram271_run0_eq : (box36653_8_gram270_left.bind (run row36653Orientation.signs 8 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a0524051548043803210a285405154803180825081502150)) = box36653_8_gram271_run0 := by decide +kernel

private def box36653_8_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram271_run0.bind (run row36653Orientation.signs 8 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a052405154804380))).map Grid.toRows)
private def box36653_8_gram271_run8 : Option (Grid 11) := box36653_8_gram271_run8Rows.map Grid.ofRows
private theorem box36653_8_gram271_run8_eq : (box36653_8_gram271_run0.bind (run row36653Orientation.signs 8 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a052405154804380)) = box36653_8_gram271_run8 := by decide +kernel

private def box36653_8_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram271_run8.bind (run row36653Orientation.signs 8 0x63424251438032405420426354a14251405164a054a0a083))).map Grid.toRows)
private def box36653_8_gram271_run16 : Option (Grid 11) := box36653_8_gram271_run16Rows.map Grid.ofRows
private theorem box36653_8_gram271_run16_eq : (box36653_8_gram271_run8.bind (run row36653Orientation.signs 8 0x63424251438032405420426354a14251405164a054a0a083)) = box36653_8_gram271_run16 := by decide +kernel

private def box36653_8_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram271_run16.bind (run row36653Orientation.signs 4 0x6342425143803240))).map Grid.toRows)
private def box36653_8_gram271_run24 : Option (Grid 11) := box36653_8_gram271_run24Rows.map Grid.ofRows
private theorem box36653_8_gram271_run24_eq : (box36653_8_gram271_run16.bind (run row36653Orientation.signs 4 0x6342425143803240)) = box36653_8_gram271_run24 := by decide +kernel

private theorem box36653_8_gram271_run : box36653_8_gram270_left.bind (run row36653Orientation.signs 28 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a0524051548043803210a285405154803180825081502150) = box36653_8_gram271_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a0524051548043803210a285405154803180825081502150 box36653_8_gram271_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a052405154804380 box36653_8_gram271_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x63424251438032405420426354a14251405164a054a0a083 box36653_8_gram271_run16_eq (box36653_8_gram271_run24_eq)))

def box36653_8_gram271 : Tree 11 := .close 28 0x63424251438032405420426354a14251405164a054a0a0834380a340a083a152a0524051548043803210a285405154803180825081502150
private theorem box36653_8_gram271_checked : box36653_8_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram270_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram271_run (by decide +kernel)

private def box36653_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram270_right.bind (run row36653Orientation.signs 8 0x504254a1405154204263a15264324380324042866483405154804380425140515480a2854081825081502150))).map Grid.toRows)
private def box36653_8_gram272_run0 : Option (Grid 11) := box36653_8_gram272_run0Rows.map Grid.ofRows
private theorem box36653_8_gram272_run0_eq : (box36653_8_gram270_right.bind (run row36653Orientation.signs 8 0x504254a1405154204263a15264324380324042866483405154804380425140515480a2854081825081502150)) = box36653_8_gram272_run0 := by decide +kernel

private def box36653_8_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram272_run0.bind (run row36653Orientation.signs 8 0x504254a1405154204263a15264324380324042866483405154804380))).map Grid.toRows)
private def box36653_8_gram272_run8 : Option (Grid 11) := box36653_8_gram272_run8Rows.map Grid.ofRows
private theorem box36653_8_gram272_run8_eq : (box36653_8_gram272_run0.bind (run row36653Orientation.signs 8 0x504254a1405154204263a15264324380324042866483405154804380)) = box36653_8_gram272_run8 := by decide +kernel

private def box36653_8_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram272_run8.bind (run row36653Orientation.signs 6 0x504254a1405154204263a152))).map Grid.toRows)
private def box36653_8_gram272_run16 : Option (Grid 11) := box36653_8_gram272_run16Rows.map Grid.ofRows
private theorem box36653_8_gram272_run16_eq : (box36653_8_gram272_run8.bind (run row36653Orientation.signs 6 0x504254a1405154204263a152)) = box36653_8_gram272_run16 := by decide +kernel

private theorem box36653_8_gram272_run : box36653_8_gram270_right.bind (run row36653Orientation.signs 22 0x504254a1405154204263a15264324380324042866483405154804380425140515480a2854081825081502150) = box36653_8_gram272_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x504254a1405154204263a15264324380324042866483405154804380425140515480a2854081825081502150 box36653_8_gram272_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x504254a1405154204263a15264324380324042866483405154804380 box36653_8_gram272_run8_eq (box36653_8_gram272_run16_eq))

def box36653_8_gram272 : Tree 11 := .close 22 0x504254a1405154204263a15264324380324042866483405154804380425140515480a2854081825081502150
private theorem box36653_8_gram272_checked : box36653_8_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram270_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram272_run (by decide +kernel)

def box36653_8_gram270 : Tree 11 := .split 0 0x0 0 5 (122349429750258) box36653_8_gram271 box36653_8_gram272
private theorem box36653_8_gram270_checked : box36653_8_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram258_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram270_run box36653_8_gram270_left_eq box36653_8_gram270_right_eq box36653_8_gram271_checked box36653_8_gram272_checked

def box36653_8_gram258 : Tree 11 := .split 0 0x0 5 8 (-46612339976207) box36653_8_gram259 box36653_8_gram270
private theorem box36653_8_gram258_checked : box36653_8_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram252_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram258_run box36653_8_gram258_left_eq box36653_8_gram258_right_eq box36653_8_gram259_checked box36653_8_gram270_checked

def box36653_8_gram252 : Tree 11 := .split 1 0x2150 0 8 (46612339976207) box36653_8_gram253 box36653_8_gram258
theorem box36653_8_gram252_checked : box36653_8_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram251_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram252_run box36653_8_gram252_left_eq box36653_8_gram252_right_eq box36653_8_gram253_checked box36653_8_gram258_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
