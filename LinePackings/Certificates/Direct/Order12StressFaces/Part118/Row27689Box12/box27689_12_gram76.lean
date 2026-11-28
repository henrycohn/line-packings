module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram75_left.bind (run row27689Orientation.signs 6 0x95415471914343a7b387a387))).map Grid.toRows)
private def box27689_12_gram76_run0 : Option (Grid 12) := box27689_12_gram76_run0Rows.map Grid.ofRows
private theorem box27689_12_gram76_run0_eq : (box27689_12_gram75_left.bind (run row27689Orientation.signs 6 0x95415471914343a7b387a387)) = box27689_12_gram76_run0 := by decide +kernel

private theorem box27689_12_gram76_run : box27689_12_gram75_left.bind (run row27689Orientation.signs 6 0x95415471914343a7b387a387) = box27689_12_gram76_run0 :=
  box27689_12_gram76_run0_eq

private def box27689_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram76_run0 0 0 1 7 (-48724680901513) false).map Grid.toRows)
private def box27689_12_gram76_left : Option (Grid 12) := box27689_12_gram76_leftRows.map Grid.ofRows
private theorem box27689_12_gram76_left_eq : splitChild? row27689Orientation.signs box27689_12_gram76_run0 0 0 1 7 (-48724680901513) false = box27689_12_gram76_left := by decide +kernel

private def box27689_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram76_run0 0 0 1 7 (-48724680901513) true).map Grid.toRows)
private def box27689_12_gram76_right : Option (Grid 12) := box27689_12_gram76_rightRows.map Grid.ofRows
private theorem box27689_12_gram76_right_eq : splitChild? row27689Orientation.signs box27689_12_gram76_run0 0 0 1 7 (-48724680901513) true = box27689_12_gram76_right := by decide +kernel

private def box27689_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram76_left.bind (run row27689Orientation.signs 5 0xa4715471a17575a38271))).map Grid.toRows)
private def box27689_12_gram77_run0 : Option (Grid 12) := box27689_12_gram77_run0Rows.map Grid.ofRows
private theorem box27689_12_gram77_run0_eq : (box27689_12_gram76_left.bind (run row27689Orientation.signs 5 0xa4715471a17575a38271)) = box27689_12_gram77_run0 := by decide +kernel

private theorem box27689_12_gram77_run : box27689_12_gram76_left.bind (run row27689Orientation.signs 5 0xa4715471a17575a38271) = box27689_12_gram77_run0 :=
  box27689_12_gram77_run0_eq

private def box27689_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram77_run0 0 0 3 7 (86258221387915) false).map Grid.toRows)
private def box27689_12_gram77_left : Option (Grid 12) := box27689_12_gram77_leftRows.map Grid.ofRows
private theorem box27689_12_gram77_left_eq : splitChild? row27689Orientation.signs box27689_12_gram77_run0 0 0 3 7 (86258221387915) false = box27689_12_gram77_left := by decide +kernel

private def box27689_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram77_run0 0 0 3 7 (86258221387915) true).map Grid.toRows)
private def box27689_12_gram77_right : Option (Grid 12) := box27689_12_gram77_rightRows.map Grid.ofRows
private theorem box27689_12_gram77_right_eq : splitChild? row27689Orientation.signs box27689_12_gram77_run0 0 0 3 7 (86258221387915) true = box27689_12_gram77_right := by decide +kernel

private def box27689_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram77_left.bind (run row27689Orientation.signs 3 0x43a7a38775a3))).map Grid.toRows)
private def box27689_12_gram78_run0 : Option (Grid 12) := box27689_12_gram78_run0Rows.map Grid.ofRows
private theorem box27689_12_gram78_run0_eq : (box27689_12_gram77_left.bind (run row27689Orientation.signs 3 0x43a7a38775a3)) = box27689_12_gram78_run0 := by decide +kernel

private theorem box27689_12_gram78_run : box27689_12_gram77_left.bind (run row27689Orientation.signs 3 0x43a7a38775a3) = box27689_12_gram78_run0 :=
  box27689_12_gram78_run0_eq

private def box27689_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram78_run0 0 0 1 7 (-59792940610040) false).map Grid.toRows)
private def box27689_12_gram78_left : Option (Grid 12) := box27689_12_gram78_leftRows.map Grid.ofRows
private theorem box27689_12_gram78_left_eq : splitChild? row27689Orientation.signs box27689_12_gram78_run0 0 0 1 7 (-59792940610040) false = box27689_12_gram78_left := by decide +kernel

private def box27689_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram78_run0 0 0 1 7 (-59792940610040) true).map Grid.toRows)
private def box27689_12_gram78_right : Option (Grid 12) := box27689_12_gram78_rightRows.map Grid.ofRows
private theorem box27689_12_gram78_right_eq : splitChild? row27689Orientation.signs box27689_12_gram78_run0 0 0 1 7 (-59792940610040) true = box27689_12_gram78_right := by decide +kernel

private def box27689_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram78_left.bind (run row27689Orientation.signs 32 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b573827380737051762121803270b3756175618475a35371705184a7648575a38573827380738571a471847154715371705140313270a18775a381735073914386715371437182717031))).map Grid.toRows)
private def box27689_12_gram79_run0 : Option (Grid 12) := box27689_12_gram79_run0Rows.map Grid.ofRows
private theorem box27689_12_gram79_run0_eq : (box27689_12_gram78_left.bind (run row27689Orientation.signs 32 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b573827380737051762121803270b3756175618475a35371705184a7648575a38573827380738571a471847154715371705140313270a18775a381735073914386715371437182717031)) = box27689_12_gram79_run0 := by decide +kernel

private def box27689_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram79_run0.bind (run row27689Orientation.signs 32 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b5738273807370517621))).map Grid.toRows)
private def box27689_12_gram79_run32 : Option (Grid 12) := box27689_12_gram79_run32Rows.map Grid.ofRows
private theorem box27689_12_gram79_run32_eq : (box27689_12_gram79_run0.bind (run row27689Orientation.signs 32 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b5738273807370517621)) = box27689_12_gram79_run32 := by decide +kernel

private def box27689_12_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram79_run32.bind (run row27689Orientation.signs 31 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b261))).map Grid.toRows)
private def box27689_12_gram79_run64 : Option (Grid 12) := box27689_12_gram79_run64Rows.map Grid.ofRows
private theorem box27689_12_gram79_run64_eq : (box27689_12_gram79_run32.bind (run row27689Orientation.signs 31 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b261)) = box27689_12_gram79_run64 := by decide +kernel

private theorem box27689_12_gram79_run : box27689_12_gram78_left.bind (run row27689Orientation.signs 95 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b573827380737051762121803270b3756175618475a35371705184a7648575a38573827380738571a471847154715371705140313270a18775a381735073914386715371437182717031) = box27689_12_gram79_run64 :=
  run_from_eq row27689Orientation.signs 32 63 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b573827380737051762121803270b3756175618475a35371705184a7648575a38573827380738571a471847154715371705140313270a18775a381735073914386715371437182717031 box27689_12_gram79_run0_eq (run_from_eq row27689Orientation.signs 32 31 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b5738273807370517621 box27689_12_gram79_run32_eq (box27689_12_gram79_run64_eq))

def box27689_12_gram79 : Tree 12 := .close 95 0x60b26082b0728072607286b176b182b1b781b2816081b26121b0b1866175b084b174b07286b176b1b781b2618621b490b1756175b584b184b084b072b26170517621b4902180b576b176617575a3b193b0838273b072b57185715471b3715371b2617621b1766175b193762121803270b3756175b573827380737051762121803270b3756175618475a35371705184a7648575a38573827380738571a471847154715371705140313270a18775a381735073914386715371437182717031
private theorem box27689_12_gram79_checked : box27689_12_gram79.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram79_run (by decide +kernel)

private def box27689_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram78_right.bind (run row27689Orientation.signs 26 0xb1766175b193b3717621b1766175b193762161757621617561a5b17575a3217353713270a18775a3b17381739143537143717031))).map Grid.toRows)
private def box27689_12_gram80_run0 : Option (Grid 12) := box27689_12_gram80_run0Rows.map Grid.ofRows
private theorem box27689_12_gram80_run0_eq : (box27689_12_gram78_right.bind (run row27689Orientation.signs 26 0xb1766175b193b3717621b1766175b193762161757621617561a5b17575a3217353713270a18775a3b17381739143537143717031)) = box27689_12_gram80_run0 := by decide +kernel

private theorem box27689_12_gram80_run : box27689_12_gram78_right.bind (run row27689Orientation.signs 26 0xb1766175b193b3717621b1766175b193762161757621617561a5b17575a3217353713270a18775a3b17381739143537143717031) = box27689_12_gram80_run0 :=
  box27689_12_gram80_run0_eq

private def box27689_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram80_run0 0 0 3 7 (80697660999700) false).map Grid.toRows)
private def box27689_12_gram80_left : Option (Grid 12) := box27689_12_gram80_leftRows.map Grid.ofRows
private theorem box27689_12_gram80_left_eq : splitChild? row27689Orientation.signs box27689_12_gram80_run0 0 0 3 7 (80697660999700) false = box27689_12_gram80_left := by decide +kernel

private def box27689_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram80_run0 0 0 3 7 (80697660999700) true).map Grid.toRows)
private def box27689_12_gram80_right : Option (Grid 12) := box27689_12_gram80_rightRows.map Grid.ofRows
private theorem box27689_12_gram80_right_eq : splitChild? row27689Orientation.signs box27689_12_gram80_run0 0 0 3 7 (80697660999700) true = box27689_12_gram80_right := by decide +kernel

private def box27689_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram80_left.bind (run row27689Orientation.signs 32 0x106360b260826372b072607286b176b1b781b281b2618261862163b8b186b176617575a3b193b0838273217386b176b1b781b3715371862176213270a387b176617575a3b19382738173217380739143b3715371437170313270))).map Grid.toRows)
private def box27689_12_gram81_run0 : Option (Grid 12) := box27689_12_gram81_run0Rows.map Grid.ofRows
private theorem box27689_12_gram81_run0_eq : (box27689_12_gram80_left.bind (run row27689Orientation.signs 32 0x106360b260826372b072607286b176b1b781b281b2618261862163b8b186b176617575a3b193b0838273217386b176b1b781b3715371862176213270a387b176617575a3b19382738173217380739143b3715371437170313270)) = box27689_12_gram81_run0 := by decide +kernel

private def box27689_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram81_run0.bind (run row27689Orientation.signs 13 0x106360b260826372b072607286b176b1b781b281b26182618621))).map Grid.toRows)
private def box27689_12_gram81_run32 : Option (Grid 12) := box27689_12_gram81_run32Rows.map Grid.ofRows
private theorem box27689_12_gram81_run32_eq : (box27689_12_gram81_run0.bind (run row27689Orientation.signs 13 0x106360b260826372b072607286b176b1b781b281b26182618621)) = box27689_12_gram81_run32 := by decide +kernel

private theorem box27689_12_gram81_run : box27689_12_gram80_left.bind (run row27689Orientation.signs 45 0x106360b260826372b072607286b176b1b781b281b2618261862163b8b186b176617575a3b193b0838273217386b176b1b781b3715371862176213270a387b176617575a3b19382738173217380739143b3715371437170313270) = box27689_12_gram81_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0x106360b260826372b072607286b176b1b781b281b2618261862163b8b186b176617575a3b193b0838273217386b176b1b781b3715371862176213270a387b176617575a3b19382738173217380739143b3715371437170313270 box27689_12_gram81_run0_eq (box27689_12_gram81_run32_eq)

def box27689_12_gram81 : Tree 12 := .close 45 0x106360b260826372b072607286b176b1b781b281b2618261862163b8b186b176617575a3b193b0838273217386b176b1b781b3715371862176213270a387b176617575a3b19382738173217380739143b3715371437170313270
private theorem box27689_12_gram81_checked : box27689_12_gram81.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram81_run (by decide +kernel)

private def box27689_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram80_right.bind (run row27689Orientation.signs 32 0x816286b182b1b26121b6b186617575a3b193827386b1b281b37153718621762121803270a387b176617575a3b1938273817380739143b3715371437170313270))).map Grid.toRows)
private def box27689_12_gram82_run0 : Option (Grid 12) := box27689_12_gram82_run0Rows.map Grid.ofRows
private theorem box27689_12_gram82_run0_eq : (box27689_12_gram80_right.bind (run row27689Orientation.signs 32 0x816286b182b1b26121b6b186617575a3b193827386b1b281b37153718621762121803270a387b176617575a3b1938273817380739143b3715371437170313270)) = box27689_12_gram82_run0 := by decide +kernel

private theorem box27689_12_gram82_run : box27689_12_gram80_right.bind (run row27689Orientation.signs 32 0x816286b182b1b26121b6b186617575a3b193827386b1b281b37153718621762121803270a387b176617575a3b1938273817380739143b3715371437170313270) = box27689_12_gram82_run0 :=
  box27689_12_gram82_run0_eq

def box27689_12_gram82 : Tree 12 := .close 32 0x816286b182b1b26121b6b186617575a3b193827386b1b281b37153718621762121803270a387b176617575a3b1938273817380739143b3715371437170313270
private theorem box27689_12_gram82_checked : box27689_12_gram82.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram82_run (by decide +kernel)

def box27689_12_gram80 : Tree 12 := .split 26 0xb1766175b193b3717621b1766175b193762161757621617561a5b17575a3217353713270a18775a3b17381739143537143717031 3 7 (80697660999700) box27689_12_gram81 box27689_12_gram82
private theorem box27689_12_gram80_checked : box27689_12_gram80.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram78_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram80_run box27689_12_gram80_left_eq box27689_12_gram80_right_eq box27689_12_gram81_checked box27689_12_gram82_checked

def box27689_12_gram78 : Tree 12 := .split 3 0x43a7a38775a3 1 7 (-59792940610040) box27689_12_gram79 box27689_12_gram80
private theorem box27689_12_gram78_checked : box27689_12_gram78.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram78_run box27689_12_gram78_left_eq box27689_12_gram78_right_eq box27689_12_gram79_checked box27689_12_gram80_checked

private def box27689_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram77_right.bind (run row27689Orientation.signs 20 0x3270b375637575a35371705175a3b1939143637253715031327043a7a38775a35073a45353717031))).map Grid.toRows)
private def box27689_12_gram83_run0 : Option (Grid 12) := box27689_12_gram83_run0Rows.map Grid.ofRows
private theorem box27689_12_gram83_run0_eq : (box27689_12_gram77_right.bind (run row27689Orientation.signs 20 0x3270b375637575a35371705175a3b1939143637253715031327043a7a38775a35073a45353717031)) = box27689_12_gram83_run0 := by decide +kernel

private theorem box27689_12_gram83_run : box27689_12_gram77_right.bind (run row27689Orientation.signs 20 0x3270b375637575a35371705175a3b1939143637253715031327043a7a38775a35073a45353717031) = box27689_12_gram83_run0 :=
  box27689_12_gram83_run0_eq

private def box27689_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram83_run0 0 0 1 7 (-59792940610040) false).map Grid.toRows)
private def box27689_12_gram83_left : Option (Grid 12) := box27689_12_gram83_leftRows.map Grid.ofRows
private theorem box27689_12_gram83_left_eq : splitChild? row27689Orientation.signs box27689_12_gram83_run0 0 0 1 7 (-59792940610040) false = box27689_12_gram83_left := by decide +kernel

private def box27689_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram83_run0 0 0 1 7 (-59792940610040) true).map Grid.toRows)
private def box27689_12_gram83_right : Option (Grid 12) := box27689_12_gram83_rightRows.map Grid.ofRows
private theorem box27689_12_gram83_right_eq : splitChild? row27689Orientation.signs box27689_12_gram83_run0 0 0 1 7 (-59792940610040) true = box27689_12_gram83_right := by decide +kernel

private def box27689_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram83_left.bind (run row27689Orientation.signs 32 0x85b995b898b6b576967575a3b57385739753954386b185715471537143518621762121809840617575a3b1938273807391438471547153714351705154315031403176212180327061a5b375b17575a3827381738073a653a1535471537143718271327170517031))).map Grid.toRows)
private def box27689_12_gram84_run0 : Option (Grid 12) := box27689_12_gram84_run0Rows.map Grid.ofRows
private theorem box27689_12_gram84_run0_eq : (box27689_12_gram83_left.bind (run row27689Orientation.signs 32 0x85b995b898b6b576967575a3b57385739753954386b185715471537143518621762121809840617575a3b1938273807391438471547153714351705154315031403176212180327061a5b375b17575a3827381738073a653a1535471537143718271327170517031)) = box27689_12_gram84_run0 := by decide +kernel

private def box27689_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram84_run0.bind (run row27689Orientation.signs 20 0x85b995b898b6b576967575a3b57385739753954386b1857154715371435186217621218098406175))).map Grid.toRows)
private def box27689_12_gram84_run32 : Option (Grid 12) := box27689_12_gram84_run32Rows.map Grid.ofRows
private theorem box27689_12_gram84_run32_eq : (box27689_12_gram84_run0.bind (run row27689Orientation.signs 20 0x85b995b898b6b576967575a3b57385739753954386b1857154715371435186217621218098406175)) = box27689_12_gram84_run32 := by decide +kernel

private theorem box27689_12_gram84_run : box27689_12_gram83_left.bind (run row27689Orientation.signs 52 0x85b995b898b6b576967575a3b57385739753954386b185715471537143518621762121809840617575a3b1938273807391438471547153714351705154315031403176212180327061a5b375b17575a3827381738073a653a1535471537143718271327170517031) = box27689_12_gram84_run32 :=
  run_from_eq row27689Orientation.signs 32 20 0x85b995b898b6b576967575a3b57385739753954386b185715471537143518621762121809840617575a3b1938273807391438471547153714351705154315031403176212180327061a5b375b17575a3827381738073a653a1535471537143718271327170517031 box27689_12_gram84_run0_eq (box27689_12_gram84_run32_eq)

def box27689_12_gram84 : Tree 12 := .close 52 0x85b995b898b6b576967575a3b57385739753954386b185715471537143518621762121809840617575a3b1938273807391438471547153714351705154315031403176212180327061a5b375b17575a3827381738073a653a1535471537143718271327170517031
private theorem box27689_12_gram84_checked : box27689_12_gram84.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram84_run (by decide +kernel)

private def box27689_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram83_right.bind (run row27689Orientation.signs 32 0x81b66175b17475a3b781537186217621b4902180b1766175b0838073b072b781b26170517621b176b3756175b57376212180617575a3827380734031327061a5b173a17381735371437170517031))).map Grid.toRows)
private def box27689_12_gram85_run0 : Option (Grid 12) := box27689_12_gram85_run0Rows.map Grid.ofRows
private theorem box27689_12_gram85_run0_eq : (box27689_12_gram83_right.bind (run row27689Orientation.signs 32 0x81b66175b17475a3b781537186217621b4902180b1766175b0838073b072b781b26170517621b176b3756175b57376212180617575a3827380734031327061a5b173a17381735371437170517031)) = box27689_12_gram85_run0 := by decide +kernel

private def box27689_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram85_run0.bind (run row27689Orientation.signs 7 0x81b66175b17475a3b78153718621))).map Grid.toRows)
private def box27689_12_gram85_run32 : Option (Grid 12) := box27689_12_gram85_run32Rows.map Grid.ofRows
private theorem box27689_12_gram85_run32_eq : (box27689_12_gram85_run0.bind (run row27689Orientation.signs 7 0x81b66175b17475a3b78153718621)) = box27689_12_gram85_run32 := by decide +kernel

private theorem box27689_12_gram85_run : box27689_12_gram83_right.bind (run row27689Orientation.signs 39 0x81b66175b17475a3b781537186217621b4902180b1766175b0838073b072b781b26170517621b176b3756175b57376212180617575a3827380734031327061a5b173a17381735371437170517031) = box27689_12_gram85_run32 :=
  run_from_eq row27689Orientation.signs 32 7 0x81b66175b17475a3b781537186217621b4902180b1766175b0838073b072b781b26170517621b176b3756175b57376212180617575a3827380734031327061a5b173a17381735371437170517031 box27689_12_gram85_run0_eq (box27689_12_gram85_run32_eq)

def box27689_12_gram85 : Tree 12 := .close 39 0x81b66175b17475a3b781537186217621b4902180b1766175b0838073b072b781b26170517621b176b3756175b57376212180617575a3827380734031327061a5b173a17381735371437170517031
private theorem box27689_12_gram85_checked : box27689_12_gram85.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram83_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram85_run (by decide +kernel)

def box27689_12_gram83 : Tree 12 := .split 20 0x3270b375637575a35371705175a3b1939143637253715031327043a7a38775a35073a45353717031 1 7 (-59792940610040) box27689_12_gram84 box27689_12_gram85
private theorem box27689_12_gram83_checked : box27689_12_gram83.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram77_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram83_run box27689_12_gram83_left_eq box27689_12_gram83_right_eq box27689_12_gram84_checked box27689_12_gram85_checked

def box27689_12_gram77 : Tree 12 := .split 5 0xa4715471a17575a38271 3 7 (86258221387915) box27689_12_gram78 box27689_12_gram83
private theorem box27689_12_gram77_checked : box27689_12_gram77.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram76_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram77_run box27689_12_gram77_left_eq box27689_12_gram77_right_eq box27689_12_gram78_checked box27689_12_gram83_checked

private def box27689_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram76_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031))).map Grid.toRows)
private def box27689_12_gram86_run0 : Option (Grid 12) := box27689_12_gram86_run0Rows.map Grid.ofRows
private theorem box27689_12_gram86_run0_eq : (box27689_12_gram76_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031)) = box27689_12_gram86_run0 := by decide +kernel

private theorem box27689_12_gram86_run : box27689_12_gram76_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031) = box27689_12_gram86_run0 :=
  box27689_12_gram86_run0_eq

private def box27689_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram86_run0 0 0 3 7 (86258221387915) false).map Grid.toRows)
private def box27689_12_gram86_left : Option (Grid 12) := box27689_12_gram86_leftRows.map Grid.ofRows
private theorem box27689_12_gram86_left_eq : splitChild? row27689Orientation.signs box27689_12_gram86_run0 0 0 3 7 (86258221387915) false = box27689_12_gram86_left := by decide +kernel

private def box27689_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram86_run0 0 0 3 7 (86258221387915) true).map Grid.toRows)
private def box27689_12_gram86_right : Option (Grid 12) := box27689_12_gram86_rightRows.map Grid.ofRows
private theorem box27689_12_gram86_right_eq : splitChild? row27689Orientation.signs box27689_12_gram86_run0 0 0 3 7 (86258221387915) true = box27689_12_gram86_right := by decide +kernel

private def box27689_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram86_left.bind (run row27689Orientation.signs 30 0x617575a3217376b2615232a0b2a852b6a273827332a0b2a8ba73b573a273827352732173537132a0b37575a3b573a273a07353713270a38775a37031))).map Grid.toRows)
private def box27689_12_gram87_run0 : Option (Grid 12) := box27689_12_gram87_run0Rows.map Grid.ofRows
private theorem box27689_12_gram87_run0_eq : (box27689_12_gram86_left.bind (run row27689Orientation.signs 30 0x617575a3217376b2615232a0b2a852b6a273827332a0b2a8ba73b573a273827352732173537132a0b37575a3b573a273a07353713270a38775a37031)) = box27689_12_gram87_run0 := by decide +kernel

private theorem box27689_12_gram87_run : box27689_12_gram86_left.bind (run row27689Orientation.signs 30 0x617575a3217376b2615232a0b2a852b6a273827332a0b2a8ba73b573a273827352732173537132a0b37575a3b573a273a07353713270a38775a37031) = box27689_12_gram87_run0 :=
  box27689_12_gram87_run0_eq

private def box27689_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram87_run0 0 0 1 7 (-37656421192986) false).map Grid.toRows)
private def box27689_12_gram87_left : Option (Grid 12) := box27689_12_gram87_leftRows.map Grid.ofRows
private theorem box27689_12_gram87_left_eq : splitChild? row27689Orientation.signs box27689_12_gram87_run0 0 0 1 7 (-37656421192986) false = box27689_12_gram87_left := by decide +kernel

private def box27689_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram87_run0 0 0 1 7 (-37656421192986) true).map Grid.toRows)
private def box27689_12_gram87_right : Option (Grid 12) := box27689_12_gram87_rightRows.map Grid.ofRows
private theorem box27689_12_gram87_right_eq : splitChild? row27689Orientation.signs box27689_12_gram87_run0 0 0 1 7 (-37656421192986) true = box27689_12_gram87_right := by decide +kernel

private def box27689_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram87_left.bind (run row27689Orientation.signs 32 0x736276b063b8b076b083608380736372b0726072763286b176b1b781b371637170515031862163b8b176617575a38273b173217386b15371b2618621762132a0b176b375617575a3b573a2738273b17321735371762132a0b375617575a381732173a07350735371827170317621))).map Grid.toRows)
private def box27689_12_gram88_run0 : Option (Grid 12) := box27689_12_gram88_run0Rows.map Grid.ofRows
private theorem box27689_12_gram88_run0_eq : (box27689_12_gram87_left.bind (run row27689Orientation.signs 32 0x736276b063b8b076b083608380736372b0726072763286b176b1b781b371637170515031862163b8b176617575a38273b173217386b15371b2618621762132a0b176b375617575a3b573a2738273b17321735371762132a0b375617575a381732173a07350735371827170317621)) = box27689_12_gram88_run0 := by decide +kernel

private def box27689_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram88_run0.bind (run row27689Orientation.signs 23 0x736276b063b8b076b083608380736372b0726072763286b176b1b781b371637170515031862163b8b176617575a3))).map Grid.toRows)
private def box27689_12_gram88_run32 : Option (Grid 12) := box27689_12_gram88_run32Rows.map Grid.ofRows
private theorem box27689_12_gram88_run32_eq : (box27689_12_gram88_run0.bind (run row27689Orientation.signs 23 0x736276b063b8b076b083608380736372b0726072763286b176b1b781b371637170515031862163b8b176617575a3)) = box27689_12_gram88_run32 := by decide +kernel

private theorem box27689_12_gram88_run : box27689_12_gram87_left.bind (run row27689Orientation.signs 55 0x736276b063b8b076b083608380736372b0726072763286b176b1b781b371637170515031862163b8b176617575a38273b173217386b15371b2618621762132a0b176b375617575a3b573a2738273b17321735371762132a0b375617575a381732173a07350735371827170317621) = box27689_12_gram88_run32 :=
  run_from_eq row27689Orientation.signs 32 23 0x736276b063b8b076b083608380736372b0726072763286b176b1b781b371637170515031862163b8b176617575a38273b173217386b15371b2618621762132a0b176b375617575a3b573a2738273b17321735371762132a0b375617575a381732173a07350735371827170317621 box27689_12_gram88_run0_eq (box27689_12_gram88_run32_eq)

def box27689_12_gram88 : Tree 12 := .close 55 0x736276b063b8b076b083608380736372b0726072763286b176b1b781b371637170515031862163b8b176617575a38273b173217386b15371b2618621762132a0b176b375617575a3b573a2738273b17321735371762132a0b375617575a381732173a07350735371827170317621
private theorem box27689_12_gram88_checked : box27689_12_gram88.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram88_run (by decide +kernel)

private def box27689_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram87_right.bind (run row27689Orientation.signs 2 0x71838174))).map Grid.toRows)
private def box27689_12_gram89_run0 : Option (Grid 12) := box27689_12_gram89_run0Rows.map Grid.ofRows
private theorem box27689_12_gram89_run0_eq : (box27689_12_gram87_right.bind (run row27689Orientation.signs 2 0x71838174)) = box27689_12_gram89_run0 := by decide +kernel

private theorem box27689_12_gram89_run : box27689_12_gram87_right.bind (run row27689Orientation.signs 2 0x71838174) = box27689_12_gram89_run0 :=
  box27689_12_gram89_run0_eq

def box27689_12_gram89 : Tree 12 := .close 2 0x71838174
private theorem box27689_12_gram89_checked : box27689_12_gram89.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram89_run (by decide +kernel)

def box27689_12_gram87 : Tree 12 := .split 30 0x617575a3217376b2615232a0b2a852b6a273827332a0b2a8ba73b573a273827352732173537132a0b37575a3b573a273a07353713270a38775a37031 1 7 (-37656421192986) box27689_12_gram88 box27689_12_gram89
private theorem box27689_12_gram87_checked : box27689_12_gram87.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram87_run box27689_12_gram87_left_eq box27689_12_gram87_right_eq box27689_12_gram88_checked box27689_12_gram89_checked

private def box27689_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram86_right.bind (run row27689Orientation.signs 8 0x43a7b1738073a471b375a17575a3a387))).map Grid.toRows)
private def box27689_12_gram90_run0 : Option (Grid 12) := box27689_12_gram90_run0Rows.map Grid.ofRows
private theorem box27689_12_gram90_run0_eq : (box27689_12_gram86_right.bind (run row27689Orientation.signs 8 0x43a7b1738073a471b375a17575a3a387)) = box27689_12_gram90_run0 := by decide +kernel

private theorem box27689_12_gram90_run : box27689_12_gram86_right.bind (run row27689Orientation.signs 8 0x43a7b1738073a471b375a17575a3a387) = box27689_12_gram90_run0 :=
  box27689_12_gram90_run0_eq

private def box27689_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram90_run0 0 0 1 7 (-37656421192986) false).map Grid.toRows)
private def box27689_12_gram90_left : Option (Grid 12) := box27689_12_gram90_leftRows.map Grid.ofRows
private theorem box27689_12_gram90_left_eq : splitChild? row27689Orientation.signs box27689_12_gram90_run0 0 0 1 7 (-37656421192986) false = box27689_12_gram90_left := by decide +kernel

private def box27689_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram90_run0 0 0 1 7 (-37656421192986) true).map Grid.toRows)
private def box27689_12_gram90_right : Option (Grid 12) := box27689_12_gram90_rightRows.map Grid.ofRows
private theorem box27689_12_gram90_right_eq : splitChild? row27689Orientation.signs box27689_12_gram90_run0 0 0 1 7 (-37656421192986) true = box27689_12_gram90_right := by decide +kernel

private def box27689_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram90_left.bind (run row27689Orientation.signs 32 0xb08686b480b460b4b084b06460727681648186716471762121b0b490b1766175b07286b176b1b781b26186217621b176617575a3b083b781b37153717621b176617576212180617575a3827380738471537170514031327061a575a3a173817350735371437182717031))).map Grid.toRows)
private def box27689_12_gram91_run0 : Option (Grid 12) := box27689_12_gram91_run0Rows.map Grid.ofRows
private theorem box27689_12_gram91_run0_eq : (box27689_12_gram90_left.bind (run row27689Orientation.signs 32 0xb08686b480b460b4b084b06460727681648186716471762121b0b490b1766175b07286b176b1b781b26186217621b176617575a3b083b781b37153717621b176617576212180617575a3827380738471537170514031327061a575a3a173817350735371437182717031)) = box27689_12_gram91_run0 := by decide +kernel

private def box27689_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram91_run0.bind (run row27689Orientation.signs 21 0xb08686b480b460b4b084b06460727681648186716471762121b0b490b1766175b07286b176b1b781b261))).map Grid.toRows)
private def box27689_12_gram91_run32 : Option (Grid 12) := box27689_12_gram91_run32Rows.map Grid.ofRows
private theorem box27689_12_gram91_run32_eq : (box27689_12_gram91_run0.bind (run row27689Orientation.signs 21 0xb08686b480b460b4b084b06460727681648186716471762121b0b490b1766175b07286b176b1b781b261)) = box27689_12_gram91_run32 := by decide +kernel

private theorem box27689_12_gram91_run : box27689_12_gram90_left.bind (run row27689Orientation.signs 53 0xb08686b480b460b4b084b06460727681648186716471762121b0b490b1766175b07286b176b1b781b26186217621b176617575a3b083b781b37153717621b176617576212180617575a3827380738471537170514031327061a575a3a173817350735371437182717031) = box27689_12_gram91_run32 :=
  run_from_eq row27689Orientation.signs 32 21 0xb08686b480b460b4b084b06460727681648186716471762121b0b490b1766175b07286b176b1b781b26186217621b176617575a3b083b781b37153717621b176617576212180617575a3827380738471537170514031327061a575a3a173817350735371437182717031 box27689_12_gram91_run0_eq (box27689_12_gram91_run32_eq)

def box27689_12_gram91 : Tree 12 := .close 53 0xb08686b480b460b4b084b06460727681648186716471762121b0b490b1766175b07286b176b1b781b26186217621b176617575a3b083b781b37153717621b176617576212180617575a3827380738471537170514031327061a575a3a173817350735371437182717031
private theorem box27689_12_gram91_checked : box27689_12_gram91.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram91_run (by decide +kernel)

private def box27689_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram90_right.bind (run row27689Orientation.signs 4 0x8031817480434371))).map Grid.toRows)
private def box27689_12_gram92_run0 : Option (Grid 12) := box27689_12_gram92_run0Rows.map Grid.ofRows
private theorem box27689_12_gram92_run0_eq : (box27689_12_gram90_right.bind (run row27689Orientation.signs 4 0x8031817480434371)) = box27689_12_gram92_run0 := by decide +kernel

private theorem box27689_12_gram92_run : box27689_12_gram90_right.bind (run row27689Orientation.signs 4 0x8031817480434371) = box27689_12_gram92_run0 :=
  box27689_12_gram92_run0_eq

def box27689_12_gram92 : Tree 12 := .close 4 0x8031817480434371
private theorem box27689_12_gram92_checked : box27689_12_gram92.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram92_run (by decide +kernel)

def box27689_12_gram90 : Tree 12 := .split 8 0x43a7b1738073a471b375a17575a3a387 1 7 (-37656421192986) box27689_12_gram91 box27689_12_gram92
private theorem box27689_12_gram90_checked : box27689_12_gram90.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram90_run box27689_12_gram90_left_eq box27689_12_gram90_right_eq box27689_12_gram91_checked box27689_12_gram92_checked

def box27689_12_gram86 : Tree 12 := .split 6 0xa087b174b193914343717031 3 7 (86258221387915) box27689_12_gram87 box27689_12_gram90
private theorem box27689_12_gram86_checked : box27689_12_gram86.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram76_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram86_run box27689_12_gram86_left_eq box27689_12_gram86_right_eq box27689_12_gram87_checked box27689_12_gram90_checked

def box27689_12_gram76 : Tree 12 := .split 6 0x95415471914343a7b387a387 1 7 (-48724680901513) box27689_12_gram77 box27689_12_gram86
theorem box27689_12_gram76_checked : box27689_12_gram76.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram76_run box27689_12_gram76_left_eq box27689_12_gram76_right_eq box27689_12_gram77_checked box27689_12_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
