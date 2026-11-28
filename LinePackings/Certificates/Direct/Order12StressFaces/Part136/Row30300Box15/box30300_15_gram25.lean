module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15.Bounds

/-! # Gram checks for row 30300 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram21_right.bind (run row30300Orientation.signs 2 0x96516154))).map Grid.toRows)
private def box30300_15_gram25_run0 : Option (Grid 12) := box30300_15_gram25_run0Rows.map Grid.ofRows
private theorem box30300_15_gram25_run0_eq : (box30300_15_gram21_right.bind (run row30300Orientation.signs 2 0x96516154)) = box30300_15_gram25_run0 := by decide +kernel

private theorem box30300_15_gram25_run : box30300_15_gram21_right.bind (run row30300Orientation.signs 2 0x96516154) = box30300_15_gram25_run0 :=
  box30300_15_gram25_run0_eq

private def box30300_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram25_run0 0 0 4 5 (101911937603908) false).map Grid.toRows)
private def box30300_15_gram25_left : Option (Grid 12) := box30300_15_gram25_leftRows.map Grid.ofRows
private theorem box30300_15_gram25_left_eq : splitChild? row30300Orientation.signs box30300_15_gram25_run0 0 0 4 5 (101911937603908) false = box30300_15_gram25_left := by decide +kernel

private def box30300_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram25_run0 0 0 4 5 (101911937603908) true).map Grid.toRows)
private def box30300_15_gram25_right : Option (Grid 12) := box30300_15_gram25_rightRows.map Grid.ofRows
private theorem box30300_15_gram25_right_eq : splitChild? row30300Orientation.signs box30300_15_gram25_run0 0 0 4 5 (101911937603908) true = box30300_15_gram25_right := by decide +kernel

private def box30300_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram25_left.bind (run row30300Orientation.signs 16 0x3120316521652154426521949386538642868265b59461948564a95496549154))).map Grid.toRows)
private def box30300_15_gram26_run0 : Option (Grid 12) := box30300_15_gram26_run0Rows.map Grid.ofRows
private theorem box30300_15_gram26_run0_eq : (box30300_15_gram25_left.bind (run row30300Orientation.signs 16 0x3120316521652154426521949386538642868265b59461948564a95496549154)) = box30300_15_gram26_run0 := by decide +kernel

private theorem box30300_15_gram26_run : box30300_15_gram25_left.bind (run row30300Orientation.signs 16 0x3120316521652154426521949386538642868265b59461948564a95496549154) = box30300_15_gram26_run0 :=
  box30300_15_gram26_run0_eq

private def box30300_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram26_run0 0 0 5 6 (58856783884585) false).map Grid.toRows)
private def box30300_15_gram26_left : Option (Grid 12) := box30300_15_gram26_leftRows.map Grid.ofRows
private theorem box30300_15_gram26_left_eq : splitChild? row30300Orientation.signs box30300_15_gram26_run0 0 0 5 6 (58856783884585) false = box30300_15_gram26_left := by decide +kernel

private def box30300_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram26_run0 0 0 5 6 (58856783884585) true).map Grid.toRows)
private def box30300_15_gram26_right : Option (Grid 12) := box30300_15_gram26_rightRows.map Grid.ofRows
private theorem box30300_15_gram26_right_eq : splitChild? row30300Orientation.signs box30300_15_gram26_run0 0 0 5 6 (58856783884585) true = box30300_15_gram26_right := by decide +kernel

private def box30300_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram26_left.bind (run row30300Orientation.signs 32 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7ba6193b6b1639051b3a7ba615061a195a985b365a365a964506260329361536131203210b598b496b196a685b16531652165619498648564a654965453625361))).map Grid.toRows)
private def box30300_15_gram27_run0 : Option (Grid 12) := box30300_15_gram27_run0Rows.map Grid.ofRows
private theorem box30300_15_gram27_run0_eq : (box30300_15_gram26_left.bind (run row30300Orientation.signs 32 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7ba6193b6b1639051b3a7ba615061a195a985b365a365a964506260329361536131203210b598b496b196a685b16531652165619498648564a654965453625361)) = box30300_15_gram27_run0 := by decide +kernel

private def box30300_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram27_run0.bind (run row30300Orientation.signs 32 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7))).map Grid.toRows)
private def box30300_15_gram27_run32 : Option (Grid 12) := box30300_15_gram27_run32Rows.map Grid.ofRows
private theorem box30300_15_gram27_run32_eq : (box30300_15_gram27_run0.bind (run row30300Orientation.signs 32 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7)) = box30300_15_gram27_run32 := by decide +kernel

private def box30300_15_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram27_run32.bind (run row30300Orientation.signs 28 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194))).map Grid.toRows)
private def box30300_15_gram27_run64 : Option (Grid 12) := box30300_15_gram27_run64Rows.map Grid.ofRows
private theorem box30300_15_gram27_run64_eq : (box30300_15_gram27_run32.bind (run row30300Orientation.signs 28 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194)) = box30300_15_gram27_run64 := by decide +kernel

private theorem box30300_15_gram27_run : box30300_15_gram26_left.bind (run row30300Orientation.signs 92 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7ba6193b6b1639051b3a7ba615061a195a985b365a365a964506260329361536131203210b598b496b196a685b16531652165619498648564a654965453625361) = box30300_15_gram27_run64 :=
  run_from_eq row30300Orientation.signs 32 60 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7ba6193b6b1639051b3a7ba615061a195a985b365a365a964506260329361536131203210b598b496b196a685b16531652165619498648564a654965453625361 box30300_15_gram27_run0_eq (run_from_eq row30300Orientation.signs 32 28 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7 box30300_15_gram27_run32_eq (box30300_15_gram27_run64_eq))

def box30300_15_gram27 : Tree 12 := .close 92 0xa398a3b793b6a9b5ba95b365a365986496b3b593b563536263b1ba7193615361a98071303120b3a791b6b19663b5a36531652165a0656194986496b370b38093a073b163716376b163b1ba61713093b853a8a3b7b3a7b19470b3b163ba61b361b098b3a7b4658093b563b16393b8a3b7b3a7ba61b163b3a7ba6193b6b1639051b3a7ba615061a195a985b365a365a964506260329361536131203210b598b496b196a685b16531652165619498648564a654965453625361
private theorem box30300_15_gram27_checked : box30300_15_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram27_run (by decide +kernel)

private def box30300_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram26_right.bind (run row30300Orientation.signs 9 0xa961a36174b6b496a685b1658564a6549654))).map Grid.toRows)
private def box30300_15_gram28_run0 : Option (Grid 12) := box30300_15_gram28_run0Rows.map Grid.ofRows
private theorem box30300_15_gram28_run0_eq : (box30300_15_gram26_right.bind (run row30300Orientation.signs 9 0xa961a36174b6b496a685b1658564a6549654)) = box30300_15_gram28_run0 := by decide +kernel

private theorem box30300_15_gram28_run : box30300_15_gram26_right.bind (run row30300Orientation.signs 9 0xa961a36174b6b496a685b1658564a6549654) = box30300_15_gram28_run0 :=
  box30300_15_gram28_run0_eq

private def box30300_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram28_run0 0 0 4 5 (96766540057457) false).map Grid.toRows)
private def box30300_15_gram28_left : Option (Grid 12) := box30300_15_gram28_leftRows.map Grid.ofRows
private theorem box30300_15_gram28_left_eq : splitChild? row30300Orientation.signs box30300_15_gram28_run0 0 0 4 5 (96766540057457) false = box30300_15_gram28_left := by decide +kernel

private def box30300_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram28_run0 0 0 4 5 (96766540057457) true).map Grid.toRows)
private def box30300_15_gram28_right : Option (Grid 12) := box30300_15_gram28_rightRows.map Grid.ofRows
private theorem box30300_15_gram28_right_eq : splitChild? row30300Orientation.signs box30300_15_gram28_run0 0 0 4 5 (96766540057457) true = box30300_15_gram28_right := by decide +kernel

private def box30300_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram28_left.bind (run row30300Orientation.signs 27 0xa63163b993b831b8a3b7b3a79385ba61b361a36193613120b19831a6b896b196a195a985a68581652165619498648564a95496549154))).map Grid.toRows)
private def box30300_15_gram29_run0 : Option (Grid 12) := box30300_15_gram29_run0Rows.map Grid.ofRows
private theorem box30300_15_gram29_run0_eq : (box30300_15_gram28_left.bind (run row30300Orientation.signs 27 0xa63163b993b831b8a3b7b3a79385ba61b361a36193613120b19831a6b896b196a195a985a68581652165619498648564a95496549154)) = box30300_15_gram29_run0 := by decide +kernel

private theorem box30300_15_gram29_run : box30300_15_gram28_left.bind (run row30300Orientation.signs 27 0xa63163b993b831b8a3b7b3a79385ba61b361a36193613120b19831a6b896b196a195a985a68581652165619498648564a95496549154) = box30300_15_gram29_run0 :=
  box30300_15_gram29_run0_eq

def box30300_15_gram29 : Tree 12 := .close 27 0xa63163b993b831b8a3b7b3a79385ba61b361a36193613120b19831a6b896b196a195a985a68581652165619498648564a95496549154
private theorem box30300_15_gram29_checked : box30300_15_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram29_run (by decide +kernel)

private def box30300_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram28_right.bind (run row30300Orientation.signs 32 0x318663b56385b59381939361536193b831b863a853a8a3b793b7b3a7b3859732ba61a3619361536131203210b598b896b196a195a985a685938581653165216572a4619498648564a954a6549654a25492549154))).map Grid.toRows)
private def box30300_15_gram30_run0 : Option (Grid 12) := box30300_15_gram30_run0Rows.map Grid.ofRows
private theorem box30300_15_gram30_run0_eq : (box30300_15_gram28_right.bind (run row30300Orientation.signs 32 0x318663b56385b59381939361536193b831b863a853a8a3b793b7b3a7b3859732ba61a3619361536131203210b598b896b196a195a985a685938581653165216572a4619498648564a954a6549654a25492549154)) = box30300_15_gram30_run0 := by decide +kernel

private def box30300_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram30_run0.bind (run row30300Orientation.signs 10 0x318663b56385b59381939361536193b831b863a8))).map Grid.toRows)
private def box30300_15_gram30_run32 : Option (Grid 12) := box30300_15_gram30_run32Rows.map Grid.ofRows
private theorem box30300_15_gram30_run32_eq : (box30300_15_gram30_run0.bind (run row30300Orientation.signs 10 0x318663b56385b59381939361536193b831b863a8)) = box30300_15_gram30_run32 := by decide +kernel

private theorem box30300_15_gram30_run : box30300_15_gram28_right.bind (run row30300Orientation.signs 42 0x318663b56385b59381939361536193b831b863a853a8a3b793b7b3a7b3859732ba61a3619361536131203210b598b896b196a195a985a685938581653165216572a4619498648564a954a6549654a25492549154) = box30300_15_gram30_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x318663b56385b59381939361536193b831b863a853a8a3b793b7b3a7b3859732ba61a3619361536131203210b598b896b196a195a985a685938581653165216572a4619498648564a954a6549654a25492549154 box30300_15_gram30_run0_eq (box30300_15_gram30_run32_eq)

def box30300_15_gram30 : Tree 12 := .close 42 0x318663b56385b59381939361536193b831b863a853a8a3b793b7b3a7b3859732ba61a3619361536131203210b598b896b196a195a985a685938581653165216572a4619498648564a954a6549654a25492549154
private theorem box30300_15_gram30_checked : box30300_15_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram30_run (by decide +kernel)

def box30300_15_gram28 : Tree 12 := .split 9 0xa961a36174b6b496a685b1658564a6549654 4 5 (96766540057457) box30300_15_gram29 box30300_15_gram30
private theorem box30300_15_gram28_checked : box30300_15_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram28_run box30300_15_gram28_left_eq box30300_15_gram28_right_eq box30300_15_gram29_checked box30300_15_gram30_checked

def box30300_15_gram26 : Tree 12 := .split 16 0x3120316521652154426521949386538642868265b59461948564a95496549154 5 6 (58856783884585) box30300_15_gram27 box30300_15_gram28
private theorem box30300_15_gram26_checked : box30300_15_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram26_run box30300_15_gram26_left_eq box30300_15_gram26_right_eq box30300_15_gram27_checked box30300_15_gram28_checked

private def box30300_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram25_right.bind (run row30300Orientation.signs 10 0x53205061605193b8b59461949654a25491545042))).map Grid.toRows)
private def box30300_15_gram31_run0 : Option (Grid 12) := box30300_15_gram31_run0Rows.map Grid.ofRows
private theorem box30300_15_gram31_run0_eq : (box30300_15_gram25_right.bind (run row30300Orientation.signs 10 0x53205061605193b8b59461949654a25491545042)) = box30300_15_gram31_run0 := by decide +kernel

private theorem box30300_15_gram31_run : box30300_15_gram25_right.bind (run row30300Orientation.signs 10 0x53205061605193b8b59461949654a25491545042) = box30300_15_gram31_run0 :=
  box30300_15_gram31_run0_eq

private def box30300_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram31_run0 0 0 5 6 (58856783884585) false).map Grid.toRows)
private def box30300_15_gram31_left : Option (Grid 12) := box30300_15_gram31_leftRows.map Grid.ofRows
private theorem box30300_15_gram31_left_eq : splitChild? row30300Orientation.signs box30300_15_gram31_run0 0 0 5 6 (58856783884585) false = box30300_15_gram31_left := by decide +kernel

private def box30300_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram31_run0 0 0 5 6 (58856783884585) true).map Grid.toRows)
private def box30300_15_gram31_right : Option (Grid 12) := box30300_15_gram31_rightRows.map Grid.ofRows
private theorem box30300_15_gram31_right_eq : splitChild? row30300Orientation.signs box30300_15_gram31_run0 0 0 5 6 (58856783884585) true = box30300_15_gram31_right := by decide +kernel

private def box30300_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram31_left.bind (run row30300Orientation.signs 32 0x809393b7b3767465716376b1976190517196b3657163a05276b1976163857163506276b193615361506163853165716360325361713031203210b598a26531652165b1947063605253615061b496218676a5a685b4658265b1658165316561949864856496545362))).map Grid.toRows)
private def box30300_15_gram32_run0 : Option (Grid 12) := box30300_15_gram32_run0Rows.map Grid.ofRows
private theorem box30300_15_gram32_run0_eq : (box30300_15_gram31_left.bind (run row30300Orientation.signs 32 0x809393b7b3767465716376b1976190517196b3657163a05276b1976163857163506276b193615361506163853165716360325361713031203210b598a26531652165b1947063605253615061b496218676a5a685b4658265b1658165316561949864856496545362)) = box30300_15_gram32_run0 := by decide +kernel

private def box30300_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram32_run0.bind (run row30300Orientation.signs 20 0x809393b7b3767465716376b1976190517196b3657163a05276b1976163857163506276b193615361))).map Grid.toRows)
private def box30300_15_gram32_run32 : Option (Grid 12) := box30300_15_gram32_run32Rows.map Grid.ofRows
private theorem box30300_15_gram32_run32_eq : (box30300_15_gram32_run0.bind (run row30300Orientation.signs 20 0x809393b7b3767465716376b1976190517196b3657163a05276b1976163857163506276b193615361)) = box30300_15_gram32_run32 := by decide +kernel

private theorem box30300_15_gram32_run : box30300_15_gram31_left.bind (run row30300Orientation.signs 52 0x809393b7b3767465716376b1976190517196b3657163a05276b1976163857163506276b193615361506163853165716360325361713031203210b598a26531652165b1947063605253615061b496218676a5a685b4658265b1658165316561949864856496545362) = box30300_15_gram32_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x809393b7b3767465716376b1976190517196b3657163a05276b1976163857163506276b193615361506163853165716360325361713031203210b598a26531652165b1947063605253615061b496218676a5a685b4658265b1658165316561949864856496545362 box30300_15_gram32_run0_eq (box30300_15_gram32_run32_eq)

private def box30300_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram32_run32 0 0 4 5 (107057335150358) false).map Grid.toRows)
private def box30300_15_gram32_left : Option (Grid 12) := box30300_15_gram32_leftRows.map Grid.ofRows
private theorem box30300_15_gram32_left_eq : splitChild? row30300Orientation.signs box30300_15_gram32_run32 0 0 4 5 (107057335150358) false = box30300_15_gram32_left := by decide +kernel

private def box30300_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram32_run32 0 0 4 5 (107057335150358) true).map Grid.toRows)
private def box30300_15_gram32_right : Option (Grid 12) := box30300_15_gram32_rightRows.map Grid.ofRows
private theorem box30300_15_gram32_right_eq : splitChild? row30300Orientation.signs box30300_15_gram32_run32 0 0 4 5 (107057335150358) true = box30300_15_gram32_right := by decide +kernel

private def box30300_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram32_left.bind (run row30300Orientation.signs 32 0x31b6b376b1766385b36571a4716376b176a174a15361312074b9b598b198b896b496b1967196a195a985a6856385816531652165619498648564a95496549154a980))).map Grid.toRows)
private def box30300_15_gram33_run0 : Option (Grid 12) := box30300_15_gram33_run0Rows.map Grid.ofRows
private theorem box30300_15_gram33_run0_eq : (box30300_15_gram32_left.bind (run row30300Orientation.signs 32 0x31b6b376b1766385b36571a4716376b176a174a15361312074b9b598b198b896b496b1967196a195a985a6856385816531652165619498648564a95496549154a980)) = box30300_15_gram33_run0 := by decide +kernel

private def box30300_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram33_run0.bind (run row30300Orientation.signs 1 0x31b6))).map Grid.toRows)
private def box30300_15_gram33_run32 : Option (Grid 12) := box30300_15_gram33_run32Rows.map Grid.ofRows
private theorem box30300_15_gram33_run32_eq : (box30300_15_gram33_run0.bind (run row30300Orientation.signs 1 0x31b6)) = box30300_15_gram33_run32 := by decide +kernel

private theorem box30300_15_gram33_run : box30300_15_gram32_left.bind (run row30300Orientation.signs 33 0x31b6b376b1766385b36571a4716376b176a174a15361312074b9b598b198b896b496b1967196a195a985a6856385816531652165619498648564a95496549154a980) = box30300_15_gram33_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0x31b6b376b1766385b36571a4716376b176a174a15361312074b9b598b198b896b496b1967196a195a985a6856385816531652165619498648564a95496549154a980 box30300_15_gram33_run0_eq (box30300_15_gram33_run32_eq)

def box30300_15_gram33 : Tree 12 := .close 33 0x31b6b376b1766385b36571a4716376b176a174a15361312074b9b598b198b896b496b1967196a195a985a6856385816531652165619498648564a95496549154a980
private theorem box30300_15_gram33_checked : box30300_15_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram33_run (by decide +kernel)

private def box30300_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram32_right.bind (run row30300Orientation.signs 21 0x619797b671a697a57563716376b176a1b1967196a195a985a6856385619498648564a95496549154a980))).map Grid.toRows)
private def box30300_15_gram34_run0 : Option (Grid 12) := box30300_15_gram34_run0Rows.map Grid.ofRows
private theorem box30300_15_gram34_run0_eq : (box30300_15_gram32_right.bind (run row30300Orientation.signs 21 0x619797b671a697a57563716376b176a1b1967196a195a985a6856385619498648564a95496549154a980)) = box30300_15_gram34_run0 := by decide +kernel

private theorem box30300_15_gram34_run : box30300_15_gram32_right.bind (run row30300Orientation.signs 21 0x619797b671a697a57563716376b176a1b1967196a195a985a6856385619498648564a95496549154a980) = box30300_15_gram34_run0 :=
  box30300_15_gram34_run0_eq

def box30300_15_gram34 : Tree 12 := .close 21 0x619797b671a697a57563716376b176a1b1967196a195a985a6856385619498648564a95496549154a980
private theorem box30300_15_gram34_checked : box30300_15_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram34_run (by decide +kernel)

def box30300_15_gram32 : Tree 12 := .split 52 0x809393b7b3767465716376b1976190517196b3657163a05276b1976163857163506276b193615361506163853165716360325361713031203210b598a26531652165b1947063605253615061b496218676a5a685b4658265b1658165316561949864856496545362 4 5 (107057335150358) box30300_15_gram33 box30300_15_gram34
private theorem box30300_15_gram32_checked : box30300_15_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box30300_15_gram32_run box30300_15_gram32_left_eq box30300_15_gram32_right_eq box30300_15_gram33_checked box30300_15_gram34_checked

private def box30300_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram31_right.bind (run row30300Orientation.signs 32 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052973253619251932150213120321042653165216572a45361b59874b6b496b1964286218676a5a6859385b46574658265b16581653165619498648564a6549654))).map Grid.toRows)
private def box30300_15_gram35_run0 : Option (Grid 12) := box30300_15_gram35_run0Rows.map Grid.ofRows
private theorem box30300_15_gram35_run0_eq : (box30300_15_gram31_right.bind (run row30300Orientation.signs 32 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052973253619251932150213120321042653165216572a45361b59874b6b496b1964286218676a5a6859385b46574658265b16581653165619498648564a6549654)) = box30300_15_gram35_run0 := by decide +kernel

private def box30300_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram35_run0.bind (run row30300Orientation.signs 32 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052))).map Grid.toRows)
private def box30300_15_gram35_run32 : Option (Grid 12) := box30300_15_gram35_run32Rows.map Grid.ofRows
private theorem box30300_15_gram35_run32_eq : (box30300_15_gram35_run0.bind (run row30300Orientation.signs 32 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052)) = box30300_15_gram35_run32 := by decide +kernel

private def box30300_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram35_run32.bind (run row30300Orientation.signs 5 0x87b974b993b772a47183))).map Grid.toRows)
private def box30300_15_gram35_run64 : Option (Grid 12) := box30300_15_gram35_run64Rows.map Grid.ofRows
private theorem box30300_15_gram35_run64_eq : (box30300_15_gram35_run32.bind (run row30300Orientation.signs 5 0x87b974b993b772a47183)) = box30300_15_gram35_run64 := by decide +kernel

private theorem box30300_15_gram35_run : box30300_15_gram31_right.bind (run row30300Orientation.signs 69 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052973253619251932150213120321042653165216572a45361b59874b6b496b1964286218676a5a6859385b46574658265b16581653165619498648564a6549654) = box30300_15_gram35_run64 :=
  run_from_eq row30300Orientation.signs 32 37 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052973253619251932150213120321042653165216572a45361b59874b6b496b1964286218676a5a6859385b46574658265b16581653165619498648564a6549654 box30300_15_gram35_run0_eq (run_from_eq row30300Orientation.signs 32 5 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052 box30300_15_gram35_run32_eq (box30300_15_gram35_run64_eq))

private def box30300_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram35_run64 0 0 4 5 (107057335150358) false).map Grid.toRows)
private def box30300_15_gram35_left : Option (Grid 12) := box30300_15_gram35_leftRows.map Grid.ofRows
private theorem box30300_15_gram35_left_eq : splitChild? row30300Orientation.signs box30300_15_gram35_run64 0 0 4 5 (107057335150358) false = box30300_15_gram35_left := by decide +kernel

private def box30300_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_15_gram35_run64 0 0 4 5 (107057335150358) true).map Grid.toRows)
private def box30300_15_gram35_right : Option (Grid 12) := box30300_15_gram35_rightRows.map Grid.ofRows
private theorem box30300_15_gram35_right_eq : splitChild? row30300Orientation.signs box30300_15_gram35_run64 0 0 4 5 (107057335150358) true = box30300_15_gram35_right := by decide +kernel

private def box30300_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram35_left.bind (run row30300Orientation.signs 32 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183973276b1a961936153613120321087b953a8b59893b7b896b496b196a685b385638581653165216572a4619498648564a95496549254915471837163973276b1))).map Grid.toRows)
private def box30300_15_gram36_run0 : Option (Grid 12) := box30300_15_gram36_run0Rows.map Grid.ofRows
private theorem box30300_15_gram36_run0_eq : (box30300_15_gram35_left.bind (run row30300Orientation.signs 32 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183973276b1a961936153613120321087b953a8b59893b7b896b496b196a685b385638581653165216572a4619498648564a95496549254915471837163973276b1)) = box30300_15_gram36_run0 := by decide +kernel

private def box30300_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram36_run0.bind (run row30300Orientation.signs 32 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183))).map Grid.toRows)
private def box30300_15_gram36_run32 : Option (Grid 12) := box30300_15_gram36_run32Rows.map Grid.ofRows
private theorem box30300_15_gram36_run32_eq : (box30300_15_gram36_run0.bind (run row30300Orientation.signs 32 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183)) = box30300_15_gram36_run32 := by decide +kernel

private def box30300_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram36_run32.bind (run row30300Orientation.signs 19 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b1))).map Grid.toRows)
private def box30300_15_gram36_run64 : Option (Grid 12) := box30300_15_gram36_run64Rows.map Grid.ofRows
private theorem box30300_15_gram36_run64_eq : (box30300_15_gram36_run32.bind (run row30300Orientation.signs 19 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b1)) = box30300_15_gram36_run64 := by decide +kernel

private theorem box30300_15_gram36_run : box30300_15_gram35_left.bind (run row30300Orientation.signs 83 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183973276b1a961936153613120321087b953a8b59893b7b896b496b196a685b385638581653165216572a4619498648564a95496549254915471837163973276b1) = box30300_15_gram36_run64 :=
  run_from_eq row30300Orientation.signs 32 51 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183973276b1a961936153613120321087b953a8b59893b7b896b496b196a685b385638581653165216572a4619498648564a95496549254915471837163973276b1 box30300_15_gram36_run0_eq (run_from_eq row30300Orientation.signs 32 19 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183 box30300_15_gram36_run32_eq (box30300_15_gram36_run64_eq))

def box30300_15_gram36 : Tree 12 := .close 83 0x219797b672b621b6b276b17697a5b2a592a572a57195a26575a47563726371633192a6b176b176a174a1ba719761536174b963a85398319893b7b3a77196a48697a5a19575637163a6b176b1ba71ba61b361a361a94132107196a195a98563853165b1947183973276b1a961936153613120321087b953a8b59893b7b896b496b196a685b385638581653165216572a4619498648564a95496549254915471837163973276b1
private theorem box30300_15_gram36_checked : box30300_15_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box30300_15_gram36_run (by decide +kernel)

private def box30300_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram35_right.bind (run row30300Orientation.signs 32 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954925481547183973276b1a961936153613120321087b9b59893b7b896b496b196a685b3856385b465426581653165216572a46194986485649654a25492549154))).map Grid.toRows)
private def box30300_15_gram37_run0 : Option (Grid 12) := box30300_15_gram37_run0Rows.map Grid.ofRows
private theorem box30300_15_gram37_run0_eq : (box30300_15_gram35_right.bind (run row30300Orientation.signs 32 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954925481547183973276b1a961936153613120321087b9b59893b7b896b496b196a685b3856385b465426581653165216572a46194986485649654a25492549154)) = box30300_15_gram37_run0 := by decide +kernel

private def box30300_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram37_run0.bind (run row30300Orientation.signs 32 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954))).map Grid.toRows)
private def box30300_15_gram37_run32 : Option (Grid 12) := box30300_15_gram37_run32Rows.map Grid.ofRows
private theorem box30300_15_gram37_run32_eq : (box30300_15_gram37_run0.bind (run row30300Orientation.signs 32 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954)) = box30300_15_gram37_run32 := by decide +kernel

private def box30300_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram37_run32.bind (run row30300Orientation.signs 32 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263))).map Grid.toRows)
private def box30300_15_gram37_run64 : Option (Grid 12) := box30300_15_gram37_run64Rows.map Grid.ofRows
private theorem box30300_15_gram37_run64_eq : (box30300_15_gram37_run32.bind (run row30300Orientation.signs 32 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263)) = box30300_15_gram37_run64 := by decide +kernel

private def box30300_15_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_15_gram37_run64.bind (run row30300Orientation.signs 1 0xa176))).map Grid.toRows)
private def box30300_15_gram37_run96 : Option (Grid 12) := box30300_15_gram37_run96Rows.map Grid.ofRows
private theorem box30300_15_gram37_run96_eq : (box30300_15_gram37_run64.bind (run row30300Orientation.signs 1 0xa176)) = box30300_15_gram37_run96 := by decide +kernel

private theorem box30300_15_gram37_run : box30300_15_gram35_right.bind (run row30300Orientation.signs 97 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954925481547183973276b1a961936153613120321087b9b59893b7b896b496b196a685b3856385b465426581653165216572a46194986485649654a25492549154) = box30300_15_gram37_run96 :=
  run_from_eq row30300Orientation.signs 32 65 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954925481547183973276b1a961936153613120321087b9b59893b7b896b496b196a685b3856385b465426581653165216572a46194986485649654a25492549154 box30300_15_gram37_run0_eq (run_from_eq row30300Orientation.signs 32 33 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954 box30300_15_gram37_run32_eq (run_from_eq row30300Orientation.signs 32 1 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263 box30300_15_gram37_run64_eq (box30300_15_gram37_run96_eq)))

def box30300_15_gram37 : Tree 12 := .close 97 0xa17676a5a195a985a685a97575a48593756371639372536276b174a19361321085ba74b963a8539893b772b621b67196a486b376b27631766385b865b365b2657263a352a6b176b1ba7197613210b59863985398319893b77196b376a195b3856385b865716376b1a96193615361b5987196a1956385b865a2653165b1942194a954925481547183973276b1a961936153613120321087b9b59893b7b896b496b196a685b3856385b465426581653165216572a46194986485649654a25492549154
private theorem box30300_15_gram37_checked : box30300_15_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box30300_15_gram37_run (by decide +kernel)

def box30300_15_gram35 : Tree 12 := .split 69 0x87b974b993b772a4718371639732743276b187b974b972a471639732743274b972b6b385a365b26572a4439293429732936153617130321074b9b298b3654365316572a4925470636052973253619251932150213120321042653165216572a45361b59874b6b496b1964286218676a5a6859385b46574658265b16581653165619498648564a6549654 4 5 (107057335150358) box30300_15_gram36 box30300_15_gram37
private theorem box30300_15_gram35_checked : box30300_15_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram35_run box30300_15_gram35_left_eq box30300_15_gram35_right_eq box30300_15_gram36_checked box30300_15_gram37_checked

def box30300_15_gram31 : Tree 12 := .split 10 0x53205061605193b8b59461949654a25491545042 5 6 (58856783884585) box30300_15_gram32 box30300_15_gram35
private theorem box30300_15_gram31_checked : box30300_15_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram31_run box30300_15_gram31_left_eq box30300_15_gram31_right_eq box30300_15_gram32_checked box30300_15_gram35_checked

def box30300_15_gram25 : Tree 12 := .split 2 0x96516154 4 5 (101911937603908) box30300_15_gram26 box30300_15_gram31
theorem box30300_15_gram25_checked : box30300_15_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box30300_15_gram25_run box30300_15_gram25_left_eq box30300_15_gram25_right_eq box30300_15_gram26_checked box30300_15_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
