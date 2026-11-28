module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram38_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_7_gram48_run0 : Option (Grid 12) := box30300_7_gram48_run0Rows.map Grid.ofRows
private theorem box30300_7_gram48_run0_eq : (box30300_7_gram38_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_7_gram48_run0 := by decide +kernel

private theorem box30300_7_gram48_run : box30300_7_gram38_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_7_gram48_run0 :=
  box30300_7_gram48_run0_eq

private def box30300_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram48_run0 0 0 4 5 (102345187875803) false).map Grid.toRows)
private def box30300_7_gram48_left : Option (Grid 12) := box30300_7_gram48_leftRows.map Grid.ofRows
private theorem box30300_7_gram48_left_eq : splitChild? row30300Orientation.signs box30300_7_gram48_run0 0 0 4 5 (102345187875803) false = box30300_7_gram48_left := by decide +kernel

private def box30300_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram48_run0 0 0 4 5 (102345187875803) true).map Grid.toRows)
private def box30300_7_gram48_right : Option (Grid 12) := box30300_7_gram48_rightRows.map Grid.ofRows
private theorem box30300_7_gram48_right_eq : splitChild? row30300Orientation.signs box30300_7_gram48_run0 0 0 4 5 (102345187875803) true = box30300_7_gram48_right := by decide +kernel

private def box30300_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram48_left.bind (run row30300Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30300_7_gram49_run0 : Option (Grid 12) := box30300_7_gram49_run0Rows.map Grid.ofRows
private theorem box30300_7_gram49_run0_eq : (box30300_7_gram48_left.bind (run row30300Orientation.signs 2 0xb1949154)) = box30300_7_gram49_run0 := by decide +kernel

private theorem box30300_7_gram49_run : box30300_7_gram48_left.bind (run row30300Orientation.signs 2 0xb1949154) = box30300_7_gram49_run0 :=
  box30300_7_gram49_run0_eq

private def box30300_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram49_run0 0 0 5 6 (95364876094460) false).map Grid.toRows)
private def box30300_7_gram49_left : Option (Grid 12) := box30300_7_gram49_leftRows.map Grid.ofRows
private theorem box30300_7_gram49_left_eq : splitChild? row30300Orientation.signs box30300_7_gram49_run0 0 0 5 6 (95364876094460) false = box30300_7_gram49_left := by decide +kernel

private def box30300_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram49_run0 0 0 5 6 (95364876094460) true).map Grid.toRows)
private def box30300_7_gram49_right : Option (Grid 12) := box30300_7_gram49_rightRows.map Grid.ofRows
private theorem box30300_7_gram49_right_eq : splitChild? row30300Orientation.signs box30300_7_gram49_run0 0 0 5 6 (95364876094460) true = box30300_7_gram49_right := by decide +kernel

private def box30300_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram49_left.bind (run row30300Orientation.signs 23 0xa195a6b19361532032103165a954a942532093b853a8a254b361a36196515021312074654265b165216585646154))).map Grid.toRows)
private def box30300_7_gram50_run0 : Option (Grid 12) := box30300_7_gram50_run0Rows.map Grid.ofRows
private theorem box30300_7_gram50_run0_eq : (box30300_7_gram49_left.bind (run row30300Orientation.signs 23 0xa195a6b19361532032103165a954a942532093b853a8a254b361a36196515021312074654265b165216585646154)) = box30300_7_gram50_run0 := by decide +kernel

private theorem box30300_7_gram50_run : box30300_7_gram49_left.bind (run row30300Orientation.signs 23 0xa195a6b19361532032103165a954a942532093b853a8a254b361a36196515021312074654265b165216585646154) = box30300_7_gram50_run0 :=
  box30300_7_gram50_run0_eq

private def box30300_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram50_run0 0 0 4 5 (96545288847015) false).map Grid.toRows)
private def box30300_7_gram50_left : Option (Grid 12) := box30300_7_gram50_leftRows.map Grid.ofRows
private theorem box30300_7_gram50_left_eq : splitChild? row30300Orientation.signs box30300_7_gram50_run0 0 0 4 5 (96545288847015) false = box30300_7_gram50_left := by decide +kernel

private def box30300_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram50_run0 0 0 4 5 (96545288847015) true).map Grid.toRows)
private def box30300_7_gram50_right : Option (Grid 12) := box30300_7_gram50_rightRows.map Grid.ofRows
private theorem box30300_7_gram50_right_eq : splitChild? row30300Orientation.signs box30300_7_gram50_run0 0 0 4 5 (96545288847015) true = box30300_7_gram50_right := by decide +kernel

private def box30300_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram50_left.bind (run row30300Orientation.signs 32 0x3120329893b7b3a797b5b385a365316575a4925474a34382536263524352ba61a3613120321053a8b598439831a6a195a685826542652165b194619498648564a95496549154a361))).map Grid.toRows)
private def box30300_7_gram51_run0 : Option (Grid 12) := box30300_7_gram51_run0Rows.map Grid.ofRows
private theorem box30300_7_gram51_run0_eq : (box30300_7_gram50_left.bind (run row30300Orientation.signs 32 0x3120329893b7b3a797b5b385a365316575a4925474a34382536263524352ba61a3613120321053a8b598439831a6a195a685826542652165b194619498648564a95496549154a361)) = box30300_7_gram51_run0 := by decide +kernel

private def box30300_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram51_run0.bind (run row30300Orientation.signs 4 0x3120329893b7b3a7))).map Grid.toRows)
private def box30300_7_gram51_run32 : Option (Grid 12) := box30300_7_gram51_run32Rows.map Grid.ofRows
private theorem box30300_7_gram51_run32_eq : (box30300_7_gram51_run0.bind (run row30300Orientation.signs 4 0x3120329893b7b3a7)) = box30300_7_gram51_run32 := by decide +kernel

private theorem box30300_7_gram51_run : box30300_7_gram50_left.bind (run row30300Orientation.signs 36 0x3120329893b7b3a797b5b385a365316575a4925474a34382536263524352ba61a3613120321053a8b598439831a6a195a685826542652165b194619498648564a95496549154a361) = box30300_7_gram51_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x3120329893b7b3a797b5b385a365316575a4925474a34382536263524352ba61a3613120321053a8b598439831a6a195a685826542652165b194619498648564a95496549154a361 box30300_7_gram51_run0_eq (box30300_7_gram51_run32_eq)

def box30300_7_gram51 : Tree 12 := .close 36 0x3120329893b7b3a797b5b385a365316575a4925474a34382536263524352ba61a3613120321053a8b598439831a6a195a685826542652165b194619498648564a95496549154a361
private theorem box30300_7_gram51_checked : box30300_7_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram51_run (by decide +kernel)

private def box30300_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram50_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732a6b19361321063a893b7b3a772b697b5a195b385316572a4a25492548154a6b1a3615361312075ba53a8b598b298746582654265816531652165b194619498648564a654965492549154a6b1ba61a361))).map Grid.toRows)
private def box30300_7_gram52_run0 : Option (Grid 12) := box30300_7_gram52_run0Rows.map Grid.ofRows
private theorem box30300_7_gram52_run0_eq : (box30300_7_gram50_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732a6b19361321063a893b7b3a772b697b5a195b385316572a4a25492548154a6b1a3615361312075ba53a8b598b298746582654265816531652165b194619498648564a654965492549154a6b1ba61a361)) = box30300_7_gram52_run0 := by decide +kernel

private def box30300_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram52_run0.bind (run row30300Orientation.signs 17 0x32103298319893b7b3a7b385a36553629732a6b19361321063a893b7b3a772b697b5))).map Grid.toRows)
private def box30300_7_gram52_run32 : Option (Grid 12) := box30300_7_gram52_run32Rows.map Grid.ofRows
private theorem box30300_7_gram52_run32_eq : (box30300_7_gram52_run0.bind (run row30300Orientation.signs 17 0x32103298319893b7b3a7b385a36553629732a6b19361321063a893b7b3a772b697b5)) = box30300_7_gram52_run32 := by decide +kernel

private theorem box30300_7_gram52_run : box30300_7_gram50_right.bind (run row30300Orientation.signs 49 0x32103298319893b7b3a7b385a36553629732a6b19361321063a893b7b3a772b697b5a195b385316572a4a25492548154a6b1a3615361312075ba53a8b598b298746582654265816531652165b194619498648564a654965492549154a6b1ba61a361) = box30300_7_gram52_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x32103298319893b7b3a7b385a36553629732a6b19361321063a893b7b3a772b697b5a195b385316572a4a25492548154a6b1a3615361312075ba53a8b598b298746582654265816531652165b194619498648564a654965492549154a6b1ba61a361 box30300_7_gram52_run0_eq (box30300_7_gram52_run32_eq)

def box30300_7_gram52 : Tree 12 := .close 49 0x32103298319893b7b3a7b385a36553629732a6b19361321063a893b7b3a772b697b5a195b385316572a4a25492548154a6b1a3615361312075ba53a8b598b298746582654265816531652165b194619498648564a654965492549154a6b1ba61a361
private theorem box30300_7_gram52_checked : box30300_7_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram52_run (by decide +kernel)

def box30300_7_gram50 : Tree 12 := .split 23 0xa195a6b19361532032103165a954a942532093b853a8a254b361a36196515021312074654265b165216585646154 4 5 (96545288847015) box30300_7_gram51 box30300_7_gram52
private theorem box30300_7_gram50_checked : box30300_7_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram50_run box30300_7_gram50_left_eq box30300_7_gram50_right_eq box30300_7_gram51_checked box30300_7_gram52_checked

private def box30300_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram49_right.bind (run row30300Orientation.signs 22 0xa942a265a6b1b361312075ba42b6b2652165b594b194618481548196b286b4658265b165ba648564a6549654))).map Grid.toRows)
private def box30300_7_gram53_run0 : Option (Grid 12) := box30300_7_gram53_run0Rows.map Grid.ofRows
private theorem box30300_7_gram53_run0_eq : (box30300_7_gram49_right.bind (run row30300Orientation.signs 22 0xa942a265a6b1b361312075ba42b6b2652165b594b194618481548196b286b4658265b165ba648564a6549654)) = box30300_7_gram53_run0 := by decide +kernel

private theorem box30300_7_gram53_run : box30300_7_gram49_right.bind (run row30300Orientation.signs 22 0xa942a265a6b1b361312075ba42b6b2652165b594b194618481548196b286b4658265b165ba648564a6549654) = box30300_7_gram53_run0 :=
  box30300_7_gram53_run0_eq

private def box30300_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram53_run0 0 0 4 5 (96545288847015) false).map Grid.toRows)
private def box30300_7_gram53_left : Option (Grid 12) := box30300_7_gram53_leftRows.map Grid.ofRows
private theorem box30300_7_gram53_left_eq : splitChild? row30300Orientation.signs box30300_7_gram53_run0 0 0 4 5 (96545288847015) false = box30300_7_gram53_left := by decide +kernel

private def box30300_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram53_run0 0 0 4 5 (96545288847015) true).map Grid.toRows)
private def box30300_7_gram53_right : Option (Grid 12) := box30300_7_gram53_rightRows.map Grid.ofRows
private theorem box30300_7_gram53_right_eq : splitChild? row30300Orientation.signs box30300_7_gram53_run0 0 0 4 5 (96545288847015) true = box30300_7_gram53_right := by decide +kernel

private def box30300_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram53_left.bind (run row30300Orientation.signs 13 0x936163a8a6b1a361312093b8a1952165b194a954965491546154))).map Grid.toRows)
private def box30300_7_gram54_run0 : Option (Grid 12) := box30300_7_gram54_run0Rows.map Grid.ofRows
private theorem box30300_7_gram54_run0_eq : (box30300_7_gram53_left.bind (run row30300Orientation.signs 13 0x936163a8a6b1a361312093b8a1952165b194a954965491546154)) = box30300_7_gram54_run0 := by decide +kernel

private theorem box30300_7_gram54_run : box30300_7_gram53_left.bind (run row30300Orientation.signs 13 0x936163a8a6b1a361312093b8a1952165b194a954965491546154) = box30300_7_gram54_run0 :=
  box30300_7_gram54_run0_eq

private def box30300_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram54_run0 0 0 5 6 (100666181424580) false).map Grid.toRows)
private def box30300_7_gram54_left : Option (Grid 12) := box30300_7_gram54_leftRows.map Grid.ofRows
private theorem box30300_7_gram54_left_eq : splitChild? row30300Orientation.signs box30300_7_gram54_run0 0 0 5 6 (100666181424580) false = box30300_7_gram54_left := by decide +kernel

private def box30300_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram54_run0 0 0 5 6 (100666181424580) true).map Grid.toRows)
private def box30300_7_gram54_right : Option (Grid 12) := box30300_7_gram54_rightRows.map Grid.ofRows
private theorem box30300_7_gram54_right_eq : splitChild? row30300Orientation.signs box30300_7_gram54_run0 0 0 5 6 (100666181424580) true = box30300_7_gram54_right := by decide +kernel

private def box30300_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram54_left.bind (run row30300Orientation.signs 21 0x3210329893b7b3a797b5b385a365316553619251312053a8b5985398a685826521659864856496546154))).map Grid.toRows)
private def box30300_7_gram55_run0 : Option (Grid 12) := box30300_7_gram55_run0Rows.map Grid.ofRows
private theorem box30300_7_gram55_run0_eq : (box30300_7_gram54_left.bind (run row30300Orientation.signs 21 0x3210329893b7b3a797b5b385a365316553619251312053a8b5985398a685826521659864856496546154)) = box30300_7_gram55_run0 := by decide +kernel

private theorem box30300_7_gram55_run : box30300_7_gram54_left.bind (run row30300Orientation.signs 21 0x3210329893b7b3a797b5b385a365316553619251312053a8b5985398a685826521659864856496546154) = box30300_7_gram55_run0 :=
  box30300_7_gram55_run0_eq

def box30300_7_gram55 : Tree 12 := .close 21 0x3210329893b7b3a797b5b385a365316553619251312053a8b5985398a685826521659864856496546154
private theorem box30300_7_gram55_checked : box30300_7_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram55_run (by decide +kernel)

private def box30300_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram54_right.bind (run row30300Orientation.signs 32 0x3210329893b7b3a73196a395b38553a4986496544382536297329361329096b872a893b7b3a797b5b3854365a265316575a4b594b86498549254a3619361536190619051316075ba63a853a8539872b6b586b46574658265426521658564a6549654615460525061))).map Grid.toRows)
private def box30300_7_gram56_run0 : Option (Grid 12) := box30300_7_gram56_run0Rows.map Grid.ofRows
private theorem box30300_7_gram56_run0_eq : (box30300_7_gram54_right.bind (run row30300Orientation.signs 32 0x3210329893b7b3a73196a395b38553a4986496544382536297329361329096b872a893b7b3a797b5b3854365a265316575a4b594b86498549254a3619361536190619051316075ba63a853a8539872b6b586b46574658265426521658564a6549654615460525061)) = box30300_7_gram56_run0 := by decide +kernel

private def box30300_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram56_run0.bind (run row30300Orientation.signs 20 0x3210329893b7b3a73196a395b38553a4986496544382536297329361329096b872a893b7b3a797b5))).map Grid.toRows)
private def box30300_7_gram56_run32 : Option (Grid 12) := box30300_7_gram56_run32Rows.map Grid.ofRows
private theorem box30300_7_gram56_run32_eq : (box30300_7_gram56_run0.bind (run row30300Orientation.signs 20 0x3210329893b7b3a73196a395b38553a4986496544382536297329361329096b872a893b7b3a797b5)) = box30300_7_gram56_run32 := by decide +kernel

private theorem box30300_7_gram56_run : box30300_7_gram54_right.bind (run row30300Orientation.signs 52 0x3210329893b7b3a73196a395b38553a4986496544382536297329361329096b872a893b7b3a797b5b3854365a265316575a4b594b86498549254a3619361536190619051316075ba63a853a8539872b6b586b46574658265426521658564a6549654615460525061) = box30300_7_gram56_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x3210329893b7b3a73196a395b38553a4986496544382536297329361329096b872a893b7b3a797b5b3854365a265316575a4b594b86498549254a3619361536190619051316075ba63a853a8539872b6b586b46574658265426521658564a6549654615460525061 box30300_7_gram56_run0_eq (box30300_7_gram56_run32_eq)

def box30300_7_gram56 : Tree 12 := .close 52 0x3210329893b7b3a73196a395b38553a4986496544382536297329361329096b872a893b7b3a797b5b3854365a265316575a4b594b86498549254a3619361536190619051316075ba63a853a8539872b6b586b46574658265426521658564a6549654615460525061
private theorem box30300_7_gram56_checked : box30300_7_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram56_run (by decide +kernel)

def box30300_7_gram54 : Tree 12 := .split 13 0x936163a8a6b1a361312093b8a1952165b194a954965491546154 5 6 (100666181424580) box30300_7_gram55 box30300_7_gram56
private theorem box30300_7_gram54_checked : box30300_7_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram53_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram54_run box30300_7_gram54_left_eq box30300_7_gram54_right_eq box30300_7_gram55_checked box30300_7_gram56_checked

private def box30300_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram53_right.bind (run row30300Orientation.signs 32 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184b8649854815460525042a6b176a1ba61b361a361a941312075ba93b642b671a5a195b4657465b26582652165b594b19461848564a954a654965491548154ba61))).map Grid.toRows)
private def box30300_7_gram57_run0 : Option (Grid 12) := box30300_7_gram57_run0Rows.map Grid.ofRows
private theorem box30300_7_gram57_run0_eq : (box30300_7_gram53_right.bind (run row30300Orientation.signs 32 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184b8649854815460525042a6b176a1ba61b361a361a941312075ba93b642b671a5a195b4657465b26582652165b594b19461848564a954a654965491548154ba61)) = box30300_7_gram57_run0 := by decide +kernel

private def box30300_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram57_run0.bind (run row30300Orientation.signs 32 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184))).map Grid.toRows)
private def box30300_7_gram57_run32 : Option (Grid 12) := box30300_7_gram57_run32Rows.map Grid.ofRows
private theorem box30300_7_gram57_run32_eq : (box30300_7_gram57_run0.bind (run row30300Orientation.signs 32 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184)) = box30300_7_gram57_run32 := by decide +kernel

private def box30300_7_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram57_run32.bind (run row30300Orientation.signs 32 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a49254))).map Grid.toRows)
private def box30300_7_gram57_run64 : Option (Grid 12) := box30300_7_gram57_run64Rows.map Grid.ofRows
private theorem box30300_7_gram57_run64_eq : (box30300_7_gram57_run32.bind (run row30300Orientation.signs 32 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a49254)) = box30300_7_gram57_run64 := by decide +kernel

private def box30300_7_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram57_run64.bind (run row30300Orientation.signs 15 0x329772b693a592a532655394769397637263a2434392938243825362a342))).map Grid.toRows)
private def box30300_7_gram57_run96 : Option (Grid 12) := box30300_7_gram57_run96Rows.map Grid.ofRows
private theorem box30300_7_gram57_run96_eq : (box30300_7_gram57_run64.bind (run row30300Orientation.signs 15 0x329772b693a592a532655394769397637263a2434392938243825362a342)) = box30300_7_gram57_run96 := by decide +kernel

private theorem box30300_7_gram57_run : box30300_7_gram53_right.bind (run row30300Orientation.signs 111 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184b8649854815460525042a6b176a1ba61b361a361a941312075ba93b642b671a5a195b4657465b26582652165b594b19461848564a954a654965491548154ba61) = box30300_7_gram57_run96 :=
  run_from_eq row30300Orientation.signs 32 79 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184b8649854815460525042a6b176a1ba61b361a361a941312075ba93b642b671a5a195b4657465b26582652165b594b19461848564a954a654965491548154ba61 box30300_7_gram57_run0_eq (run_from_eq row30300Orientation.signs 32 47 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184 box30300_7_gram57_run32_eq (run_from_eq row30300Orientation.signs 32 15 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a49254 box30300_7_gram57_run64_eq (box30300_7_gram57_run96_eq)))

def box30300_7_gram57 : Tree 12 := .close 111 0x329772b693a592a532655394769397637263a2434392938243825362a342963276b153617130321093b731967096b37671a5a195a2657063438276a19761b3619061a9417130321075ba63a893b731967096b37697b571a5a19575a492547063439260525042a6b176a1ba61b361a3619361906190514051a9415021312075ba96b863a893b742b6b37697b571a5a1957465b265216575a4b594b1946184b8649854815460525042a6b176a1ba61b361a361a941312075ba93b642b671a5a195b4657465b26582652165b594b19461848564a954a654965491548154ba61
private theorem box30300_7_gram57_checked : box30300_7_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram57_run (by decide +kernel)

def box30300_7_gram53 : Tree 12 := .split 22 0xa942a265a6b1b361312075ba42b6b2652165b594b194618481548196b286b4658265b165ba648564a6549654 4 5 (96545288847015) box30300_7_gram54 box30300_7_gram57
private theorem box30300_7_gram53_checked : box30300_7_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram53_run box30300_7_gram53_left_eq box30300_7_gram53_right_eq box30300_7_gram54_checked box30300_7_gram57_checked

def box30300_7_gram49 : Tree 12 := .split 2 0xb1949154 5 6 (95364876094460) box30300_7_gram50 box30300_7_gram53
private theorem box30300_7_gram49_checked : box30300_7_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram49_run box30300_7_gram49_left_eq box30300_7_gram49_right_eq box30300_7_gram50_checked box30300_7_gram53_checked

private def box30300_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram48_right.bind (run row30300Orientation.signs 12 0xb594b19493b8b2868195b46582658564a954a654a2549154))).map Grid.toRows)
private def box30300_7_gram58_run0 : Option (Grid 12) := box30300_7_gram58_run0Rows.map Grid.ofRows
private theorem box30300_7_gram58_run0_eq : (box30300_7_gram48_right.bind (run row30300Orientation.signs 12 0xb594b19493b8b2868195b46582658564a954a654a2549154)) = box30300_7_gram58_run0 := by decide +kernel

private theorem box30300_7_gram58_run : box30300_7_gram48_right.bind (run row30300Orientation.signs 12 0xb594b19493b8b2868195b46582658564a954a654a2549154) = box30300_7_gram58_run0 :=
  box30300_7_gram58_run0_eq

private def box30300_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram58_run0 0 0 5 6 (95364876094460) false).map Grid.toRows)
private def box30300_7_gram58_left : Option (Grid 12) := box30300_7_gram58_leftRows.map Grid.ofRows
private theorem box30300_7_gram58_left_eq : splitChild? row30300Orientation.signs box30300_7_gram58_run0 0 0 5 6 (95364876094460) false = box30300_7_gram58_left := by decide +kernel

private def box30300_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram58_run0 0 0 5 6 (95364876094460) true).map Grid.toRows)
private def box30300_7_gram58_right : Option (Grid 12) := box30300_7_gram58_rightRows.map Grid.ofRows
private theorem box30300_7_gram58_right_eq : splitChild? row30300Orientation.signs box30300_7_gram58_run0 0 0 5 6 (95364876094460) true = box30300_7_gram58_right := by decide +kernel

private def box30300_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram58_left.bind (run row30300Orientation.signs 32 0x75baba61a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195a942925442b67465b265a2658564a6b1))).map Grid.toRows)
private def box30300_7_gram59_run0 : Option (Grid 12) := box30300_7_gram59_run0Rows.map Grid.ofRows
private theorem box30300_7_gram59_run0_eq : (box30300_7_gram58_left.bind (run row30300Orientation.signs 32 0x75baba61a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195a942925442b67465b265a2658564a6b1)) = box30300_7_gram59_run0 := by decide +kernel

private def box30300_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram59_run0.bind (run row30300Orientation.signs 11 0x75baba61a195746575a4a941a195746575a4a941a195))).map Grid.toRows)
private def box30300_7_gram59_run32 : Option (Grid 12) := box30300_7_gram59_run32Rows.map Grid.ofRows
private theorem box30300_7_gram59_run32_eq : (box30300_7_gram59_run0.bind (run row30300Orientation.signs 11 0x75baba61a195746575a4a941a195746575a4a941a195)) = box30300_7_gram59_run32 := by decide +kernel

private theorem box30300_7_gram59_run : box30300_7_gram58_left.bind (run row30300Orientation.signs 43 0x75baba61a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195a942925442b67465b265a2658564a6b1) = box30300_7_gram59_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x75baba61a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195a942925442b67465b265a2658564a6b1 box30300_7_gram59_run0_eq (box30300_7_gram59_run32_eq)

private def box30300_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram59_run32 0 0 4 5 (108145086904590) false).map Grid.toRows)
private def box30300_7_gram59_left : Option (Grid 12) := box30300_7_gram59_leftRows.map Grid.ofRows
private theorem box30300_7_gram59_left_eq : splitChild? row30300Orientation.signs box30300_7_gram59_run32 0 0 4 5 (108145086904590) false = box30300_7_gram59_left := by decide +kernel

private def box30300_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram59_run32 0 0 4 5 (108145086904590) true).map Grid.toRows)
private def box30300_7_gram59_right : Option (Grid 12) := box30300_7_gram59_rightRows.map Grid.ofRows
private theorem box30300_7_gram59_right_eq : splitChild? row30300Orientation.signs box30300_7_gram59_run32 0 0 4 5 (108145086904590) true = box30300_7_gram59_right := by decide +kernel

private def box30300_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram59_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a19574657165216575a421946184985492548154a6b176a1ba61b361a361a941312075ba72b642b671a5a1957465b2658265216575a4b594b19461848564a954965491548154a6b1))).map Grid.toRows)
private def box30300_7_gram60_run0 : Option (Grid 12) := box30300_7_gram60_run0Rows.map Grid.ofRows
private theorem box30300_7_gram60_run0_eq : (box30300_7_gram59_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a19574657165216575a421946184985492548154a6b176a1ba61b361a361a941312075ba72b642b671a5a1957465b2658265216575a4b594b19461848564a954965491548154a6b1)) = box30300_7_gram60_run0 := by decide +kernel

private def box30300_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram60_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a195746571652165))).map Grid.toRows)
private def box30300_7_gram60_run32 : Option (Grid 12) := box30300_7_gram60_run32Rows.map Grid.ofRows
private theorem box30300_7_gram60_run32_eq : (box30300_7_gram60_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a195746571652165)) = box30300_7_gram60_run32 := by decide +kernel

private def box30300_7_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram60_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051))).map Grid.toRows)
private def box30300_7_gram60_run64 : Option (Grid 12) := box30300_7_gram60_run64Rows.map Grid.ofRows
private theorem box30300_7_gram60_run64_eq : (box30300_7_gram60_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051)) = box30300_7_gram60_run64 := by decide +kernel

private def box30300_7_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram60_run64.bind (run row30300Orientation.signs 16 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a73196))).map Grid.toRows)
private def box30300_7_gram60_run96 : Option (Grid 12) := box30300_7_gram60_run96Rows.map Grid.ofRows
private theorem box30300_7_gram60_run96_eq : (box30300_7_gram60_run64.bind (run row30300Orientation.signs 16 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a73196)) = box30300_7_gram60_run96 := by decide +kernel

private theorem box30300_7_gram60_run : box30300_7_gram59_left.bind (run row30300Orientation.signs 112 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a19574657165216575a421946184985492548154a6b176a1ba61b361a361a941312075ba72b642b671a5a1957465b2658265216575a4b594b19461848564a954965491548154a6b1) = box30300_7_gram60_run96 :=
  run_from_eq row30300Orientation.signs 32 80 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a19574657165216575a421946184985492548154a6b176a1ba61b361a361a941312075ba72b642b671a5a1957465b2658265216575a4b594b19461848564a954965491548154a6b1 box30300_7_gram60_run0_eq (run_from_eq row30300Orientation.signs 32 48 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a195746571652165 box30300_7_gram60_run32_eq (run_from_eq row30300Orientation.signs 32 16 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051 box30300_7_gram60_run64_eq (box30300_7_gram60_run96_eq)))

def box30300_7_gram60 : Tree 12 := .close 112 0x93b7b3a7a395b38593544392438253629732ba6193615361321093b7b3a7319672639732b361a3619361321093b7b3a731967263973276a19761b361a36193617130321063a872a893b7b3a73196709671a5a1958763a6b19761b361a3619051a94175ba63a893b7b3a7319671a5a195716575a460525042a6b176a1ba619761b361a361a9415021312075ba96b863a893b7b3a797b571a5a19574657165216575a421946184985492548154a6b176a1ba61b361a361a941312075ba72b642b671a5a1957465b2658265216575a4b594b19461848564a954965491548154a6b1
private theorem box30300_7_gram60_checked : box30300_7_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram60_run (by decide +kernel)

private def box30300_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram59_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b37676a19761b36163a893a797b571a59285216575a471a4b594b19461942194618498548154a6b176a1a3619361312075baa195719596859285b46574658265216575a4b594b19461848564a9549854a654965491548154))).map Grid.toRows)
private def box30300_7_gram61_run0 : Option (Grid 12) := box30300_7_gram61_run0Rows.map Grid.ofRows
private theorem box30300_7_gram61_run0_eq : (box30300_7_gram59_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b37676a19761b36163a893a797b571a59285216575a471a4b594b19461942194618498548154a6b176a1a3619361312075baa195719596859285b46574658265216575a4b594b19461848564a9549854a654965491548154)) = box30300_7_gram61_run0 := by decide +kernel

private def box30300_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram61_run0.bind (run row30300Orientation.signs 17 0x32103298319893b73196b37676a19761b36163a893a797b571a59285216575a471a4))).map Grid.toRows)
private def box30300_7_gram61_run32 : Option (Grid 12) := box30300_7_gram61_run32Rows.map Grid.ofRows
private theorem box30300_7_gram61_run32_eq : (box30300_7_gram61_run0.bind (run row30300Orientation.signs 17 0x32103298319893b73196b37676a19761b36163a893a797b571a59285216575a471a4)) = box30300_7_gram61_run32 := by decide +kernel

private theorem box30300_7_gram61_run : box30300_7_gram59_right.bind (run row30300Orientation.signs 49 0x32103298319893b73196b37676a19761b36163a893a797b571a59285216575a471a4b594b19461942194618498548154a6b176a1a3619361312075baa195719596859285b46574658265216575a4b594b19461848564a9549854a654965491548154) = box30300_7_gram61_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x32103298319893b73196b37676a19761b36163a893a797b571a59285216575a471a4b594b19461942194618498548154a6b176a1a3619361312075baa195719596859285b46574658265216575a4b594b19461848564a9549854a654965491548154 box30300_7_gram61_run0_eq (box30300_7_gram61_run32_eq)

def box30300_7_gram61 : Tree 12 := .close 49 0x32103298319893b73196b37676a19761b36163a893a797b571a59285216575a471a4b594b19461942194618498548154a6b176a1a3619361312075baa195719596859285b46574658265216575a4b594b19461848564a9549854a654965491548154
private theorem box30300_7_gram61_checked : box30300_7_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram61_run (by decide +kernel)

def box30300_7_gram59 : Tree 12 := .split 43 0x75baba61a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195746575a4a941a195a942925442b67465b265a2658564a6b1 4 5 (108145086904590) box30300_7_gram60 box30300_7_gram61
private theorem box30300_7_gram59_checked : box30300_7_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram59_run box30300_7_gram59_left_eq box30300_7_gram59_right_eq box30300_7_gram60_checked box30300_7_gram61_checked

private def box30300_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram58_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b376976376a1b3619361312063a893b7b37697b576a571a5a195216575a4b594b1946184a95498548154a9b1a6b1b361312075ba63a8ba86a986b586a376a1b59285ba65b865b46574658265b1652165b5648564a6549654a6b1))).map Grid.toRows)
private def box30300_7_gram62_run0 : Option (Grid 12) := box30300_7_gram62_run0Rows.map Grid.ofRows
private theorem box30300_7_gram62_run0_eq : (box30300_7_gram58_right.bind (run row30300Orientation.signs 32 0x32103298319893b73196b376976376a1b3619361312063a893b7b37697b576a571a5a195216575a4b594b1946184a95498548154a9b1a6b1b361312075ba63a8ba86a986b586a376a1b59285ba65b865b46574658265b1652165b5648564a6549654a6b1)) = box30300_7_gram62_run0 := by decide +kernel

private def box30300_7_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram62_run0.bind (run row30300Orientation.signs 18 0x32103298319893b73196b376976376a1b3619361312063a893b7b37697b576a571a5a195))).map Grid.toRows)
private def box30300_7_gram62_run32 : Option (Grid 12) := box30300_7_gram62_run32Rows.map Grid.ofRows
private theorem box30300_7_gram62_run32_eq : (box30300_7_gram62_run0.bind (run row30300Orientation.signs 18 0x32103298319893b73196b376976376a1b3619361312063a893b7b37697b576a571a5a195)) = box30300_7_gram62_run32 := by decide +kernel

private theorem box30300_7_gram62_run : box30300_7_gram58_right.bind (run row30300Orientation.signs 50 0x32103298319893b73196b376976376a1b3619361312063a893b7b37697b576a571a5a195216575a4b594b1946184a95498548154a9b1a6b1b361312075ba63a8ba86a986b586a376a1b59285ba65b865b46574658265b1652165b5648564a6549654a6b1) = box30300_7_gram62_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0x32103298319893b73196b376976376a1b3619361312063a893b7b37697b576a571a5a195216575a4b594b1946184a95498548154a9b1a6b1b361312075ba63a8ba86a986b586a376a1b59285ba65b865b46574658265b1652165b5648564a6549654a6b1 box30300_7_gram62_run0_eq (box30300_7_gram62_run32_eq)

def box30300_7_gram62 : Tree 12 := .close 50 0x32103298319893b73196b376976376a1b3619361312063a893b7b37697b576a571a5a195216575a4b594b1946184a95498548154a9b1a6b1b361312075ba63a8ba86a986b586a376a1b59285ba65b865b46574658265b1652165b5648564a6549654a6b1
private theorem box30300_7_gram62_checked : box30300_7_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram62_run (by decide +kernel)

def box30300_7_gram58 : Tree 12 := .split 12 0xb594b19493b8b2868195b46582658564a954a654a2549154 5 6 (95364876094460) box30300_7_gram59 box30300_7_gram62
private theorem box30300_7_gram58_checked : box30300_7_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram58_run box30300_7_gram58_left_eq box30300_7_gram58_right_eq box30300_7_gram59_checked box30300_7_gram62_checked

def box30300_7_gram48 : Tree 12 := .split 2 0xb465a654 4 5 (102345187875803) box30300_7_gram49 box30300_7_gram58
theorem box30300_7_gram48_checked : box30300_7_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram48_run box30300_7_gram48_left_eq box30300_7_gram48_right_eq box30300_7_gram49_checked box30300_7_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
