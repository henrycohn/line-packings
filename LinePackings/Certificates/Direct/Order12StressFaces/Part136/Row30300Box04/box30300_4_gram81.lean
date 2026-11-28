module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

/-! # Gram checks for row 30300 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram80_left.bind (run row30300Orientation.signs 2 0x31655362))).map Grid.toRows)
private def box30300_4_gram81_run0 : Option (Grid 12) := box30300_4_gram81_run0Rows.map Grid.ofRows
private theorem box30300_4_gram81_run0_eq : (box30300_4_gram80_left.bind (run row30300Orientation.signs 2 0x31655362)) = box30300_4_gram81_run0 := by decide +kernel

private theorem box30300_4_gram81_run : box30300_4_gram80_left.bind (run row30300Orientation.signs 2 0x31655362) = box30300_4_gram81_run0 :=
  box30300_4_gram81_run0_eq

private def box30300_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram81_run0 0 0 4 5 (128559437171848) false).map Grid.toRows)
private def box30300_4_gram81_left : Option (Grid 12) := box30300_4_gram81_leftRows.map Grid.ofRows
private theorem box30300_4_gram81_left_eq : splitChild? row30300Orientation.signs box30300_4_gram81_run0 0 0 4 5 (128559437171848) false = box30300_4_gram81_left := by decide +kernel

private def box30300_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram81_run0 0 0 4 5 (128559437171848) true).map Grid.toRows)
private def box30300_4_gram81_right : Option (Grid 12) := box30300_4_gram81_rightRows.map Grid.ofRows
private theorem box30300_4_gram81_right_eq : splitChild? row30300Orientation.signs box30300_4_gram81_run0 0 0 4 5 (128559437171848) true = box30300_4_gram81_right := by decide +kernel

private def box30300_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram81_left.bind (run row30300Orientation.signs 32 0x61946032965121503210316561945061965121506194506250619651603231203210215031656194b06250626052603250619651321031656194965460325361965132103165b194219491546154))).map Grid.toRows)
private def box30300_4_gram82_run0 : Option (Grid 12) := box30300_4_gram82_run0Rows.map Grid.ofRows
private theorem box30300_4_gram82_run0_eq : (box30300_4_gram81_left.bind (run row30300Orientation.signs 32 0x61946032965121503210316561945061965121506194506250619651603231203210215031656194b06250626052603250619651321031656194965460325361965132103165b194219491546154)) = box30300_4_gram82_run0 := by decide +kernel

private def box30300_4_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram82_run0.bind (run row30300Orientation.signs 7 0x6194603296512150321031656194))).map Grid.toRows)
private def box30300_4_gram82_run32 : Option (Grid 12) := box30300_4_gram82_run32Rows.map Grid.ofRows
private theorem box30300_4_gram82_run32_eq : (box30300_4_gram82_run0.bind (run row30300Orientation.signs 7 0x6194603296512150321031656194)) = box30300_4_gram82_run32 := by decide +kernel

private theorem box30300_4_gram82_run : box30300_4_gram81_left.bind (run row30300Orientation.signs 39 0x61946032965121503210316561945061965121506194506250619651603231203210215031656194b06250626052603250619651321031656194965460325361965132103165b194219491546154) = box30300_4_gram82_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x61946032965121503210316561945061965121506194506250619651603231203210215031656194b06250626052603250619651321031656194965460325361965132103165b194219491546154 box30300_4_gram82_run0_eq (box30300_4_gram82_run32_eq)

private def box30300_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram82_run32 0 0 5 6 (33092973381146) false).map Grid.toRows)
private def box30300_4_gram82_left : Option (Grid 12) := box30300_4_gram82_leftRows.map Grid.ofRows
private theorem box30300_4_gram82_left_eq : splitChild? row30300Orientation.signs box30300_4_gram82_run32 0 0 5 6 (33092973381146) false = box30300_4_gram82_left := by decide +kernel

private def box30300_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram82_run32 0 0 5 6 (33092973381146) true).map Grid.toRows)
private def box30300_4_gram82_right : Option (Grid 12) := box30300_4_gram82_rightRows.map Grid.ofRows
private theorem box30300_4_gram82_right_eq : splitChild? row30300Orientation.signs box30300_4_gram82_run32 0 0 5 6 (33092973381146) true = box30300_4_gram82_right := by decide +kernel

private def box30300_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram82_left.bind (run row30300Orientation.signs 10 0x6541615065106194965450626052603250613210))).map Grid.toRows)
private def box30300_4_gram83_run0 : Option (Grid 12) := box30300_4_gram83_run0Rows.map Grid.ofRows
private theorem box30300_4_gram83_run0_eq : (box30300_4_gram82_left.bind (run row30300Orientation.signs 10 0x6541615065106194965450626052603250613210)) = box30300_4_gram83_run0 := by decide +kernel

private theorem box30300_4_gram83_run : box30300_4_gram82_left.bind (run row30300Orientation.signs 10 0x6541615065106194965450626052603250613210) = box30300_4_gram83_run0 :=
  box30300_4_gram83_run0_eq

def box30300_4_gram83 : Tree 12 := .close 10 0x6541615065106194965450626052603250613210
private theorem box30300_4_gram83_checked : box30300_4_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram82_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram83_run (by decide +kernel)

private def box30300_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram82_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052603253613210b598b3a76385b865b365a3653165b0659864ba615361506196513120b598b198b098a685816521658065619498648564a6549042965190514051))).map Grid.toRows)
private def box30300_4_gram84_run0 : Option (Grid 12) := box30300_4_gram84_run0Rows.map Grid.ofRows
private theorem box30300_4_gram84_run0_eq : (box30300_4_gram82_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052603253613210b598b3a76385b865b365a3653165b0659864ba615361506196513120b598b198b098a685816521658065619498648564a6549042965190514051)) = box30300_4_gram84_run0 := by decide +kernel

private def box30300_4_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram84_run0.bind (run row30300Orientation.signs 32 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052))).map Grid.toRows)
private def box30300_4_gram84_run32 : Option (Grid 12) := box30300_4_gram84_run32Rows.map Grid.ofRows
private theorem box30300_4_gram84_run32_eq : (box30300_4_gram84_run0.bind (run row30300Orientation.signs 32 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052)) = box30300_4_gram84_run32 := by decide +kernel

private def box30300_4_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram84_run32.bind (run row30300Orientation.signs 4 0x53a8a3b7ba85b865))).map Grid.toRows)
private def box30300_4_gram84_run64 : Option (Grid 12) := box30300_4_gram84_run64Rows.map Grid.ofRows
private theorem box30300_4_gram84_run64_eq : (box30300_4_gram84_run32.bind (run row30300Orientation.signs 4 0x53a8a3b7ba85b865)) = box30300_4_gram84_run64 := by decide +kernel

private theorem box30300_4_gram84_run : box30300_4_gram82_right.bind (run row30300Orientation.signs 68 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052603253613210b598b3a76385b865b365a3653165b0659864ba615361506196513120b598b198b098a685816521658065619498648564a6549042965190514051) = box30300_4_gram84_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052603253613210b598b3a76385b865b365a3653165b0659864ba615361506196513120b598b198b098a685816521658065619498648564a6549042965190514051 box30300_4_gram84_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052 box30300_4_gram84_run32_eq (box30300_4_gram84_run64_eq))

def box30300_4_gram84 : Tree 12 := .close 68 0x53a8a3b7ba85b865b3658593b56193615361b13053a8a3b793b763b7b3a797b5b365a3653165b06575b3a6b153615061b13075ba53a8b598a3b763b7b3a7b865b365a365ba736052603253613210b598b3a76385b865b365a3653165b0659864ba615361506196513120b598b198b098a685816521658065619498648564a6549042965190514051
private theorem box30300_4_gram84_checked : box30300_4_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram84_run (by decide +kernel)

def box30300_4_gram82 : Tree 12 := .split 39 0x61946032965121503210316561945061965121506194506250619651603231203210215031656194b06250626052603250619651321031656194965460325361965132103165b194219491546154 5 6 (33092973381146) box30300_4_gram83 box30300_4_gram84
private theorem box30300_4_gram82_checked : box30300_4_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram81_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram82_run box30300_4_gram82_left_eq box30300_4_gram82_right_eq box30300_4_gram83_checked box30300_4_gram84_checked

private def box30300_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram81_right.bind (run row30300Orientation.signs 8 0x603296858564a2549154b06360525041))).map Grid.toRows)
private def box30300_4_gram85_run0 : Option (Grid 12) := box30300_4_gram85_run0Rows.map Grid.ofRows
private theorem box30300_4_gram85_run0_eq : (box30300_4_gram81_right.bind (run row30300Orientation.signs 8 0x603296858564a2549154b06360525041)) = box30300_4_gram85_run0 := by decide +kernel

private theorem box30300_4_gram85_run : box30300_4_gram81_right.bind (run row30300Orientation.signs 8 0x603296858564a2549154b06360525041) = box30300_4_gram85_run0 :=
  box30300_4_gram85_run0_eq

private def box30300_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram85_run0 0 0 5 6 (32900465744874) false).map Grid.toRows)
private def box30300_4_gram85_left : Option (Grid 12) := box30300_4_gram85_leftRows.map Grid.ofRows
private theorem box30300_4_gram85_left_eq : splitChild? row30300Orientation.signs box30300_4_gram85_run0 0 0 5 6 (32900465744874) false = box30300_4_gram85_left := by decide +kernel

private def box30300_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram85_run0 0 0 5 6 (32900465744874) true).map Grid.toRows)
private def box30300_4_gram85_right : Option (Grid 12) := box30300_4_gram85_rightRows.map Grid.ofRows
private theorem box30300_4_gram85_right_eq : splitChild? row30300Orientation.signs box30300_4_gram85_run0 0 0 5 6 (32900465744874) true = box30300_4_gram85_right := by decide +kernel

private def box30300_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram85_left.bind (run row30300Orientation.signs 32 0x60b990b6906460326051405196403210b09890b6b865b05490542163506260328061506190516051405121303210b598816531652165619498649654536250625361))).map Grid.toRows)
private def box30300_4_gram86_run0 : Option (Grid 12) := box30300_4_gram86_run0Rows.map Grid.ofRows
private theorem box30300_4_gram86_run0_eq : (box30300_4_gram85_left.bind (run row30300Orientation.signs 32 0x60b990b6906460326051405196403210b09890b6b865b05490542163506260328061506190516051405121303210b598816531652165619498649654536250625361)) = box30300_4_gram86_run0 := by decide +kernel

private def box30300_4_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram86_run0.bind (run row30300Orientation.signs 1 0x60b9))).map Grid.toRows)
private def box30300_4_gram86_run32 : Option (Grid 12) := box30300_4_gram86_run32Rows.map Grid.ofRows
private theorem box30300_4_gram86_run32_eq : (box30300_4_gram86_run0.bind (run row30300Orientation.signs 1 0x60b9)) = box30300_4_gram86_run32 := by decide +kernel

private theorem box30300_4_gram86_run : box30300_4_gram85_left.bind (run row30300Orientation.signs 33 0x60b990b6906460326051405196403210b09890b6b865b05490542163506260328061506190516051405121303210b598816531652165619498649654536250625361) = box30300_4_gram86_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0x60b990b6906460326051405196403210b09890b6b865b05490542163506260328061506190516051405121303210b598816531652165619498649654536250625361 box30300_4_gram86_run0_eq (box30300_4_gram86_run32_eq)

def box30300_4_gram86 : Tree 12 := .close 33 0x60b990b6906460326051405196403210b09890b6b865b05490542163506260328061506190516051405121303210b598816531652165619498649654536250625361
private theorem box30300_4_gram86_checked : box30300_4_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram86_run (by decide +kernel)

private def box30300_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram85_right.bind (run row30300Orientation.signs 16 0x97b575bab598ba65b865536193b8b598428674658265619498648564a6549654))).map Grid.toRows)
private def box30300_4_gram87_run0 : Option (Grid 12) := box30300_4_gram87_run0Rows.map Grid.ofRows
private theorem box30300_4_gram87_run0_eq : (box30300_4_gram85_right.bind (run row30300Orientation.signs 16 0x97b575bab598ba65b865536193b8b598428674658265619498648564a6549654)) = box30300_4_gram87_run0 := by decide +kernel

private theorem box30300_4_gram87_run : box30300_4_gram85_right.bind (run row30300Orientation.signs 16 0x97b575bab598ba65b865536193b8b598428674658265619498648564a6549654) = box30300_4_gram87_run0 :=
  box30300_4_gram87_run0_eq

private def box30300_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram87_run0 0 0 4 5 (136954155107500) false).map Grid.toRows)
private def box30300_4_gram87_left : Option (Grid 12) := box30300_4_gram87_leftRows.map Grid.ofRows
private theorem box30300_4_gram87_left_eq : splitChild? row30300Orientation.signs box30300_4_gram87_run0 0 0 4 5 (136954155107500) false = box30300_4_gram87_left := by decide +kernel

private def box30300_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram87_run0 0 0 4 5 (136954155107500) true).map Grid.toRows)
private def box30300_4_gram87_right : Option (Grid 12) := box30300_4_gram87_rightRows.map Grid.ofRows
private theorem box30300_4_gram87_right_eq : splitChild? row30300Orientation.signs box30300_4_gram87_run0 0 0 4 5 (136954155107500) true = box30300_4_gram87_right := by decide +kernel

private def box30300_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram87_left.bind (run row30300Orientation.signs 32 0x963296b19231b13021303210319893b763b7b3a7b385b865b165b054a352973293615361506192514051b12031203210b59893b763b772b697b5b385b865b465b3652165b06572a481642154b0545062603253615061321075ba74b9b598b2984286b865b465826581653165619421949864856496549154))).map Grid.toRows)
private def box30300_4_gram88_run0 : Option (Grid 12) := box30300_4_gram88_run0Rows.map Grid.ofRows
private theorem box30300_4_gram88_run0_eq : (box30300_4_gram87_left.bind (run row30300Orientation.signs 32 0x963296b19231b13021303210319893b763b7b3a7b385b865b165b054a352973293615361506192514051b12031203210b59893b763b772b697b5b385b865b465b3652165b06572a481642154b0545062603253615061321075ba74b9b598b2984286b865b465826581653165619421949864856496549154)) = box30300_4_gram88_run0 := by decide +kernel

private def box30300_4_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram88_run0.bind (run row30300Orientation.signs 28 0x963296b19231b13021303210319893b763b7b3a7b385b865b165b054a352973293615361506192514051b12031203210b59893b763b772b6))).map Grid.toRows)
private def box30300_4_gram88_run32 : Option (Grid 12) := box30300_4_gram88_run32Rows.map Grid.ofRows
private theorem box30300_4_gram88_run32_eq : (box30300_4_gram88_run0.bind (run row30300Orientation.signs 28 0x963296b19231b13021303210319893b763b7b3a7b385b865b165b054a352973293615361506192514051b12031203210b59893b763b772b6)) = box30300_4_gram88_run32 := by decide +kernel

private theorem box30300_4_gram88_run : box30300_4_gram87_left.bind (run row30300Orientation.signs 60 0x963296b19231b13021303210319893b763b7b3a7b385b865b165b054a352973293615361506192514051b12031203210b59893b763b772b697b5b385b865b465b3652165b06572a481642154b0545062603253615061321075ba74b9b598b2984286b865b465826581653165619421949864856496549154) = box30300_4_gram88_run32 :=
  run_from_eq row30300Orientation.signs 32 28 0x963296b19231b13021303210319893b763b7b3a7b385b865b165b054a352973293615361506192514051b12031203210b59893b763b772b697b5b385b865b465b3652165b06572a481642154b0545062603253615061321075ba74b9b598b2984286b865b465826581653165619421949864856496549154 box30300_4_gram88_run0_eq (box30300_4_gram88_run32_eq)

def box30300_4_gram88 : Tree 12 := .close 60 0x963296b19231b13021303210319893b763b7b3a7b385b865b165b054a352973293615361506192514051b12031203210b59893b763b772b697b5b385b865b465b3652165b06572a481642154b0545062603253615061321075ba74b9b598b2984286b865b465826581653165619421949864856496549154
private theorem box30300_4_gram88_checked : box30300_4_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram87_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram88_run (by decide +kernel)

private def box30300_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram87_right.bind (run row30300Orientation.signs 32 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b576b576a5b3856385b285ba65b865904250426032936153615061321075bab598ba65b86582658165316572a421a46194219498648564a6549654a25491548154))).map Grid.toRows)
private def box30300_4_gram89_run0 : Option (Grid 12) := box30300_4_gram89_run0Rows.map Grid.ofRows
private theorem box30300_4_gram89_run0_eq : (box30300_4_gram87_right.bind (run row30300Orientation.signs 32 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b576b576a5b3856385b285ba65b865904250426032936153615061321075bab598ba65b86582658165316572a421a46194219498648564a6549654a25491548154)) = box30300_4_gram89_run0 := by decide +kernel

private def box30300_4_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram89_run0.bind (run row30300Orientation.signs 32 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b5))).map Grid.toRows)
private def box30300_4_gram89_run32 : Option (Grid 12) := box30300_4_gram89_run32Rows.map Grid.ofRows
private theorem box30300_4_gram89_run32_eq : (box30300_4_gram89_run0.bind (run row30300Orientation.signs 32 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b5)) = box30300_4_gram89_run32 := by decide +kernel

private def box30300_4_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram89_run32.bind (run row30300Orientation.signs 2 0x96309610))).map Grid.toRows)
private def box30300_4_gram89_run64 : Option (Grid 12) := box30300_4_gram89_run64Rows.map Grid.ofRows
private theorem box30300_4_gram89_run64_eq : (box30300_4_gram89_run32.bind (run row30300Orientation.signs 2 0x96309610)) = box30300_4_gram89_run64 := by decide +kernel

private theorem box30300_4_gram89_run : box30300_4_gram87_right.bind (run row30300Orientation.signs 66 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b576b576a5b3856385b285ba65b865904250426032936153615061321075bab598ba65b86582658165316572a421a46194219498648564a6549654a25491548154) = box30300_4_gram89_run64 :=
  run_from_eq row30300Orientation.signs 32 34 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b576b576a5b3856385b285ba65b865904250426032936153615061321075bab598ba65b86582658165316572a421a46194219498648564a6549654a25491548154 box30300_4_gram89_run0_eq (run_from_eq row30300Orientation.signs 32 2 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b5 box30300_4_gram89_run32_eq (box30300_4_gram89_run64_eq))

def box30300_4_gram89 : Tree 12 := .close 66 0x96309610931090b8b09893b763b7b37676b5b865b3656084806490548093756390639732603293615361506190514051321075bab5985398319893b763b772b6b37697b576b576a5b3856385b285ba65b865904250426032936153615061321075bab598ba65b86582658165316572a421a46194219498648564a6549654a25491548154
private theorem box30300_4_gram89_checked : box30300_4_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram87_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram89_run (by decide +kernel)

def box30300_4_gram87 : Tree 12 := .split 16 0x97b575bab598ba65b865536193b8b598428674658265619498648564a6549654 4 5 (136954155107500) box30300_4_gram88 box30300_4_gram89
private theorem box30300_4_gram87_checked : box30300_4_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram85_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram87_run box30300_4_gram87_left_eq box30300_4_gram87_right_eq box30300_4_gram88_checked box30300_4_gram89_checked

def box30300_4_gram85 : Tree 12 := .split 8 0x603296858564a2549154b06360525041 5 6 (32900465744874) box30300_4_gram86 box30300_4_gram87
private theorem box30300_4_gram85_checked : box30300_4_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram81_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram85_run box30300_4_gram85_left_eq box30300_4_gram85_right_eq box30300_4_gram86_checked box30300_4_gram87_checked

def box30300_4_gram81 : Tree 12 := .split 2 0x31655362 4 5 (128559437171848) box30300_4_gram82 box30300_4_gram85
theorem box30300_4_gram81_checked : box30300_4_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram80_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram81_run box30300_4_gram81_left_eq box30300_4_gram81_right_eq box30300_4_gram82_checked box30300_4_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
