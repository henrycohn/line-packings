module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

/-! # Gram checks for row 30300 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram79_left.bind (run row30300Orientation.signs 1 0xb594))).map Grid.toRows)
private def box30300_3_gram80_run0 : Option (Grid 12) := box30300_3_gram80_run0Rows.map Grid.ofRows
private theorem box30300_3_gram80_run0_eq : (box30300_3_gram79_left.bind (run row30300Orientation.signs 1 0xb594)) = box30300_3_gram80_run0 := by decide +kernel

private theorem box30300_3_gram80_run : box30300_3_gram79_left.bind (run row30300Orientation.signs 1 0xb594) = box30300_3_gram80_run0 :=
  box30300_3_gram80_run0_eq

private def box30300_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram80_run0 0 0 5 6 (47324405117247) false).map Grid.toRows)
private def box30300_3_gram80_left : Option (Grid 12) := box30300_3_gram80_leftRows.map Grid.ofRows
private theorem box30300_3_gram80_left_eq : splitChild? row30300Orientation.signs box30300_3_gram80_run0 0 0 5 6 (47324405117247) false = box30300_3_gram80_left := by decide +kernel

private def box30300_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram80_run0 0 0 5 6 (47324405117247) true).map Grid.toRows)
private def box30300_3_gram80_right : Option (Grid 12) := box30300_3_gram80_rightRows.map Grid.ofRows
private theorem box30300_3_gram80_right_eq : splitChild? row30300Orientation.signs box30300_3_gram80_run0 0 0 5 6 (47324405117247) true = box30300_3_gram80_right := by decide +kernel

private def box30300_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram80_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062))).map Grid.toRows)
private def box30300_3_gram81_run0 : Option (Grid 12) := box30300_3_gram81_run0Rows.map Grid.ofRows
private theorem box30300_3_gram81_run0_eq : (box30300_3_gram80_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062)) = box30300_3_gram81_run0 := by decide +kernel

private theorem box30300_3_gram81_run : box30300_3_gram80_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062) = box30300_3_gram81_run0 :=
  box30300_3_gram81_run0_eq

private def box30300_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram81_run0 0 0 4 5 (128421042501182) false).map Grid.toRows)
private def box30300_3_gram81_left : Option (Grid 12) := box30300_3_gram81_leftRows.map Grid.ofRows
private theorem box30300_3_gram81_left_eq : splitChild? row30300Orientation.signs box30300_3_gram81_run0 0 0 4 5 (128421042501182) false = box30300_3_gram81_left := by decide +kernel

private def box30300_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram81_run0 0 0 4 5 (128421042501182) true).map Grid.toRows)
private def box30300_3_gram81_right : Option (Grid 12) := box30300_3_gram81_rightRows.map Grid.ofRows
private theorem box30300_3_gram81_right_eq : splitChild? row30300Orientation.signs box30300_3_gram81_run0 0 0 4 5 (128421042501182) true = box30300_3_gram81_right := by decide +kernel

private def box30300_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram81_left.bind (run row30300Orientation.signs 28 0x603221503120321050625061215061946032506196513120321061942150b063506260526032506196513210316561949654965121949154))).map Grid.toRows)
private def box30300_3_gram82_run0 : Option (Grid 12) := box30300_3_gram82_run0Rows.map Grid.ofRows
private theorem box30300_3_gram82_run0_eq : (box30300_3_gram81_left.bind (run row30300Orientation.signs 28 0x603221503120321050625061215061946032506196513120321061942150b063506260526032506196513210316561949654965121949154)) = box30300_3_gram82_run0 := by decide +kernel

private theorem box30300_3_gram82_run : box30300_3_gram81_left.bind (run row30300Orientation.signs 28 0x603221503120321050625061215061946032506196513120321061942150b063506260526032506196513210316561949654965121949154) = box30300_3_gram82_run0 :=
  box30300_3_gram82_run0_eq

private def box30300_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram82_run0 0 0 5 6 (32076335136944) false).map Grid.toRows)
private def box30300_3_gram82_left : Option (Grid 12) := box30300_3_gram82_leftRows.map Grid.ofRows
private theorem box30300_3_gram82_left_eq : splitChild? row30300Orientation.signs box30300_3_gram82_run0 0 0 5 6 (32076335136944) false = box30300_3_gram82_left := by decide +kernel

private def box30300_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram82_run0 0 0 5 6 (32076335136944) true).map Grid.toRows)
private def box30300_3_gram82_right : Option (Grid 12) := box30300_3_gram82_rightRows.map Grid.ofRows
private theorem box30300_3_gram82_right_eq : splitChild? row30300Orientation.signs box30300_3_gram82_run0 0 0 5 6 (32076335136944) true = box30300_3_gram82_right := by decide +kernel

private def box30300_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram82_left.bind (run row30300Orientation.signs 10 0x6541615065106194965450626052603250613210))).map Grid.toRows)
private def box30300_3_gram83_run0 : Option (Grid 12) := box30300_3_gram83_run0Rows.map Grid.ofRows
private theorem box30300_3_gram83_run0_eq : (box30300_3_gram82_left.bind (run row30300Orientation.signs 10 0x6541615065106194965450626052603250613210)) = box30300_3_gram83_run0 := by decide +kernel

private theorem box30300_3_gram83_run : box30300_3_gram82_left.bind (run row30300Orientation.signs 10 0x6541615065106194965450626052603250613210) = box30300_3_gram83_run0 :=
  box30300_3_gram83_run0_eq

def box30300_3_gram83 : Tree 12 := .close 10 0x6541615065106194965450626052603250613210
private theorem box30300_3_gram83_checked : box30300_3_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram82_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram83_run (by decide +kernel)

private def box30300_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram82_right.bind (run row30300Orientation.signs 32 0x98539361536185ba93b763b7b3a797a5b865b365a365316575b3ba73a653b5615361b13053a8b598a3b763b7b3a7b865b365a3653165b0659864ba736052a942536153a8b598a3b76385b865b365a3654265536150619651312053a8b598b0984286a6858265316521658065619498648564a654a352965190515320))).map Grid.toRows)
private def box30300_3_gram84_run0 : Option (Grid 12) := box30300_3_gram84_run0Rows.map Grid.ofRows
private theorem box30300_3_gram84_run0_eq : (box30300_3_gram82_right.bind (run row30300Orientation.signs 32 0x98539361536185ba93b763b7b3a797a5b865b365a365316575b3ba73a653b5615361b13053a8b598a3b763b7b3a7b865b365a3653165b0659864ba736052a942536153a8b598a3b76385b865b365a3654265536150619651312053a8b598b0984286a6858265316521658065619498648564a654a352965190515320)) = box30300_3_gram84_run0 := by decide +kernel

private def box30300_3_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram84_run0.bind (run row30300Orientation.signs 30 0x98539361536185ba93b763b7b3a797a5b865b365a365316575b3ba73a653b5615361b13053a8b598a3b763b7b3a7b865b365a3653165b0659864ba73))).map Grid.toRows)
private def box30300_3_gram84_run32 : Option (Grid 12) := box30300_3_gram84_run32Rows.map Grid.ofRows
private theorem box30300_3_gram84_run32_eq : (box30300_3_gram84_run0.bind (run row30300Orientation.signs 30 0x98539361536185ba93b763b7b3a797a5b865b365a365316575b3ba73a653b5615361b13053a8b598a3b763b7b3a7b865b365a3653165b0659864ba73)) = box30300_3_gram84_run32 := by decide +kernel

private theorem box30300_3_gram84_run : box30300_3_gram82_right.bind (run row30300Orientation.signs 62 0x98539361536185ba93b763b7b3a797a5b865b365a365316575b3ba73a653b5615361b13053a8b598a3b763b7b3a7b865b365a3653165b0659864ba736052a942536153a8b598a3b76385b865b365a3654265536150619651312053a8b598b0984286a6858265316521658065619498648564a654a352965190515320) = box30300_3_gram84_run32 :=
  run_from_eq row30300Orientation.signs 32 30 0x98539361536185ba93b763b7b3a797a5b865b365a365316575b3ba73a653b5615361b13053a8b598a3b763b7b3a7b865b365a3653165b0659864ba736052a942536153a8b598a3b76385b865b365a3654265536150619651312053a8b598b0984286a6858265316521658065619498648564a654a352965190515320 box30300_3_gram84_run0_eq (box30300_3_gram84_run32_eq)

def box30300_3_gram84 : Tree 12 := .close 62 0x98539361536185ba93b763b7b3a797a5b865b365a365316575b3ba73a653b5615361b13053a8b598a3b763b7b3a7b865b365a3653165b0659864ba736052a942536153a8b598a3b76385b865b365a3654265536150619651312053a8b598b0984286a6858265316521658065619498648564a654a352965190515320
private theorem box30300_3_gram84_checked : box30300_3_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram82_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram84_run (by decide +kernel)

def box30300_3_gram82 : Tree 12 := .split 28 0x603221503120321050625061215061946032506196513120321061942150b063506260526032506196513210316561949654965121949154 5 6 (32076335136944) box30300_3_gram83 box30300_3_gram84
private theorem box30300_3_gram82_checked : box30300_3_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram81_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram82_run box30300_3_gram82_left_eq box30300_3_gram82_right_eq box30300_3_gram83_checked box30300_3_gram84_checked

private def box30300_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram81_right.bind (run row30300Orientation.signs 9 0x60323210b598968521a48564a2549154b063))).map Grid.toRows)
private def box30300_3_gram85_run0 : Option (Grid 12) := box30300_3_gram85_run0Rows.map Grid.ofRows
private theorem box30300_3_gram85_run0_eq : (box30300_3_gram81_right.bind (run row30300Orientation.signs 9 0x60323210b598968521a48564a2549154b063)) = box30300_3_gram85_run0 := by decide +kernel

private theorem box30300_3_gram85_run : box30300_3_gram81_right.bind (run row30300Orientation.signs 9 0x60323210b598968521a48564a2549154b063) = box30300_3_gram85_run0 :=
  box30300_3_gram85_run0_eq

private def box30300_3_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram85_run0 0 0 5 6 (32076335136944) false).map Grid.toRows)
private def box30300_3_gram85_left : Option (Grid 12) := box30300_3_gram85_leftRows.map Grid.ofRows
private theorem box30300_3_gram85_left_eq : splitChild? row30300Orientation.signs box30300_3_gram85_run0 0 0 5 6 (32076335136944) false = box30300_3_gram85_left := by decide +kernel

private def box30300_3_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram85_run0 0 0 5 6 (32076335136944) true).map Grid.toRows)
private def box30300_3_gram85_right : Option (Grid 12) := box30300_3_gram85_rightRows.map Grid.ofRows
private theorem box30300_3_gram85_right_eq : splitChild? row30300Orientation.signs box30300_3_gram85_run0 0 0 5 6 (32076335136944) true = box30300_3_gram85_right := by decide +kernel

private def box30300_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram85_left.bind (run row30300Orientation.signs 30 0x50645062405160b990b8b098b8658065906480645064b0545062603250619051605140513210b598b865b46531652165619498648564965453625062))).map Grid.toRows)
private def box30300_3_gram86_run0 : Option (Grid 12) := box30300_3_gram86_run0Rows.map Grid.ofRows
private theorem box30300_3_gram86_run0_eq : (box30300_3_gram85_left.bind (run row30300Orientation.signs 30 0x50645062405160b990b8b098b8658065906480645064b0545062603250619051605140513210b598b865b46531652165619498648564965453625062)) = box30300_3_gram86_run0 := by decide +kernel

private theorem box30300_3_gram86_run : box30300_3_gram85_left.bind (run row30300Orientation.signs 30 0x50645062405160b990b8b098b8658065906480645064b0545062603250619051605140513210b598b865b46531652165619498648564965453625062) = box30300_3_gram86_run0 :=
  box30300_3_gram86_run0_eq

def box30300_3_gram86 : Tree 12 := .close 30 0x50645062405160b990b8b098b8658065906480645064b0545062603250619051605140513210b598b865b46531652165619498648564965453625062
private theorem box30300_3_gram86_checked : box30300_3_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram85_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram86_run (by decide +kernel)

private def box30300_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram85_right.bind (run row30300Orientation.signs 8 0x97b5b598428674658265986485649654))).map Grid.toRows)
private def box30300_3_gram87_run0 : Option (Grid 12) := box30300_3_gram87_run0Rows.map Grid.ofRows
private theorem box30300_3_gram87_run0_eq : (box30300_3_gram85_right.bind (run row30300Orientation.signs 8 0x97b5b598428674658265986485649654)) = box30300_3_gram87_run0 := by decide +kernel

private theorem box30300_3_gram87_run : box30300_3_gram85_right.bind (run row30300Orientation.signs 8 0x97b5b598428674658265986485649654) = box30300_3_gram87_run0 :=
  box30300_3_gram87_run0_eq

private def box30300_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram87_run0 0 0 4 5 (137108090771051) false).map Grid.toRows)
private def box30300_3_gram87_left : Option (Grid 12) := box30300_3_gram87_leftRows.map Grid.ofRows
private theorem box30300_3_gram87_left_eq : splitChild? row30300Orientation.signs box30300_3_gram87_run0 0 0 4 5 (137108090771051) false = box30300_3_gram87_left := by decide +kernel

private def box30300_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram87_run0 0 0 4 5 (137108090771051) true).map Grid.toRows)
private def box30300_3_gram87_right : Option (Grid 12) := box30300_3_gram87_rightRows.map Grid.ofRows
private theorem box30300_3_gram87_right_eq : splitChild? row30300Orientation.signs box30300_3_gram87_run0 0 0 4 5 (137108090771051) true = box30300_3_gram87_right := by decide +kernel

private def box30300_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram87_left.bind (run row30300Orientation.signs 32 0x92312130319893b7b3a7b3859732a3619361536192513120321093b763b772b697b5b385b865216572a481642154536174b9b598b2984286a685b865b465826581653165619421949864856496549154))).map Grid.toRows)
private def box30300_3_gram88_run0 : Option (Grid 12) := box30300_3_gram88_run0Rows.map Grid.ofRows
private theorem box30300_3_gram88_run0_eq : (box30300_3_gram87_left.bind (run row30300Orientation.signs 32 0x92312130319893b7b3a7b3859732a3619361536192513120321093b763b772b697b5b385b865216572a481642154536174b9b598b2984286a685b865b465826581653165619421949864856496549154)) = box30300_3_gram88_run0 := by decide +kernel

private def box30300_3_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram88_run0.bind (run row30300Orientation.signs 8 0x92312130319893b7b3a7b3859732a361))).map Grid.toRows)
private def box30300_3_gram88_run32 : Option (Grid 12) := box30300_3_gram88_run32Rows.map Grid.ofRows
private theorem box30300_3_gram88_run32_eq : (box30300_3_gram88_run0.bind (run row30300Orientation.signs 8 0x92312130319893b7b3a7b3859732a361)) = box30300_3_gram88_run32 := by decide +kernel

private theorem box30300_3_gram88_run : box30300_3_gram87_left.bind (run row30300Orientation.signs 40 0x92312130319893b7b3a7b3859732a3619361536192513120321093b763b772b697b5b385b865216572a481642154536174b9b598b2984286a685b865b465826581653165619421949864856496549154) = box30300_3_gram88_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x92312130319893b7b3a7b3859732a3619361536192513120321093b763b772b697b5b385b865216572a481642154536174b9b598b2984286a685b865b465826581653165619421949864856496549154 box30300_3_gram88_run0_eq (box30300_3_gram88_run32_eq)

def box30300_3_gram88 : Tree 12 := .close 40 0x92312130319893b7b3a7b3859732a3619361536192513120321093b763b772b697b5b385b865216572a481642154536174b9b598b2984286a685b865b465826581653165619421949864856496549154
private theorem box30300_3_gram88_checked : box30300_3_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram87_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram88_run (by decide +kernel)

private def box30300_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram87_right.bind (run row30300Orientation.signs 32 0x931090b8b09893b7b37676b5b3659054809375639063973293615361506190516051405193b763b753b772b6b37697b576b576a5b385b285b86572a490425042603253615061321075ba74b9b598ba65b865b465826531656194219498648564a6549654a2549154))).map Grid.toRows)
private def box30300_3_gram89_run0 : Option (Grid 12) := box30300_3_gram89_run0Rows.map Grid.ofRows
private theorem box30300_3_gram89_run0_eq : (box30300_3_gram87_right.bind (run row30300Orientation.signs 32 0x931090b8b09893b7b37676b5b3659054809375639063973293615361506190516051405193b763b753b772b6b37697b576b576a5b385b285b86572a490425042603253615061321075ba74b9b598ba65b865b465826531656194219498648564a6549654a2549154)) = box30300_3_gram89_run0 := by decide +kernel

private def box30300_3_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram89_run0.bind (run row30300Orientation.signs 20 0x931090b8b09893b7b37676b5b3659054809375639063973293615361506190516051405193b763b7))).map Grid.toRows)
private def box30300_3_gram89_run32 : Option (Grid 12) := box30300_3_gram89_run32Rows.map Grid.ofRows
private theorem box30300_3_gram89_run32_eq : (box30300_3_gram89_run0.bind (run row30300Orientation.signs 20 0x931090b8b09893b7b37676b5b3659054809375639063973293615361506190516051405193b763b7)) = box30300_3_gram89_run32 := by decide +kernel

private theorem box30300_3_gram89_run : box30300_3_gram87_right.bind (run row30300Orientation.signs 52 0x931090b8b09893b7b37676b5b3659054809375639063973293615361506190516051405193b763b753b772b6b37697b576b576a5b385b285b86572a490425042603253615061321075ba74b9b598ba65b865b465826531656194219498648564a6549654a2549154) = box30300_3_gram89_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x931090b8b09893b7b37676b5b3659054809375639063973293615361506190516051405193b763b753b772b6b37697b576b576a5b385b285b86572a490425042603253615061321075ba74b9b598ba65b865b465826531656194219498648564a6549654a2549154 box30300_3_gram89_run0_eq (box30300_3_gram89_run32_eq)

def box30300_3_gram89 : Tree 12 := .close 52 0x931090b8b09893b7b37676b5b3659054809375639063973293615361506190516051405193b763b753b772b6b37697b576b576a5b385b285b86572a490425042603253615061321075ba74b9b598ba65b865b465826531656194219498648564a6549654a2549154
private theorem box30300_3_gram89_checked : box30300_3_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram87_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram89_run (by decide +kernel)

def box30300_3_gram87 : Tree 12 := .split 8 0x97b5b598428674658265986485649654 4 5 (137108090771051) box30300_3_gram88 box30300_3_gram89
private theorem box30300_3_gram87_checked : box30300_3_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram85_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram87_run box30300_3_gram87_left_eq box30300_3_gram87_right_eq box30300_3_gram88_checked box30300_3_gram89_checked

def box30300_3_gram85 : Tree 12 := .split 9 0x60323210b598968521a48564a2549154b063 5 6 (32076335136944) box30300_3_gram86 box30300_3_gram87
private theorem box30300_3_gram85_checked : box30300_3_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram85_run box30300_3_gram85_left_eq box30300_3_gram85_right_eq box30300_3_gram86_checked box30300_3_gram87_checked

def box30300_3_gram81 : Tree 12 := .split 6 0x316553615310316553625062 4 5 (128421042501182) box30300_3_gram82 box30300_3_gram85
private theorem box30300_3_gram81_checked : box30300_3_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram81_run box30300_3_gram81_left_eq box30300_3_gram81_right_eq box30300_3_gram82_checked box30300_3_gram85_checked

private theorem box30300_3_gram90_run : box30300_3_gram80_right.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram80_right :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram80_right

private def box30300_3_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram80_right 0 0 4 5 (128421042501182) false).map Grid.toRows)
private def box30300_3_gram90_left : Option (Grid 12) := box30300_3_gram90_leftRows.map Grid.ofRows
private theorem box30300_3_gram90_left_eq : splitChild? row30300Orientation.signs box30300_3_gram80_right 0 0 4 5 (128421042501182) false = box30300_3_gram90_left := by decide +kernel

private def box30300_3_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram80_right 0 0 4 5 (128421042501182) true).map Grid.toRows)
private def box30300_3_gram90_right : Option (Grid 12) := box30300_3_gram90_rightRows.map Grid.ofRows
private theorem box30300_3_gram90_right_eq : splitChild? row30300Orientation.signs box30300_3_gram80_right 0 0 4 5 (128421042501182) true = box30300_3_gram90_right := by decide +kernel

private def box30300_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram90_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_3_gram91_run0 : Option (Grid 12) := box30300_3_gram91_run0Rows.map Grid.ofRows
private theorem box30300_3_gram91_run0_eq : (box30300_3_gram90_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_3_gram91_run0 := by decide +kernel

private theorem box30300_3_gram91_run : box30300_3_gram90_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_3_gram91_run0 :=
  box30300_3_gram91_run0_eq

private def box30300_3_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram91_run0 0 0 5 6 (62572475097550) false).map Grid.toRows)
private def box30300_3_gram91_left : Option (Grid 12) := box30300_3_gram91_leftRows.map Grid.ofRows
private theorem box30300_3_gram91_left_eq : splitChild? row30300Orientation.signs box30300_3_gram91_run0 0 0 5 6 (62572475097550) false = box30300_3_gram91_left := by decide +kernel

private def box30300_3_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram91_run0 0 0 5 6 (62572475097550) true).map Grid.toRows)
private def box30300_3_gram91_right : Option (Grid 12) := box30300_3_gram91_rightRows.map Grid.ofRows
private theorem box30300_3_gram91_right_eq : splitChild? row30300Orientation.signs box30300_3_gram91_run0 0 0 5 6 (62572475097550) true = box30300_3_gram91_right := by decide +kernel

private def box30300_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram91_left.bind (run row30300Orientation.signs 18 0xa361a6b13165b19453615320b4655061b5989386b1653165619498648564965453629651))).map Grid.toRows)
private def box30300_3_gram92_run0 : Option (Grid 12) := box30300_3_gram92_run0Rows.map Grid.ofRows
private theorem box30300_3_gram92_run0_eq : (box30300_3_gram91_left.bind (run row30300Orientation.signs 18 0xa361a6b13165b19453615320b4655061b5989386b1653165619498648564965453629651)) = box30300_3_gram92_run0 := by decide +kernel

private theorem box30300_3_gram92_run : box30300_3_gram91_left.bind (run row30300Orientation.signs 18 0xa361a6b13165b19453615320b4655061b5989386b1653165619498648564965453629651) = box30300_3_gram92_run0 :=
  box30300_3_gram92_run0_eq

private def box30300_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram92_run0 0 0 4 5 (119733994231312) false).map Grid.toRows)
private def box30300_3_gram92_left : Option (Grid 12) := box30300_3_gram92_leftRows.map Grid.ofRows
private theorem box30300_3_gram92_left_eq : splitChild? row30300Orientation.signs box30300_3_gram92_run0 0 0 4 5 (119733994231312) false = box30300_3_gram92_left := by decide +kernel

private def box30300_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram92_run0 0 0 4 5 (119733994231312) true).map Grid.toRows)
private def box30300_3_gram92_right : Option (Grid 12) := box30300_3_gram92_rightRows.map Grid.ofRows
private theorem box30300_3_gram92_right_eq : splitChild? row30300Orientation.signs box30300_3_gram92_run0 0 0 4 5 (119733994231312) true = box30300_3_gram92_right := by decide +kernel

private def box30300_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram92_left.bind (run row30300Orientation.signs 32 0x856353626352653263a13120321053a8a3b7a195ba85a985b385b865a36531652194a9549254a96153613120321053a8b598a685b865426531652165619421949864856496549154))).map Grid.toRows)
private def box30300_3_gram93_run0 : Option (Grid 12) := box30300_3_gram93_run0Rows.map Grid.ofRows
private theorem box30300_3_gram93_run0_eq : (box30300_3_gram92_left.bind (run row30300Orientation.signs 32 0x856353626352653263a13120321053a8a3b7a195ba85a985b385b865a36531652194a9549254a96153613120321053a8b598a685b865426531652165619421949864856496549154)) = box30300_3_gram93_run0 := by decide +kernel

private def box30300_3_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram93_run0.bind (run row30300Orientation.signs 4 0x8563536263526532))).map Grid.toRows)
private def box30300_3_gram93_run32 : Option (Grid 12) := box30300_3_gram93_run32Rows.map Grid.ofRows
private theorem box30300_3_gram93_run32_eq : (box30300_3_gram93_run0.bind (run row30300Orientation.signs 4 0x8563536263526532)) = box30300_3_gram93_run32 := by decide +kernel

private theorem box30300_3_gram93_run : box30300_3_gram92_left.bind (run row30300Orientation.signs 36 0x856353626352653263a13120321053a8a3b7a195ba85a985b385b865a36531652194a9549254a96153613120321053a8b598a685b865426531652165619421949864856496549154) = box30300_3_gram93_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x856353626352653263a13120321053a8a3b7a195ba85a985b385b865a36531652194a9549254a96153613120321053a8b598a685b865426531652165619421949864856496549154 box30300_3_gram93_run0_eq (box30300_3_gram93_run32_eq)

def box30300_3_gram93 : Tree 12 := .close 36 0x856353626352653263a13120321053a8a3b7a195ba85a985b385b865a36531652194a9549254a96153613120321053a8b598a685b865426531652165619421949864856496549154
private theorem box30300_3_gram93_checked : box30300_3_gram93.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram92_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram93_run (by decide +kernel)

private def box30300_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram92_right.bind (run row30300Orientation.signs 32 0x72434382437274327240321074b9319893b772a443827042973274324051321074b993b7b3a772b697b5b385b865b465b2654265316572a4816443925042a361936153619251425140515021312075b953a8b598b29874b6b49676a5746582658165316521656194219498648564a6549654a2549154))).map Grid.toRows)
private def box30300_3_gram94_run0 : Option (Grid 12) := box30300_3_gram94_run0Rows.map Grid.ofRows
private theorem box30300_3_gram94_run0_eq : (box30300_3_gram92_right.bind (run row30300Orientation.signs 32 0x72434382437274327240321074b9319893b772a443827042973274324051321074b993b7b3a772b697b5b385b865b465b2654265316572a4816443925042a361936153619251425140515021312075b953a8b598b29874b6b49676a5746582658165316521656194219498648564a6549654a2549154)) = box30300_3_gram94_run0 := by decide +kernel

private def box30300_3_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram94_run0.bind (run row30300Orientation.signs 27 0x72434382437274327240321074b9319893b772a443827042973274324051321074b993b7b3a772b697b5b385b865b465b26542653165))).map Grid.toRows)
private def box30300_3_gram94_run32 : Option (Grid 12) := box30300_3_gram94_run32Rows.map Grid.ofRows
private theorem box30300_3_gram94_run32_eq : (box30300_3_gram94_run0.bind (run row30300Orientation.signs 27 0x72434382437274327240321074b9319893b772a443827042973274324051321074b993b7b3a772b697b5b385b865b465b26542653165)) = box30300_3_gram94_run32 := by decide +kernel

private theorem box30300_3_gram94_run : box30300_3_gram92_right.bind (run row30300Orientation.signs 59 0x72434382437274327240321074b9319893b772a443827042973274324051321074b993b7b3a772b697b5b385b865b465b2654265316572a4816443925042a361936153619251425140515021312075b953a8b598b29874b6b49676a5746582658165316521656194219498648564a6549654a2549154) = box30300_3_gram94_run32 :=
  run_from_eq row30300Orientation.signs 32 27 0x72434382437274327240321074b9319893b772a443827042973274324051321074b993b7b3a772b697b5b385b865b465b2654265316572a4816443925042a361936153619251425140515021312075b953a8b598b29874b6b49676a5746582658165316521656194219498648564a6549654a2549154 box30300_3_gram94_run0_eq (box30300_3_gram94_run32_eq)

def box30300_3_gram94 : Tree 12 := .close 59 0x72434382437274327240321074b9319893b772a443827042973274324051321074b993b7b3a772b697b5b385b865b465b2654265316572a4816443925042a361936153619251425140515021312075b953a8b598b29874b6b49676a5746582658165316521656194219498648564a6549654a2549154
private theorem box30300_3_gram94_checked : box30300_3_gram94.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram92_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram94_run (by decide +kernel)

def box30300_3_gram92 : Tree 12 := .split 18 0xa361a6b13165b19453615320b4655061b5989386b1653165619498648564965453629651 4 5 (119733994231312) box30300_3_gram93 box30300_3_gram94
private theorem box30300_3_gram92_checked : box30300_3_gram92.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram91_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram92_run box30300_3_gram92_left_eq box30300_3_gram92_right_eq box30300_3_gram93_checked box30300_3_gram94_checked

private def box30300_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram91_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165))).map Grid.toRows)
private def box30300_3_gram95_run0 : Option (Grid 12) := box30300_3_gram95_run0Rows.map Grid.ofRows
private theorem box30300_3_gram95_run0_eq : (box30300_3_gram91_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165)) = box30300_3_gram95_run0 := by decide +kernel

private theorem box30300_3_gram95_run : box30300_3_gram91_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165) = box30300_3_gram95_run0 :=
  box30300_3_gram95_run0_eq

private def box30300_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram95_run0 0 0 4 5 (119733994231312) false).map Grid.toRows)
private def box30300_3_gram95_left : Option (Grid 12) := box30300_3_gram95_leftRows.map Grid.ofRows
private theorem box30300_3_gram95_left_eq : splitChild? row30300Orientation.signs box30300_3_gram95_run0 0 0 4 5 (119733994231312) false = box30300_3_gram95_left := by decide +kernel

private def box30300_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram95_run0 0 0 4 5 (119733994231312) true).map Grid.toRows)
private def box30300_3_gram95_right : Option (Grid 12) := box30300_3_gram95_rightRows.map Grid.ofRows
private theorem box30300_3_gram95_right_eq : splitChild? row30300Orientation.signs box30300_3_gram95_run0 0 0 4 5 (119733994231312) true = box30300_3_gram95_right := by decide +kernel

private def box30300_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram95_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a361936153613210539893b7b3a7316572a421949254a6b1ba61a361936174b953a872b697b5a195b4654265a954a942b361a361925142513120b598b2988195a265816521656194219498649654a6b196518265b194856491546154))).map Grid.toRows)
private def box30300_3_gram96_run0 : Option (Grid 12) := box30300_3_gram96_run0Rows.map Grid.ofRows
private theorem box30300_3_gram96_run0_eq : (box30300_3_gram95_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b3859732a361936153613210539893b7b3a7316572a421949254a6b1ba61a361936174b953a872b697b5a195b4654265a954a942b361a361925142513120b598b2988195a265816521656194219498649654a6b196518265b194856491546154)) = box30300_3_gram96_run0 := by decide +kernel

private def box30300_3_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram96_run0.bind (run row30300Orientation.signs 21 0x32103298319893b7b3a7b3859732a361936153613210539893b7b3a7316572a421949254a6b1ba61a361))).map Grid.toRows)
private def box30300_3_gram96_run32 : Option (Grid 12) := box30300_3_gram96_run32Rows.map Grid.ofRows
private theorem box30300_3_gram96_run32_eq : (box30300_3_gram96_run0.bind (run row30300Orientation.signs 21 0x32103298319893b7b3a7b3859732a361936153613210539893b7b3a7316572a421949254a6b1ba61a361)) = box30300_3_gram96_run32 := by decide +kernel

private theorem box30300_3_gram96_run : box30300_3_gram95_left.bind (run row30300Orientation.signs 53 0x32103298319893b7b3a7b3859732a361936153613210539893b7b3a7316572a421949254a6b1ba61a361936174b953a872b697b5a195b4654265a954a942b361a361925142513120b598b2988195a265816521656194219498649654a6b196518265b194856491546154) = box30300_3_gram96_run32 :=
  run_from_eq row30300Orientation.signs 32 21 0x32103298319893b7b3a7b3859732a361936153613210539893b7b3a7316572a421949254a6b1ba61a361936174b953a872b697b5a195b4654265a954a942b361a361925142513120b598b2988195a265816521656194219498649654a6b196518265b194856491546154 box30300_3_gram96_run0_eq (box30300_3_gram96_run32_eq)

def box30300_3_gram96 : Tree 12 := .close 53 0x32103298319893b7b3a7b3859732a361936153613210539893b7b3a7316572a421949254a6b1ba61a361936174b953a872b697b5a195b4654265a954a942b361a361925142513120b598b2988195a265816521656194219498649654a6b196518265b194856491546154
private theorem box30300_3_gram96_checked : box30300_3_gram96.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram95_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram96_run (by decide +kernel)

private def box30300_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram95_right.bind (run row30300Orientation.signs 32 0x314074b9b59897b5b495968598645361405175bab5989685986453425042ba614251405153415021312096852165618498648154439293613140b2988195968574658265b165b194619421948564a6549654a25491544051))).map Grid.toRows)
private def box30300_3_gram97_run0 : Option (Grid 12) := box30300_3_gram97_run0Rows.map Grid.ofRows
private theorem box30300_3_gram97_run0_eq : (box30300_3_gram95_right.bind (run row30300Orientation.signs 32 0x314074b9b59897b5b495968598645361405175bab5989685986453425042ba614251405153415021312096852165618498648154439293613140b2988195968574658265b165b194619421948564a6549654a25491544051)) = box30300_3_gram97_run0 := by decide +kernel

private def box30300_3_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram97_run0.bind (run row30300Orientation.signs 12 0x314074b9b59897b5b495968598645361405175bab5989685))).map Grid.toRows)
private def box30300_3_gram97_run32 : Option (Grid 12) := box30300_3_gram97_run32Rows.map Grid.ofRows
private theorem box30300_3_gram97_run32_eq : (box30300_3_gram97_run0.bind (run row30300Orientation.signs 12 0x314074b9b59897b5b495968598645361405175bab5989685)) = box30300_3_gram97_run32 := by decide +kernel

private theorem box30300_3_gram97_run : box30300_3_gram95_right.bind (run row30300Orientation.signs 44 0x314074b9b59897b5b495968598645361405175bab5989685986453425042ba614251405153415021312096852165618498648154439293613140b2988195968574658265b165b194619421948564a6549654a25491544051) = box30300_3_gram97_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x314074b9b59897b5b495968598645361405175bab5989685986453425042ba614251405153415021312096852165618498648154439293613140b2988195968574658265b165b194619421948564a6549654a25491544051 box30300_3_gram97_run0_eq (box30300_3_gram97_run32_eq)

private def box30300_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram97_run32 0 0 5 6 (70196510087701) false).map Grid.toRows)
private def box30300_3_gram97_left : Option (Grid 12) := box30300_3_gram97_leftRows.map Grid.ofRows
private theorem box30300_3_gram97_left_eq : splitChild? row30300Orientation.signs box30300_3_gram97_run32 0 0 5 6 (70196510087701) false = box30300_3_gram97_left := by decide +kernel

private def box30300_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram97_run32 0 0 5 6 (70196510087701) true).map Grid.toRows)
private def box30300_3_gram97_right : Option (Grid 12) := box30300_3_gram97_rightRows.map Grid.ofRows
private theorem box30300_3_gram97_right_eq : splitChild? row30300Orientation.signs box30300_3_gram97_run32 0 0 5 6 (70196510087701) true = box30300_3_gram97_right := by decide +kernel

private def box30300_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram97_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385b865a36575a4925453427432a6b153613120321075bab59872b64365b2658265426581653165216572a4b19461949864856496545361))).map Grid.toRows)
private def box30300_3_gram98_run0 : Option (Grid 12) := box30300_3_gram98_run0Rows.map Grid.ofRows
private theorem box30300_3_gram98_run0_eq : (box30300_3_gram97_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385b865a36575a4925453427432a6b153613120321075bab59872b64365b2658265426581653165216572a4b19461949864856496545361)) = box30300_3_gram98_run0 := by decide +kernel

private def box30300_3_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram98_run0.bind (run row30300Orientation.signs 2 0x32103298))).map Grid.toRows)
private def box30300_3_gram98_run32 : Option (Grid 12) := box30300_3_gram98_run32Rows.map Grid.ofRows
private theorem box30300_3_gram98_run32_eq : (box30300_3_gram98_run0.bind (run row30300Orientation.signs 2 0x32103298)) = box30300_3_gram98_run32 := by decide +kernel

private theorem box30300_3_gram98_run : box30300_3_gram97_left.bind (run row30300Orientation.signs 34 0x32103298319893b7b3a797b5b385b865a36575a4925453427432a6b153613120321075bab59872b64365b2658265426581653165216572a4b19461949864856496545361) = box30300_3_gram98_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x32103298319893b7b3a797b5b385b865a36575a4925453427432a6b153613120321075bab59872b64365b2658265426581653165216572a4b19461949864856496545361 box30300_3_gram98_run0_eq (box30300_3_gram98_run32_eq)

def box30300_3_gram98 : Tree 12 := .close 34 0x32103298319893b7b3a797b5b385b865a36575a4925453427432a6b153613120321075bab59872b64365b2658265426581653165216572a4b19461949864856496545361
private theorem box30300_3_gram98_checked : box30300_3_gram98.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram97_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram98_run (by decide +kernel)

private def box30300_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram97_right.bind (run row30300Orientation.signs 32 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61976193615361425171303120321075ba63a8b59872b6a98676a571959685ba65a3654365b2658265b165216572a4b194619498648564a654965470636052a6b1))).map Grid.toRows)
private def box30300_3_gram99_run0 : Option (Grid 12) := box30300_3_gram99_run0Rows.map Grid.ofRows
private theorem box30300_3_gram99_run0_eq : (box30300_3_gram97_right.bind (run row30300Orientation.signs 32 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61976193615361425171303120321075ba63a8b59872b6a98676a571959685ba65a3654365b2658265b165216572a4b194619498648564a654965470636052a6b1)) = box30300_3_gram99_run0 := by decide +kernel

private def box30300_3_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram99_run0.bind (run row30300Orientation.signs 32 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61))).map Grid.toRows)
private def box30300_3_gram99_run32 : Option (Grid 12) := box30300_3_gram99_run32Rows.map Grid.ofRows
private theorem box30300_3_gram99_run32_eq : (box30300_3_gram99_run0.bind (run row30300Orientation.signs 32 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61)) = box30300_3_gram99_run32 := by decide +kernel

private def box30300_3_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram99_run32.bind (run row30300Orientation.signs 4 0x7263724343924382))).map Grid.toRows)
private def box30300_3_gram99_run64 : Option (Grid 12) := box30300_3_gram99_run64Rows.map Grid.ofRows
private theorem box30300_3_gram99_run64_eq : (box30300_3_gram99_run32.bind (run row30300Orientation.signs 4 0x7263724343924382)) = box30300_3_gram99_run64 := by decide +kernel

private theorem box30300_3_gram99_run : box30300_3_gram97_right.bind (run row30300Orientation.signs 68 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61976193615361425171303120321075ba63a8b59872b6a98676a571959685ba65a3654365b2658265b165216572a4b194619498648564a654965470636052a6b1) = box30300_3_gram99_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61976193615361425171303120321075ba63a8b59872b6a98676a571959685ba65a3654365b2658265b165216572a4b194619498648564a654965470636052a6b1 box30300_3_gram99_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61 box30300_3_gram99_run32_eq (box30300_3_gram99_run64_eq))

def box30300_3_gram99 : Tree 12 := .close 68 0x7263724343924382743276a14251321074b963a8319893b7b3a772b697b5b495a1957195b3859285b865a365b265216575a472a4618498648164a954438253427432a9b1a6b1ba61976193615361425171303120321075ba63a8b59872b6a98676a571959685ba65a3654365b2658265b165216572a4b194619498648564a654965470636052a6b1
private theorem box30300_3_gram99_checked : box30300_3_gram99.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram97_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram99_run (by decide +kernel)

def box30300_3_gram97 : Tree 12 := .split 44 0x314074b9b59897b5b495968598645361405175bab5989685986453425042ba614251405153415021312096852165618498648154439293613140b2988195968574658265b165b194619421948564a6549654a25491544051 5 6 (70196510087701) box30300_3_gram98 box30300_3_gram99
private theorem box30300_3_gram97_checked : box30300_3_gram97.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram95_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram97_run box30300_3_gram97_left_eq box30300_3_gram97_right_eq box30300_3_gram98_checked box30300_3_gram99_checked

def box30300_3_gram95 : Tree 12 := .split 7 0x93b8b361b1943120b465b1652165 4 5 (119733994231312) box30300_3_gram96 box30300_3_gram97
private theorem box30300_3_gram95_checked : box30300_3_gram95.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram91_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram95_run box30300_3_gram95_left_eq box30300_3_gram95_right_eq box30300_3_gram96_checked box30300_3_gram97_checked

def box30300_3_gram91 : Tree 12 := .split 2 0x21949154 5 6 (62572475097550) box30300_3_gram92 box30300_3_gram95
private theorem box30300_3_gram91_checked : box30300_3_gram91.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram90_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram91_run box30300_3_gram91_left_eq box30300_3_gram91_right_eq box30300_3_gram92_checked box30300_3_gram95_checked

private def box30300_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram90_right.bind (run row30300Orientation.signs 11 0xb194314040518195b46521949654a254915450425041))).map Grid.toRows)
private def box30300_3_gram100_run0 : Option (Grid 12) := box30300_3_gram100_run0Rows.map Grid.ofRows
private theorem box30300_3_gram100_run0_eq : (box30300_3_gram90_right.bind (run row30300Orientation.signs 11 0xb194314040518195b46521949654a254915450425041)) = box30300_3_gram100_run0 := by decide +kernel

private theorem box30300_3_gram100_run : box30300_3_gram90_right.bind (run row30300Orientation.signs 11 0xb194314040518195b46521949654a254915450425041) = box30300_3_gram100_run0 :=
  box30300_3_gram100_run0_eq

private def box30300_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram100_run0 0 0 5 6 (62572475097550) false).map Grid.toRows)
private def box30300_3_gram100_left : Option (Grid 12) := box30300_3_gram100_leftRows.map Grid.ofRows
private theorem box30300_3_gram100_left_eq : splitChild? row30300Orientation.signs box30300_3_gram100_run0 0 0 5 6 (62572475097550) false = box30300_3_gram100_left := by decide +kernel

private def box30300_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram100_run0 0 0 5 6 (62572475097550) true).map Grid.toRows)
private def box30300_3_gram100_right : Option (Grid 12) := box30300_3_gram100_rightRows.map Grid.ofRows
private theorem box30300_3_gram100_right_eq : splitChild? row30300Orientation.signs box30300_3_gram100_run0 0 0 5 6 (62572475097550) true = box30300_3_gram100_right := by decide +kernel

private def box30300_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram100_left.bind (run row30300Orientation.signs 32 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5b4959685b865b2658165216561842184986475bab59842b6b4959685b865b265816561849864ba6193b8b598b298b19896859864a68596857465826581658564))).map Grid.toRows)
private def box30300_3_gram101_run0 : Option (Grid 12) := box30300_3_gram101_run0Rows.map Grid.ofRows
private theorem box30300_3_gram101_run0_eq : (box30300_3_gram100_left.bind (run row30300Orientation.signs 32 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5b4959685b865b2658165216561842184986475bab59842b6b4959685b865b265816561849864ba6193b8b598b298b19896859864a68596857465826581658564)) = box30300_3_gram101_run0 := by decide +kernel

private def box30300_3_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram101_run0.bind (run row30300Orientation.signs 32 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5))).map Grid.toRows)
private def box30300_3_gram101_run32 : Option (Grid 12) := box30300_3_gram101_run32Rows.map Grid.ofRows
private theorem box30300_3_gram101_run32_eq : (box30300_3_gram101_run0.bind (run row30300Orientation.signs 32 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5)) = box30300_3_gram101_run32 := by decide +kernel

private def box30300_3_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram101_run32.bind (run row30300Orientation.signs 32 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184))).map Grid.toRows)
private def box30300_3_gram101_run64 : Option (Grid 12) := box30300_3_gram101_run64Rows.map Grid.ofRows
private theorem box30300_3_gram101_run64_eq : (box30300_3_gram101_run32.bind (run row30300Orientation.signs 32 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184)) = box30300_3_gram101_run64 := by decide +kernel

private def box30300_3_gram101_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram101_run64.bind (run row30300Orientation.signs 25 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b86581652165))).map Grid.toRows)
private def box30300_3_gram101_run96 : Option (Grid 12) := box30300_3_gram101_run96Rows.map Grid.ofRows
private theorem box30300_3_gram101_run96_eq : (box30300_3_gram101_run64.bind (run row30300Orientation.signs 25 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b86581652165)) = box30300_3_gram101_run96 := by decide +kernel

private theorem box30300_3_gram101_run : box30300_3_gram100_left.bind (run row30300Orientation.signs 121 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5b4959685b865b2658165216561842184986475bab59842b6b4959685b865b265816561849864ba6193b8b598b298b19896859864a68596857465826581658564) = box30300_3_gram101_run96 :=
  run_from_eq row30300Orientation.signs 32 89 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5b4959685b865b2658165216561842184986475bab59842b6b4959685b865b265816561849864ba6193b8b598b298b19896859864a68596857465826581658564 box30300_3_gram101_run0_eq (run_from_eq row30300Orientation.signs 32 57 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5 box30300_3_gram101_run32_eq (run_from_eq row30300Orientation.signs 32 25 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184 box30300_3_gram101_run64_eq (box30300_3_gram101_run96_eq)))

def box30300_3_gram101 : Tree 12 := .close 121 0x96539643438243725362635265327432936182309130321074b990b85398319893b763b7b37672a5b3856385b865816521656184986476547583b073807370429732936153619051405150213120321087b974b9b5985398319893b772b642b6b4959685b385b865b2658165216572a46184986450429732743293613120321074b9b59893b772b642b697b5b4959685b385b8654365b2658165216572a46184986453425361312075ba74b9b59842b697b5b4959685b865b2658165216561842184986475bab59842b6b4959685b865b265816561849864ba6193b8b598b298b19896859864a68596857465826581658564
private theorem box30300_3_gram101_checked : box30300_3_gram101.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram101_run (by decide +kernel)

private def box30300_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram100_right.bind (run row30300Orientation.signs 32 0x93b7b37676b576a5b385b86575a453429732936153613120321075ba93b8b59893b772b642b697b5b38592857465b265216575a472a4618498645342ba61536153203210b598b2982198968574658265816561948564a6549654))).map Grid.toRows)
private def box30300_3_gram102_run0 : Option (Grid 12) := box30300_3_gram102_run0Rows.map Grid.ofRows
private theorem box30300_3_gram102_run0_eq : (box30300_3_gram100_right.bind (run row30300Orientation.signs 32 0x93b7b37676b576a5b385b86575a453429732936153613120321075ba93b8b59893b772b642b697b5b38592857465b265216575a472a4618498645342ba61536153203210b598b2982198968574658265816561948564a6549654)) = box30300_3_gram102_run0 := by decide +kernel

private def box30300_3_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram102_run0.bind (run row30300Orientation.signs 13 0x93b7b37676b576a5b385b86575a4534297329361536131203210))).map Grid.toRows)
private def box30300_3_gram102_run32 : Option (Grid 12) := box30300_3_gram102_run32Rows.map Grid.ofRows
private theorem box30300_3_gram102_run32_eq : (box30300_3_gram102_run0.bind (run row30300Orientation.signs 13 0x93b7b37676b576a5b385b86575a4534297329361536131203210)) = box30300_3_gram102_run32 := by decide +kernel

private theorem box30300_3_gram102_run : box30300_3_gram100_right.bind (run row30300Orientation.signs 45 0x93b7b37676b576a5b385b86575a453429732936153613120321075ba93b8b59893b772b642b697b5b38592857465b265216575a472a4618498645342ba61536153203210b598b2982198968574658265816561948564a6549654) = box30300_3_gram102_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0x93b7b37676b576a5b385b86575a453429732936153613120321075ba93b8b59893b772b642b697b5b38592857465b265216575a472a4618498645342ba61536153203210b598b2982198968574658265816561948564a6549654 box30300_3_gram102_run0_eq (box30300_3_gram102_run32_eq)

def box30300_3_gram102 : Tree 12 := .close 45 0x93b7b37676b576a5b385b86575a453429732936153613120321075ba93b8b59893b772b642b697b5b38592857465b265216575a472a4618498645342ba61536153203210b598b2982198968574658265816561948564a6549654
private theorem box30300_3_gram102_checked : box30300_3_gram102.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram102_run (by decide +kernel)

def box30300_3_gram100 : Tree 12 := .split 11 0xb194314040518195b46521949654a254915450425041 5 6 (62572475097550) box30300_3_gram101 box30300_3_gram102
private theorem box30300_3_gram100_checked : box30300_3_gram100.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram90_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram100_run box30300_3_gram100_left_eq box30300_3_gram100_right_eq box30300_3_gram101_checked box30300_3_gram102_checked

def box30300_3_gram90 : Tree 12 := .split 0 0x0 4 5 (128421042501182) box30300_3_gram91 box30300_3_gram100
private theorem box30300_3_gram90_checked : box30300_3_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram80_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram90_run box30300_3_gram90_left_eq box30300_3_gram90_right_eq box30300_3_gram91_checked box30300_3_gram100_checked

def box30300_3_gram80 : Tree 12 := .split 1 0xb594 5 6 (47324405117247) box30300_3_gram81 box30300_3_gram90
theorem box30300_3_gram80_checked : box30300_3_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram79_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram80_run box30300_3_gram80_left_eq box30300_3_gram80_right_eq box30300_3_gram81_checked box30300_3_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
