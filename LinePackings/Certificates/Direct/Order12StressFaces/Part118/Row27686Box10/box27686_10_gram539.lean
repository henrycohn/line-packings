module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram529_right.bind (run row27686Orientation.signs 3 0x213032707031))).map Grid.toRows)
private def box27686_10_gram539_run0 : Option (Grid 12) := box27686_10_gram539_run0Rows.map Grid.ofRows
private theorem box27686_10_gram539_run0_eq : (box27686_10_gram529_right.bind (run row27686Orientation.signs 3 0x213032707031)) = box27686_10_gram539_run0 := by decide +kernel

private theorem box27686_10_gram539_run : box27686_10_gram529_right.bind (run row27686Orientation.signs 3 0x213032707031) = box27686_10_gram539_run0 :=
  box27686_10_gram539_run0_eq

private def box27686_10_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram539_run0 0 0 1 7 (-42338082536306) false).map Grid.toRows)
private def box27686_10_gram539_left : Option (Grid 12) := box27686_10_gram539_leftRows.map Grid.ofRows
private theorem box27686_10_gram539_left_eq : splitChild? row27686Orientation.signs box27686_10_gram539_run0 0 0 1 7 (-42338082536306) false = box27686_10_gram539_left := by decide +kernel

private def box27686_10_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram539_run0 0 0 1 7 (-42338082536306) true).map Grid.toRows)
private def box27686_10_gram539_right : Option (Grid 12) := box27686_10_gram539_rightRows.map Grid.ofRows
private theorem box27686_10_gram539_right_eq : splitChild? row27686Orientation.signs box27686_10_gram539_run0 0 0 1 7 (-42338082536306) true = box27686_10_gram539_right := by decide +kernel

private def box27686_10_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram539_left.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_10_gram540_run0 : Option (Grid 12) := box27686_10_gram540_run0Rows.map Grid.ofRows
private theorem box27686_10_gram540_run0_eq : (box27686_10_gram539_left.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_10_gram540_run0 := by decide +kernel

private theorem box27686_10_gram540_run : box27686_10_gram539_left.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_10_gram540_run0 :=
  box27686_10_gram540_run0_eq

private def box27686_10_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram540_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram540_left : Option (Grid 12) := box27686_10_gram540_leftRows.map Grid.ofRows
private theorem box27686_10_gram540_left_eq : splitChild? row27686Orientation.signs box27686_10_gram540_run0 0 0 1 10 (89047139133544) false = box27686_10_gram540_left := by decide +kernel

private def box27686_10_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram540_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram540_right : Option (Grid 12) := box27686_10_gram540_rightRows.map Grid.ofRows
private theorem box27686_10_gram540_right_eq : splitChild? row27686Orientation.signs box27686_10_gram540_run0 0 0 1 10 (89047139133544) true = box27686_10_gram540_right := by decide +kernel

private def box27686_10_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram540_left.bind (run row27686Orientation.signs 32 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a143918091847187419031403184909810917481939783807387a14371903140319810917481939783917387a1439180919810917497838173807387a1981091749783817387a19180984084a78173807387a1a471))).map Grid.toRows)
private def box27686_10_gram541_run0 : Option (Grid 12) := box27686_10_gram541_run0Rows.map Grid.ofRows
private theorem box27686_10_gram541_run0_eq : (box27686_10_gram540_left.bind (run row27686Orientation.signs 32 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a143918091847187419031403184909810917481939783807387a14371903140319810917481939783917387a1439180919810917497838173807387a1981091749783817387a19180984084a78173807387a1a471)) = box27686_10_gram541_run0 := by decide +kernel

private def box27686_10_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram541_run0.bind (run row27686Orientation.signs 32 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a14391809184718741903140318490981091748193))).map Grid.toRows)
private def box27686_10_gram541_run32 : Option (Grid 12) := box27686_10_gram541_run32Rows.map Grid.ofRows
private theorem box27686_10_gram541_run32_eq : (box27686_10_gram541_run0.bind (run row27686Orientation.signs 32 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a14391809184718741903140318490981091748193)) = box27686_10_gram541_run32 := by decide +kernel

private def box27686_10_gram541_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram541_run32.bind (run row27686Orientation.signs 11 0x90a8a098a087809470949784a084a9749874807387a1))).map Grid.toRows)
private def box27686_10_gram541_run64 : Option (Grid 12) := box27686_10_gram541_run64Rows.map Grid.ofRows
private theorem box27686_10_gram541_run64_eq : (box27686_10_gram541_run32.bind (run row27686Orientation.signs 11 0x90a8a098a087809470949784a084a9749874807387a1)) = box27686_10_gram541_run64 := by decide +kernel

private theorem box27686_10_gram541_run : box27686_10_gram540_left.bind (run row27686Orientation.signs 75 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a143918091847187419031403184909810917481939783807387a14371903140319810917481939783917387a1439180919810917497838173807387a1981091749783817387a19180984084a78173807387a1a471) = box27686_10_gram541_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a143918091847187419031403184909810917481939783807387a14371903140319810917481939783917387a1439180919810917497838173807387a1981091749783817387a19180984084a78173807387a1a471 box27686_10_gram541_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a14391809184718741903140318490981091748193 box27686_10_gram541_run32_eq (box27686_10_gram541_run64_eq))

def box27686_10_gram541 : Tree 12 := .close 75 0x90a8a098a087809470949784a084a9749874807387a1a0919781a481a0814081a9719871a471847187419731903170314031849071849174819397839173807387a143918091847187419031403184909810917481939783807387a14371903140319810917481939783917387a1439180919810917497838173807387a1981091749783817387a19180984084a78173807387a1a471
private theorem box27686_10_gram541_checked : box27686_10_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram540_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram541_run (by decide +kernel)

private def box27686_10_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram540_right.bind (run row27686Orientation.signs 8 0x403187a1437143a787a375a1a471a371))).map Grid.toRows)
private def box27686_10_gram542_run0 : Option (Grid 12) := box27686_10_gram542_run0Rows.map Grid.ofRows
private theorem box27686_10_gram542_run0_eq : (box27686_10_gram540_right.bind (run row27686Orientation.signs 8 0x403187a1437143a787a375a1a471a371)) = box27686_10_gram542_run0 := by decide +kernel

private theorem box27686_10_gram542_run : box27686_10_gram540_right.bind (run row27686Orientation.signs 8 0x403187a1437143a787a375a1a471a371) = box27686_10_gram542_run0 :=
  box27686_10_gram542_run0_eq

private def box27686_10_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram542_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram542_left : Option (Grid 12) := box27686_10_gram542_leftRows.map Grid.ofRows
private theorem box27686_10_gram542_left_eq : splitChild? row27686Orientation.signs box27686_10_gram542_run0 0 0 3 7 (49537980528146) false = box27686_10_gram542_left := by decide +kernel

private def box27686_10_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram542_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram542_right : Option (Grid 12) := box27686_10_gram542_rightRows.map Grid.ofRows
private theorem box27686_10_gram542_right_eq : splitChild? row27686Orientation.signs box27686_10_gram542_run0 0 0 3 7 (49537980528146) true = box27686_10_gram542_right := by decide +kernel

private def box27686_10_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram542_left.bind (run row27686Orientation.signs 32 0x917497838173217387a1213098103210917497839810917497838173217387a12130981032109174978381732173807387a121303210817387a18173217387a19840213032108473817321738073437170313270))).map Grid.toRows)
private def box27686_10_gram543_run0 : Option (Grid 12) := box27686_10_gram543_run0Rows.map Grid.ofRows
private theorem box27686_10_gram543_run0_eq : (box27686_10_gram542_left.bind (run row27686Orientation.signs 32 0x917497838173217387a1213098103210917497839810917497838173217387a12130981032109174978381732173807387a121303210817387a18173217387a19840213032108473817321738073437170313270)) = box27686_10_gram543_run0 := by decide +kernel

private def box27686_10_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram543_run0.bind (run row27686Orientation.signs 10 0x917497838173217387a121309810321091749783))).map Grid.toRows)
private def box27686_10_gram543_run32 : Option (Grid 12) := box27686_10_gram543_run32Rows.map Grid.ofRows
private theorem box27686_10_gram543_run32_eq : (box27686_10_gram543_run0.bind (run row27686Orientation.signs 10 0x917497838173217387a121309810321091749783)) = box27686_10_gram543_run32 := by decide +kernel

private theorem box27686_10_gram543_run : box27686_10_gram542_left.bind (run row27686Orientation.signs 42 0x917497838173217387a1213098103210917497839810917497838173217387a12130981032109174978381732173807387a121303210817387a18173217387a19840213032108473817321738073437170313270) = box27686_10_gram543_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x917497838173217387a1213098103210917497839810917497838173217387a12130981032109174978381732173807387a121303210817387a18173217387a19840213032108473817321738073437170313270 box27686_10_gram543_run0_eq (box27686_10_gram543_run32_eq)

private def box27686_10_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram543_run32 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram543_left : Option (Grid 12) := box27686_10_gram543_leftRows.map Grid.ofRows
private theorem box27686_10_gram543_left_eq : splitChild? row27686Orientation.signs box27686_10_gram543_run32 0 0 1 7 (-54015346685616) false = box27686_10_gram543_left := by decide +kernel

private def box27686_10_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram543_run32 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram543_right : Option (Grid 12) := box27686_10_gram543_rightRows.map Grid.ofRows
private theorem box27686_10_gram543_right_eq : splitChild? row27686Orientation.signs box27686_10_gram543_run32 0 0 1 7 (-54015346685616) true = box27686_10_gram543_right := by decide +kernel

private def box27686_10_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram543_left.bind (run row27686Orientation.signs 27 0xa098a084a9749783a0839873a073807387a18091a48184719731903191748493819397839873917387a19871a471a371437197317031))).map Grid.toRows)
private def box27686_10_gram544_run0 : Option (Grid 12) := box27686_10_gram544_run0Rows.map Grid.ofRows
private theorem box27686_10_gram544_run0_eq : (box27686_10_gram543_left.bind (run row27686Orientation.signs 27 0xa098a084a9749783a0839873a073807387a18091a48184719731903191748493819397839873917387a19871a471a371437197317031)) = box27686_10_gram544_run0 := by decide +kernel

private theorem box27686_10_gram544_run : box27686_10_gram543_left.bind (run row27686Orientation.signs 27 0xa098a084a9749783a0839873a073807387a18091a48184719731903191748493819397839873917387a19871a471a371437197317031) = box27686_10_gram544_run0 :=
  box27686_10_gram544_run0_eq

def box27686_10_gram544 : Tree 12 := .close 27 0xa098a084a9749783a0839873a073807387a18091a48184719731903191748493819397839873917387a19871a471a371437197317031
private theorem box27686_10_gram544_checked : box27686_10_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram543_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram544_run (by decide +kernel)

private def box27686_10_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram543_right.bind (run row27686Orientation.signs 32 0x90616051903161a996b861a5a685a97491749783857387a1a4818571874150419731a621862198402130321061a591749783a2738273817321738073a653635287a184715471537187419031403121306320321091748493a983978384735273917381732173607287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_10_gram545_run0 : Option (Grid 12) := box27686_10_gram545_run0Rows.map Grid.ofRows
private theorem box27686_10_gram545_run0_eq : (box27686_10_gram543_right.bind (run row27686Orientation.signs 32 0x90616051903161a996b861a5a685a97491749783857387a1a4818571874150419731a621862198402130321061a591749783a2738273817321738073a653635287a184715471537187419031403121306320321091748493a983978384735273917381732173607287a175a1a471a37153714371703121303210)) = box27686_10_gram545_run0 := by decide +kernel

private def box27686_10_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram545_run0.bind (run row27686Orientation.signs 29 0x90616051903161a996b861a5a685a97491749783857387a1a4818571874150419731a621862198402130321061a591749783a273827381732173))).map Grid.toRows)
private def box27686_10_gram545_run32 : Option (Grid 12) := box27686_10_gram545_run32Rows.map Grid.ofRows
private theorem box27686_10_gram545_run32_eq : (box27686_10_gram545_run0.bind (run row27686Orientation.signs 29 0x90616051903161a996b861a5a685a97491749783857387a1a4818571874150419731a621862198402130321061a591749783a273827381732173)) = box27686_10_gram545_run32 := by decide +kernel

private theorem box27686_10_gram545_run : box27686_10_gram543_right.bind (run row27686Orientation.signs 61 0x90616051903161a996b861a5a685a97491749783857387a1a4818571874150419731a621862198402130321061a591749783a2738273817321738073a653635287a184715471537187419031403121306320321091748493a983978384735273917381732173607287a175a1a471a37153714371703121303210) = box27686_10_gram545_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x90616051903161a996b861a5a685a97491749783857387a1a4818571874150419731a621862198402130321061a591749783a2738273817321738073a653635287a184715471537187419031403121306320321091748493a983978384735273917381732173607287a175a1a471a37153714371703121303210 box27686_10_gram545_run0_eq (box27686_10_gram545_run32_eq)

def box27686_10_gram545 : Tree 12 := .close 61 0x90616051903161a996b861a5a685a97491749783857387a1a4818571874150419731a621862198402130321061a591749783a2738273817321738073a653635287a184715471537187419031403121306320321091748493a983978384735273917381732173607287a175a1a471a37153714371703121303210
private theorem box27686_10_gram545_checked : box27686_10_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram545_run (by decide +kernel)

def box27686_10_gram543 : Tree 12 := .split 42 0x917497838173217387a1213098103210917497839810917497838173217387a12130981032109174978381732173807387a121303210817387a18173217387a19840213032108473817321738073437170313270 1 7 (-54015346685616) box27686_10_gram544 box27686_10_gram545
private theorem box27686_10_gram543_checked : box27686_10_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram543_run box27686_10_gram543_left_eq box27686_10_gram543_right_eq box27686_10_gram544_checked box27686_10_gram545_checked

private def box27686_10_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram542_right.bind (run row27686Orientation.signs 8 0x98408493403198408473807343717031))).map Grid.toRows)
private def box27686_10_gram546_run0 : Option (Grid 12) := box27686_10_gram546_run0Rows.map Grid.ofRows
private theorem box27686_10_gram546_run0_eq : (box27686_10_gram542_right.bind (run row27686Orientation.signs 8 0x98408493403198408473807343717031)) = box27686_10_gram546_run0 := by decide +kernel

private theorem box27686_10_gram546_run : box27686_10_gram542_right.bind (run row27686Orientation.signs 8 0x98408493403198408473807343717031) = box27686_10_gram546_run0 :=
  box27686_10_gram546_run0_eq

private def box27686_10_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram546_run0 0 0 1 7 (-54015346685616) false).map Grid.toRows)
private def box27686_10_gram546_left : Option (Grid 12) := box27686_10_gram546_leftRows.map Grid.ofRows
private theorem box27686_10_gram546_left_eq : splitChild? row27686Orientation.signs box27686_10_gram546_run0 0 0 1 7 (-54015346685616) false = box27686_10_gram546_left := by decide +kernel

private def box27686_10_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram546_run0 0 0 1 7 (-54015346685616) true).map Grid.toRows)
private def box27686_10_gram546_right : Option (Grid 12) := box27686_10_gram546_rightRows.map Grid.ofRows
private theorem box27686_10_gram546_right_eq : splitChild? row27686Orientation.signs box27686_10_gram546_run0 0 0 1 7 (-54015346685616) true = box27686_10_gram546_right := by decide +kernel

private def box27686_10_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram546_left.bind (run row27686Orientation.signs 18 0xa184817487a184a1a481847187418193987391739731981091748493978387a1a4714371))).map Grid.toRows)
private def box27686_10_gram547_run0 : Option (Grid 12) := box27686_10_gram547_run0Rows.map Grid.ofRows
private theorem box27686_10_gram547_run0_eq : (box27686_10_gram546_left.bind (run row27686Orientation.signs 18 0xa184817487a184a1a481847187418193987391739731981091748493978387a1a4714371)) = box27686_10_gram547_run0 := by decide +kernel

private theorem box27686_10_gram547_run : box27686_10_gram546_left.bind (run row27686Orientation.signs 18 0xa184817487a184a1a481847187418193987391739731981091748493978387a1a4714371) = box27686_10_gram547_run0 :=
  box27686_10_gram547_run0_eq

def box27686_10_gram547 : Tree 12 := .close 18 0xa184817487a184a1a481847187418193987391739731981091748493978387a1a4714371
private theorem box27686_10_gram547_checked : box27686_10_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram546_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram547_run (by decide +kernel)

private def box27686_10_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram546_right.bind (run row27686Orientation.signs 32 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1847187419541903191406320321091749783527381732173984387a184a1547153718741403184a0327084938173a0738073607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_10_gram548_run0 : Option (Grid 12) := box27686_10_gram548_run0Rows.map Grid.ofRows
private theorem box27686_10_gram548_run0_eq : (box27686_10_gram546_right.bind (run row27686Orientation.signs 32 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1847187419541903191406320321091749783527381732173984387a184a1547153718741403184a0327084938173a0738073607287a175a1a471a37143717031)) = box27686_10_gram548_run0 := by decide +kernel

private def box27686_10_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram548_run0.bind (run row27686Orientation.signs 32 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1))).map Grid.toRows)
private def box27686_10_gram548_run32 : Option (Grid 12) := box27686_10_gram548_run32Rows.map Grid.ofRows
private theorem box27686_10_gram548_run32_eq : (box27686_10_gram548_run0.bind (run row27686Orientation.signs 32 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1)) = box27686_10_gram548_run32 := by decide +kernel

private def box27686_10_gram548_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram548_run32.bind (run row27686Orientation.signs 10 0x9765769496749783957375637653645364726352))).map Grid.toRows)
private def box27686_10_gram548_run64 : Option (Grid 12) := box27686_10_gram548_run64Rows.map Grid.ofRows
private theorem box27686_10_gram548_run64_eq : (box27686_10_gram548_run32.bind (run row27686Orientation.signs 10 0x9765769496749783957375637653645364726352)) = box27686_10_gram548_run64 := by decide +kernel

private theorem box27686_10_gram548_run : box27686_10_gram546_right.bind (run row27686Orientation.signs 74 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1847187419541903191406320321091749783527381732173984387a184a1547153718741403184a0327084938173a0738073607287a175a1a471a37143717031) = box27686_10_gram548_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1847187419541903191406320321091749783527381732173984387a184a1547153718741403184a0327084938173a0738073607287a175a1a471a37143717031 box27686_10_gram548_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1 box27686_10_gram548_run32_eq (box27686_10_gram548_run64_eq))

def box27686_10_gram548 : Tree 12 := .close 74 0x9765769496749783957375637653645364726352763287a19571874197314231321063b996b8b39864a5a685917481939783857352732173635287a1862198409140321061a58273817321738073a653635287a1847187419541903191406320321091749783527381732173984387a184a1547153718741403184a0327084938173a0738073607287a175a1a471a37143717031
private theorem box27686_10_gram548_checked : box27686_10_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram546_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram548_run (by decide +kernel)

def box27686_10_gram546 : Tree 12 := .split 8 0x98408493403198408473807343717031 1 7 (-54015346685616) box27686_10_gram547 box27686_10_gram548
private theorem box27686_10_gram546_checked : box27686_10_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram546_run box27686_10_gram546_left_eq box27686_10_gram546_right_eq box27686_10_gram547_checked box27686_10_gram548_checked

def box27686_10_gram542 : Tree 12 := .split 8 0x403187a1437143a787a375a1a471a371 3 7 (49537980528146) box27686_10_gram543 box27686_10_gram546
private theorem box27686_10_gram542_checked : box27686_10_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram542_run box27686_10_gram542_left_eq box27686_10_gram542_right_eq box27686_10_gram543_checked box27686_10_gram546_checked

def box27686_10_gram540 : Tree 12 := .split 3 0x847143717031 1 10 (89047139133544) box27686_10_gram541 box27686_10_gram542
private theorem box27686_10_gram540_checked : box27686_10_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram539_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram540_run box27686_10_gram540_left_eq box27686_10_gram540_right_eq box27686_10_gram541_checked box27686_10_gram542_checked

private def box27686_10_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram539_right.bind (run row27686Orientation.signs 14 0x21303210213032102130321021736372213032102173213032102173))).map Grid.toRows)
private def box27686_10_gram549_run0 : Option (Grid 12) := box27686_10_gram549_run0Rows.map Grid.ofRows
private theorem box27686_10_gram549_run0_eq : (box27686_10_gram539_right.bind (run row27686Orientation.signs 14 0x21303210213032102130321021736372213032102173213032102173)) = box27686_10_gram549_run0 := by decide +kernel

private theorem box27686_10_gram549_run : box27686_10_gram539_right.bind (run row27686Orientation.signs 14 0x21303210213032102130321021736372213032102173213032102173) = box27686_10_gram549_run0 :=
  box27686_10_gram549_run0_eq

private def box27686_10_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram549_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram549_left : Option (Grid 12) := box27686_10_gram549_leftRows.map Grid.ofRows
private theorem box27686_10_gram549_left_eq : splitChild? row27686Orientation.signs box27686_10_gram549_run0 0 0 1 10 (89047139133544) false = box27686_10_gram549_left := by decide +kernel

private def box27686_10_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram549_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram549_right : Option (Grid 12) := box27686_10_gram549_rightRows.map Grid.ofRows
private theorem box27686_10_gram549_right_eq : splitChild? row27686Orientation.signs box27686_10_gram549_run0 0 0 1 10 (89047139133544) true = box27686_10_gram549_right := by decide +kernel

private def box27686_10_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram549_left.bind (run row27686Orientation.signs 4 0x637287a1537175a1))).map Grid.toRows)
private def box27686_10_gram550_run0 : Option (Grid 12) := box27686_10_gram550_run0Rows.map Grid.ofRows
private theorem box27686_10_gram550_run0_eq : (box27686_10_gram549_left.bind (run row27686Orientation.signs 4 0x637287a1537175a1)) = box27686_10_gram550_run0 := by decide +kernel

private theorem box27686_10_gram550_run : box27686_10_gram549_left.bind (run row27686Orientation.signs 4 0x637287a1537175a1) = box27686_10_gram550_run0 :=
  box27686_10_gram550_run0_eq

private def box27686_10_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram550_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram550_left : Option (Grid 12) := box27686_10_gram550_leftRows.map Grid.ofRows
private theorem box27686_10_gram550_left_eq : splitChild? row27686Orientation.signs box27686_10_gram550_run0 0 0 3 7 (49537980528146) false = box27686_10_gram550_left := by decide +kernel

private def box27686_10_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram550_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram550_right : Option (Grid 12) := box27686_10_gram550_rightRows.map Grid.ofRows
private theorem box27686_10_gram550_right_eq : splitChild? row27686Orientation.signs box27686_10_gram550_run0 0 0 3 7 (49537980528146) true = box27686_10_gram550_right := by decide +kernel

private def box27686_10_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram550_left.bind (run row27686Orientation.signs 28 0x2186617561827632862163212130321063a861a5a6858573827387a1a62186212130a27382738173615287a13210527381732173a3715371))).map Grid.toRows)
private def box27686_10_gram551_run0 : Option (Grid 12) := box27686_10_gram551_run0Rows.map Grid.ofRows
private theorem box27686_10_gram551_run0_eq : (box27686_10_gram550_left.bind (run row27686Orientation.signs 28 0x2186617561827632862163212130321063a861a5a6858573827387a1a62186212130a27382738173615287a13210527381732173a3715371)) = box27686_10_gram551_run0 := by decide +kernel

private theorem box27686_10_gram551_run : box27686_10_gram550_left.bind (run row27686Orientation.signs 28 0x2186617561827632862163212130321063a861a5a6858573827387a1a62186212130a27382738173615287a13210527381732173a3715371) = box27686_10_gram551_run0 :=
  box27686_10_gram551_run0_eq

def box27686_10_gram551 : Tree 12 := .close 28 0x2186617561827632862163212130321063a861a5a6858573827387a1a62186212130a27382738173615287a13210527381732173a3715371
private theorem box27686_10_gram551_checked : box27686_10_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram550_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram551_run (by decide +kernel)

private def box27686_10_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram550_right.bind (run row27686Orientation.signs 27 0x862198302130321061a58273527381738073703287a121303210817387a12130321086a58173a653635287a18571527381732173a371))).map Grid.toRows)
private def box27686_10_gram552_run0 : Option (Grid 12) := box27686_10_gram552_run0Rows.map Grid.ofRows
private theorem box27686_10_gram552_run0_eq : (box27686_10_gram550_right.bind (run row27686Orientation.signs 27 0x862198302130321061a58273527381738073703287a121303210817387a12130321086a58173a653635287a18571527381732173a371)) = box27686_10_gram552_run0 := by decide +kernel

private theorem box27686_10_gram552_run : box27686_10_gram550_right.bind (run row27686Orientation.signs 27 0x862198302130321061a58273527381738073703287a121303210817387a12130321086a58173a653635287a18571527381732173a371) = box27686_10_gram552_run0 :=
  box27686_10_gram552_run0_eq

private def box27686_10_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram552_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram552_left : Option (Grid 12) := box27686_10_gram552_leftRows.map Grid.ofRows
private theorem box27686_10_gram552_left_eq : splitChild? row27686Orientation.signs box27686_10_gram552_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram552_left := by decide +kernel

private def box27686_10_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram552_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram552_right : Option (Grid 12) := box27686_10_gram552_rightRows.map Grid.ofRows
private theorem box27686_10_gram552_right_eq : splitChild? row27686Orientation.signs box27686_10_gram552_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram552_right := by decide +kernel

private def box27686_10_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram552_left.bind (run row27686Orientation.signs 32 0xa961a651a621918061a996b8a6856175a9749174a983978386736352763298718571973163a8a685917497838573a2735273a6537653635287a175a18571a471a3715371))).map Grid.toRows)
private def box27686_10_gram553_run0 : Option (Grid 12) := box27686_10_gram553_run0Rows.map Grid.ofRows
private theorem box27686_10_gram553_run0_eq : (box27686_10_gram552_left.bind (run row27686Orientation.signs 32 0xa961a651a621918061a996b8a6856175a9749174a983978386736352763298718571973163a8a685917497838573a2735273a6537653635287a175a18571a471a3715371)) = box27686_10_gram553_run0 := by decide +kernel

private def box27686_10_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram553_run0.bind (run row27686Orientation.signs 2 0xa961a651))).map Grid.toRows)
private def box27686_10_gram553_run32 : Option (Grid 12) := box27686_10_gram553_run32Rows.map Grid.ofRows
private theorem box27686_10_gram553_run32_eq : (box27686_10_gram553_run0.bind (run row27686Orientation.signs 2 0xa961a651)) = box27686_10_gram553_run32 := by decide +kernel

private theorem box27686_10_gram553_run : box27686_10_gram552_left.bind (run row27686Orientation.signs 34 0xa961a651a621918061a996b8a6856175a9749174a983978386736352763298718571973163a8a685917497838573a2735273a6537653635287a175a18571a471a3715371) = box27686_10_gram553_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa961a651a621918061a996b8a6856175a9749174a983978386736352763298718571973163a8a685917497838573a2735273a6537653635287a175a18571a471a3715371 box27686_10_gram553_run0_eq (box27686_10_gram553_run32_eq)

def box27686_10_gram553 : Tree 12 := .close 34 0xa961a651a621918061a996b8a6856175a9749174a983978386736352763298718571973163a8a685917497838573a2735273a6537653635287a175a18571a471a3715371
private theorem box27686_10_gram553_checked : box27686_10_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram553_run (by decide +kernel)

private def box27686_10_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram552_right.bind (run row27686Orientation.signs 23 0x8261213032106187617582738173763287a12130321063a8a685857381732173a6537653635287a175a1a3715371))).map Grid.toRows)
private def box27686_10_gram554_run0 : Option (Grid 12) := box27686_10_gram554_run0Rows.map Grid.ofRows
private theorem box27686_10_gram554_run0_eq : (box27686_10_gram552_right.bind (run row27686Orientation.signs 23 0x8261213032106187617582738173763287a12130321063a8a685857381732173a6537653635287a175a1a3715371)) = box27686_10_gram554_run0 := by decide +kernel

private theorem box27686_10_gram554_run : box27686_10_gram552_right.bind (run row27686Orientation.signs 23 0x8261213032106187617582738173763287a12130321063a8a685857381732173a6537653635287a175a1a3715371) = box27686_10_gram554_run0 :=
  box27686_10_gram554_run0_eq

def box27686_10_gram554 : Tree 12 := .close 23 0x8261213032106187617582738173763287a12130321063a8a685857381732173a6537653635287a175a1a3715371
private theorem box27686_10_gram554_checked : box27686_10_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram554_run (by decide +kernel)

def box27686_10_gram552 : Tree 12 := .split 27 0x862198302130321061a58273527381738073703287a121303210817387a12130321086a58173a653635287a18571527381732173a371 1 7 (-30660818386996) box27686_10_gram553 box27686_10_gram554
private theorem box27686_10_gram552_checked : box27686_10_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram552_run box27686_10_gram552_left_eq box27686_10_gram552_right_eq box27686_10_gram553_checked box27686_10_gram554_checked

def box27686_10_gram550 : Tree 12 := .split 4 0x637287a1537175a1 3 7 (49537980528146) box27686_10_gram551 box27686_10_gram552
private theorem box27686_10_gram550_checked : box27686_10_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram549_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram550_run box27686_10_gram550_left_eq box27686_10_gram550_right_eq box27686_10_gram551_checked box27686_10_gram552_checked

private def box27686_10_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram549_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a16175817387a1817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a15273817387a15371a273817387a175a1a471a371))).map Grid.toRows)
private def box27686_10_gram555_run0 : Option (Grid 12) := box27686_10_gram555_run0Rows.map Grid.ofRows
private theorem box27686_10_gram555_run0_eq : (box27686_10_gram549_right.bind (run row27686Orientation.signs 32 0x817387a1817387a1817387a16175817387a1817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a15273817387a15371a273817387a175a1a471a371)) = box27686_10_gram555_run0 := by decide +kernel

private def box27686_10_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram555_run0.bind (run row27686Orientation.signs 12 0x817387a1817387a1817387a16175817387a1817387a17621))).map Grid.toRows)
private def box27686_10_gram555_run32 : Option (Grid 12) := box27686_10_gram555_run32Rows.map Grid.ofRows
private theorem box27686_10_gram555_run32_eq : (box27686_10_gram555_run0.bind (run row27686Orientation.signs 12 0x817387a1817387a1817387a16175817387a1817387a17621)) = box27686_10_gram555_run32 := by decide +kernel

private theorem box27686_10_gram555_run : box27686_10_gram549_right.bind (run row27686Orientation.signs 44 0x817387a1817387a1817387a16175817387a1817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a15273817387a15371a273817387a175a1a471a371) = box27686_10_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x817387a1817387a1817387a16175817387a1817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a15273817387a15371a273817387a175a1a471a371 box27686_10_gram555_run0_eq (box27686_10_gram555_run32_eq)

private def box27686_10_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram555_run32 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram555_left : Option (Grid 12) := box27686_10_gram555_leftRows.map Grid.ofRows
private theorem box27686_10_gram555_left_eq : splitChild? row27686Orientation.signs box27686_10_gram555_run32 0 0 3 7 (49537980528146) false = box27686_10_gram555_left := by decide +kernel

private def box27686_10_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram555_run32 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram555_right : Option (Grid 12) := box27686_10_gram555_rightRows.map Grid.ofRows
private theorem box27686_10_gram555_right_eq : splitChild? row27686Orientation.signs box27686_10_gram555_run32 0 0 3 7 (49537980528146) true = box27686_10_gram555_right := by decide +kernel

private def box27686_10_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram555_left.bind (run row27686Orientation.signs 32 0x61a26182a681826121303210218661a5a27382738173a382873287a186718261a621321061a5a27381732173873287a18261a6218621762121303210a273827381732173a371))).map Grid.toRows)
private def box27686_10_gram556_run0 : Option (Grid 12) := box27686_10_gram556_run0Rows.map Grid.ofRows
private theorem box27686_10_gram556_run0_eq : (box27686_10_gram555_left.bind (run row27686Orientation.signs 32 0x61a26182a681826121303210218661a5a27382738173a382873287a186718261a621321061a5a27381732173873287a18261a6218621762121303210a273827381732173a371)) = box27686_10_gram556_run0 := by decide +kernel

private def box27686_10_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram556_run0.bind (run row27686Orientation.signs 3 0x61a26182a681))).map Grid.toRows)
private def box27686_10_gram556_run32 : Option (Grid 12) := box27686_10_gram556_run32Rows.map Grid.ofRows
private theorem box27686_10_gram556_run32_eq : (box27686_10_gram556_run0.bind (run row27686Orientation.signs 3 0x61a26182a681)) = box27686_10_gram556_run32 := by decide +kernel

private theorem box27686_10_gram556_run : box27686_10_gram555_left.bind (run row27686Orientation.signs 35 0x61a26182a681826121303210218661a5a27382738173a382873287a186718261a621321061a5a27381732173873287a18261a6218621762121303210a273827381732173a371) = box27686_10_gram556_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61a26182a681826121303210218661a5a27382738173a382873287a186718261a621321061a5a27381732173873287a18261a6218621762121303210a273827381732173a371 box27686_10_gram556_run0_eq (box27686_10_gram556_run32_eq)

def box27686_10_gram556 : Tree 12 := .close 35 0x61a26182a681826121303210218661a5a27382738173a382873287a186718261a621321061a5a27381732173873287a18261a6218621762121303210a273827381732173a371
private theorem box27686_10_gram556_checked : box27686_10_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram556_run (by decide +kernel)

private def box27686_10_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram555_right.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173873287a18261a62186212130321061a5a2738273817387a1a62121303210a2738173217387a18471a37143717031))).map Grid.toRows)
private def box27686_10_gram557_run0 : Option (Grid 12) := box27686_10_gram557_run0Rows.map Grid.ofRows
private theorem box27686_10_gram557_run0_eq : (box27686_10_gram555_right.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173873287a18261a62186212130321061a5a2738273817387a1a62121303210a2738173217387a18471a37143717031)) = box27686_10_gram557_run0 := by decide +kernel

private def box27686_10_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram557_run0.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a3828732))).map Grid.toRows)
private def box27686_10_gram557_run32 : Option (Grid 12) := box27686_10_gram557_run32Rows.map Grid.ofRows
private theorem box27686_10_gram557_run32_eq : (box27686_10_gram557_run0.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a3828732)) = box27686_10_gram557_run32 := by decide +kernel

private def box27686_10_gram557_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram557_run32.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a621))).map Grid.toRows)
private def box27686_10_gram557_run64 : Option (Grid 12) := box27686_10_gram557_run64Rows.map Grid.ofRows
private theorem box27686_10_gram557_run64_eq : (box27686_10_gram557_run32.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a621)) = box27686_10_gram557_run64 := by decide +kernel

private def box27686_10_gram557_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram557_run64.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a38263726072))).map Grid.toRows)
private def box27686_10_gram557_run96 : Option (Grid 12) := box27686_10_gram557_run96Rows.map Grid.ofRows
private theorem box27686_10_gram557_run96_eq : (box27686_10_gram557_run64.bind (run row27686Orientation.signs 32 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a38263726072)) = box27686_10_gram557_run96 := by decide +kernel

private def box27686_10_gram557_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram557_run96.bind (run row27686Orientation.signs 12 0x9064607264a1a68176816081a6414031649096b843a798b6))).map Grid.toRows)
private def box27686_10_gram557_run128 : Option (Grid 12) := box27686_10_gram557_run128Rows.map Grid.ofRows
private theorem box27686_10_gram557_run128_eq : (box27686_10_gram557_run96.bind (run row27686Orientation.signs 12 0x9064607264a1a68176816081a6414031649096b843a798b6)) = box27686_10_gram557_run128 := by decide +kernel

private theorem box27686_10_gram557_run : box27686_10_gram555_right.bind (run row27686Orientation.signs 140 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173873287a18261a62186212130321061a5a2738273817387a1a62121303210a2738173217387a18471a37143717031) = box27686_10_gram557_run128 :=
  run_from_eq row27686Orientation.signs 32 108 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173873287a18261a62186212130321061a5a2738273817387a1a62121303210a2738173217387a18471a37143717031 box27686_10_gram557_run0_eq (run_from_eq row27686Orientation.signs 32 76 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a3828732 box27686_10_gram557_run32_eq (run_from_eq row27686Orientation.signs 32 44 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a621 box27686_10_gram557_run64_eq (run_from_eq row27686Orientation.signs 32 12 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a38263726072 box27686_10_gram557_run96_eq (box27686_10_gram557_run128_eq))))

def box27686_10_gram557 : Tree 12 := .close 140 0x9064607264a1a68176816081a6414031649096b843a798b661a5647381738073a382637260728732763287a176816081a671867182614031a6219840964096b863a884a743a761a56473a273827381738073a382637260728732763287a1768160818671647182614031a6218490984063a884a743a761a5a6858573a273827381738073a38263728732703287a17681867182614031a62176212130321043a761a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173a382873287a18261a6212130321061a5a27382738173873287a18261a62186212130321061a5a2738273817387a1a62121303210a2738173217387a18471a37143717031
private theorem box27686_10_gram557_checked : box27686_10_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram555_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram557_run (by decide +kernel)

def box27686_10_gram555 : Tree 12 := .split 44 0x817387a1817387a1817387a16175817387a1817387a176216175817387a1762161a5817387a1a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a15273817387a15371a273817387a175a1a471a371 3 7 (49537980528146) box27686_10_gram556 box27686_10_gram557
private theorem box27686_10_gram555_checked : box27686_10_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram549_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram555_run box27686_10_gram555_left_eq box27686_10_gram555_right_eq box27686_10_gram556_checked box27686_10_gram557_checked

def box27686_10_gram549 : Tree 12 := .split 14 0x21303210213032102130321021736372213032102173213032102173 1 10 (89047139133544) box27686_10_gram550 box27686_10_gram555
private theorem box27686_10_gram549_checked : box27686_10_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram549_run box27686_10_gram549_left_eq box27686_10_gram549_right_eq box27686_10_gram550_checked box27686_10_gram555_checked

def box27686_10_gram539 : Tree 12 := .split 3 0x213032707031 1 7 (-42338082536306) box27686_10_gram540 box27686_10_gram549
theorem box27686_10_gram539_checked : box27686_10_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram529_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram539_run box27686_10_gram539_left_eq box27686_10_gram539_right_eq box27686_10_gram540_checked box27686_10_gram549_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
