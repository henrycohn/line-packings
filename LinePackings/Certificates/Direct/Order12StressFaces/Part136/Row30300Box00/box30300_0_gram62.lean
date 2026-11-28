module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

/-! # Gram checks for row 30300 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_0_gram62_run : box30300_0_gram61_left.bind (run row30300Orientation.signs 0 0x0) = box30300_0_gram61_left :=
  run_from_zero row30300Orientation.signs 0 box30300_0_gram61_left

private def box30300_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram61_left 0 0 5 6 (45595132707607) false).map Grid.toRows)
private def box30300_0_gram62_left : Option (Grid 12) := box30300_0_gram62_leftRows.map Grid.ofRows
private theorem box30300_0_gram62_left_eq : splitChild? row30300Orientation.signs box30300_0_gram61_left 0 0 5 6 (45595132707607) false = box30300_0_gram62_left := by decide +kernel

private def box30300_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram61_left 0 0 5 6 (45595132707607) true).map Grid.toRows)
private def box30300_0_gram62_right : Option (Grid 12) := box30300_0_gram62_rightRows.map Grid.ofRows
private theorem box30300_0_gram62_right_eq : splitChild? row30300Orientation.signs box30300_0_gram61_left 0 0 5 6 (45595132707607) true = box30300_0_gram62_right := by decide +kernel

private def box30300_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram62_left.bind (run row30300Orientation.signs 4 0x5310316553625062))).map Grid.toRows)
private def box30300_0_gram63_run0 : Option (Grid 12) := box30300_0_gram63_run0Rows.map Grid.ofRows
private theorem box30300_0_gram63_run0_eq : (box30300_0_gram62_left.bind (run row30300Orientation.signs 4 0x5310316553625062)) = box30300_0_gram63_run0 := by decide +kernel

private theorem box30300_0_gram63_run : box30300_0_gram62_left.bind (run row30300Orientation.signs 4 0x5310316553625062) = box30300_0_gram63_run0 :=
  box30300_0_gram63_run0_eq

private def box30300_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram63_run0 0 0 4 5 (127992847400437) false).map Grid.toRows)
private def box30300_0_gram63_left : Option (Grid 12) := box30300_0_gram63_leftRows.map Grid.ofRows
private theorem box30300_0_gram63_left_eq : splitChild? row30300Orientation.signs box30300_0_gram63_run0 0 0 4 5 (127992847400437) false = box30300_0_gram63_left := by decide +kernel

private def box30300_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram63_run0 0 0 4 5 (127992847400437) true).map Grid.toRows)
private def box30300_0_gram63_right : Option (Grid 12) := box30300_0_gram63_rightRows.map Grid.ofRows
private theorem box30300_0_gram63_right_eq : splitChild? row30300Orientation.signs box30300_0_gram63_run0 0 0 4 5 (127992847400437) true = box30300_0_gram63_right := by decide +kernel

private def box30300_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram63_left.bind (run row30300Orientation.signs 32 0x53a8b598316561949864a361506196515320312021506194b054b062506250619651605161949654603296513210b598a6853165b594b1942194856491546154))).map Grid.toRows)
private def box30300_0_gram64_run0 : Option (Grid 12) := box30300_0_gram64_run0Rows.map Grid.ofRows
private theorem box30300_0_gram64_run0_eq : (box30300_0_gram63_left.bind (run row30300Orientation.signs 32 0x53a8b598316561949864a361506196515320312021506194b054b062506250619651605161949654603296513210b598a6853165b594b1942194856491546154)) = box30300_0_gram64_run0 := by decide +kernel

private theorem box30300_0_gram64_run : box30300_0_gram63_left.bind (run row30300Orientation.signs 32 0x53a8b598316561949864a361506196515320312021506194b054b062506250619651605161949654603296513210b598a6853165b594b1942194856491546154) = box30300_0_gram64_run0 :=
  box30300_0_gram64_run0_eq

private def box30300_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram64_run0 0 0 5 6 (29602505390758) false).map Grid.toRows)
private def box30300_0_gram64_left : Option (Grid 12) := box30300_0_gram64_leftRows.map Grid.ofRows
private theorem box30300_0_gram64_left_eq : splitChild? row30300Orientation.signs box30300_0_gram64_run0 0 0 5 6 (29602505390758) false = box30300_0_gram64_left := by decide +kernel

private def box30300_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram64_run0 0 0 5 6 (29602505390758) true).map Grid.toRows)
private def box30300_0_gram64_right : Option (Grid 12) := box30300_0_gram64_rightRows.map Grid.ofRows
private theorem box30300_0_gram64_right_eq : splitChild? row30300Orientation.signs box30300_0_gram64_run0 0 0 5 6 (29602505390758) true = box30300_0_gram64_right := by decide +kernel

private def box30300_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram64_left.bind (run row30300Orientation.signs 7 0x5064506260324051321031655062))).map Grid.toRows)
private def box30300_0_gram65_run0 : Option (Grid 12) := box30300_0_gram65_run0Rows.map Grid.ofRows
private theorem box30300_0_gram65_run0_eq : (box30300_0_gram64_left.bind (run row30300Orientation.signs 7 0x5064506260324051321031655062)) = box30300_0_gram65_run0 := by decide +kernel

private theorem box30300_0_gram65_run : box30300_0_gram64_left.bind (run row30300Orientation.signs 7 0x5064506260324051321031655062) = box30300_0_gram65_run0 :=
  box30300_0_gram65_run0_eq

def box30300_0_gram65 : Tree 12 := .close 7 0x5064506260324051321031655062
private theorem box30300_0_gram65_checked : box30300_0_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram64_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram65_run (by decide +kernel)

private def box30300_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram64_right.bind (run row30300Orientation.signs 32 0xba95a985a964986485a3ba73a65396b1b561b3615361b130312053a8a3b7b3a76385b365a365b16531652165b0656194ba736052a361536150619651312053a8b598a685b36521656194986485646032965153203210))).map Grid.toRows)
private def box30300_0_gram66_run0 : Option (Grid 12) := box30300_0_gram66_run0Rows.map Grid.ofRows
private theorem box30300_0_gram66_run0_eq : (box30300_0_gram64_right.bind (run row30300Orientation.signs 32 0xba95a985a964986485a3ba73a65396b1b561b3615361b130312053a8a3b7b3a76385b365a365b16531652165b0656194ba736052a361536150619651312053a8b598a685b36521656194986485646032965153203210)) = box30300_0_gram66_run0 := by decide +kernel

private def box30300_0_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram66_run0.bind (run row30300Orientation.signs 11 0xba95a985a964986485a3ba73a65396b1b561b3615361))).map Grid.toRows)
private def box30300_0_gram66_run32 : Option (Grid 12) := box30300_0_gram66_run32Rows.map Grid.ofRows
private theorem box30300_0_gram66_run32_eq : (box30300_0_gram66_run0.bind (run row30300Orientation.signs 11 0xba95a985a964986485a3ba73a65396b1b561b3615361)) = box30300_0_gram66_run32 := by decide +kernel

private theorem box30300_0_gram66_run : box30300_0_gram64_right.bind (run row30300Orientation.signs 43 0xba95a985a964986485a3ba73a65396b1b561b3615361b130312053a8a3b7b3a76385b365a365b16531652165b0656194ba736052a361536150619651312053a8b598a685b36521656194986485646032965153203210) = box30300_0_gram66_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0xba95a985a964986485a3ba73a65396b1b561b3615361b130312053a8a3b7b3a76385b365a365b16531652165b0656194ba736052a361536150619651312053a8b598a685b36521656194986485646032965153203210 box30300_0_gram66_run0_eq (box30300_0_gram66_run32_eq)

def box30300_0_gram66 : Tree 12 := .close 43 0xba95a985a964986485a3ba73a65396b1b561b3615361b130312053a8a3b7b3a76385b365a365b16531652165b0656194ba736052a361536150619651312053a8b598a685b36521656194986485646032965153203210
private theorem box30300_0_gram66_checked : box30300_0_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram66_run (by decide +kernel)

def box30300_0_gram64 : Tree 12 := .split 32 0x53a8b598316561949864a361506196515320312021506194b054b062506250619651605161949654603296513210b598a6853165b594b1942194856491546154 5 6 (29602505390758) box30300_0_gram65 box30300_0_gram66
private theorem box30300_0_gram64_checked : box30300_0_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram63_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram64_run box30300_0_gram64_left_eq box30300_0_gram64_right_eq box30300_0_gram65_checked box30300_0_gram66_checked

private def box30300_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram63_right.bind (run row30300Orientation.signs 9 0x60323210b59821a4b5948564a2549154b063))).map Grid.toRows)
private def box30300_0_gram67_run0 : Option (Grid 12) := box30300_0_gram67_run0Rows.map Grid.ofRows
private theorem box30300_0_gram67_run0_eq : (box30300_0_gram63_right.bind (run row30300Orientation.signs 9 0x60323210b59821a4b5948564a2549154b063)) = box30300_0_gram67_run0 := by decide +kernel

private theorem box30300_0_gram67_run : box30300_0_gram63_right.bind (run row30300Orientation.signs 9 0x60323210b59821a4b5948564a2549154b063) = box30300_0_gram67_run0 :=
  box30300_0_gram67_run0_eq

private def box30300_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram67_run0 0 0 5 6 (29602505390758) false).map Grid.toRows)
private def box30300_0_gram67_left : Option (Grid 12) := box30300_0_gram67_leftRows.map Grid.ofRows
private theorem box30300_0_gram67_left_eq : splitChild? row30300Orientation.signs box30300_0_gram67_run0 0 0 5 6 (29602505390758) false = box30300_0_gram67_left := by decide +kernel

private def box30300_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram67_run0 0 0 5 6 (29602505390758) true).map Grid.toRows)
private def box30300_0_gram67_right : Option (Grid 12) := box30300_0_gram67_rightRows.map Grid.ofRows
private theorem box30300_0_gram67_right_eq : splitChild? row30300Orientation.signs box30300_0_gram67_run0 0 0 5 6 (29602505390758) true = box30300_0_gram67_right := by decide +kernel

private def box30300_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram67_left.bind (run row30300Orientation.signs 25 0x60b990b8b8658065906480645064b054603250619051605140513210b598b865b46531656194986485649654536250629651))).map Grid.toRows)
private def box30300_0_gram68_run0 : Option (Grid 12) := box30300_0_gram68_run0Rows.map Grid.ofRows
private theorem box30300_0_gram68_run0_eq : (box30300_0_gram67_left.bind (run row30300Orientation.signs 25 0x60b990b8b8658065906480645064b054603250619051605140513210b598b865b46531656194986485649654536250629651)) = box30300_0_gram68_run0 := by decide +kernel

private theorem box30300_0_gram68_run : box30300_0_gram67_left.bind (run row30300Orientation.signs 25 0x60b990b8b8658065906480645064b054603250619051605140513210b598b865b46531656194986485649654536250629651) = box30300_0_gram68_run0 :=
  box30300_0_gram68_run0_eq

def box30300_0_gram68 : Tree 12 := .close 25 0x60b990b8b8658065906480645064b054603250619051605140513210b598b865b46531656194986485649654536250629651
private theorem box30300_0_gram68_checked : box30300_0_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram68_run (by decide +kernel)

private def box30300_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram67_right.bind (run row30300Orientation.signs 13 0xb59897b5b865603253613210b598316561949864856496549651))).map Grid.toRows)
private def box30300_0_gram69_run0 : Option (Grid 12) := box30300_0_gram69_run0Rows.map Grid.ofRows
private theorem box30300_0_gram69_run0_eq : (box30300_0_gram67_right.bind (run row30300Orientation.signs 13 0xb59897b5b865603253613210b598316561949864856496549651)) = box30300_0_gram69_run0 := by decide +kernel

private theorem box30300_0_gram69_run : box30300_0_gram67_right.bind (run row30300Orientation.signs 13 0xb59897b5b865603253613210b598316561949864856496549651) = box30300_0_gram69_run0 :=
  box30300_0_gram69_run0_eq

private def box30300_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram69_run0 0 0 4 5 (137547471820817) false).map Grid.toRows)
private def box30300_0_gram69_left : Option (Grid 12) := box30300_0_gram69_leftRows.map Grid.ofRows
private theorem box30300_0_gram69_left_eq : splitChild? row30300Orientation.signs box30300_0_gram69_run0 0 0 4 5 (137547471820817) false = box30300_0_gram69_left := by decide +kernel

private def box30300_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram69_run0 0 0 4 5 (137547471820817) true).map Grid.toRows)
private def box30300_0_gram69_right : Option (Grid 12) := box30300_0_gram69_rightRows.map Grid.ofRows
private theorem box30300_0_gram69_right_eq : splitChild? row30300Orientation.signs box30300_0_gram69_run0 0 0 4 5 (137547471820817) true = box30300_0_gram69_right := by decide +kernel

private def box30300_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram69_left.bind (run row30300Orientation.signs 16 0x60b560525061b59860b5b865b0545061b598b865b46561949864856496549154))).map Grid.toRows)
private def box30300_0_gram70_run0 : Option (Grid 12) := box30300_0_gram70_run0Rows.map Grid.ofRows
private theorem box30300_0_gram70_run0_eq : (box30300_0_gram69_left.bind (run row30300Orientation.signs 16 0x60b560525061b59860b5b865b0545061b598b865b46561949864856496549154)) = box30300_0_gram70_run0 := by decide +kernel

private theorem box30300_0_gram70_run : box30300_0_gram69_left.bind (run row30300Orientation.signs 16 0x60b560525061b59860b5b865b0545061b598b865b46561949864856496549154) = box30300_0_gram70_run0 :=
  box30300_0_gram70_run0_eq

def box30300_0_gram70 : Tree 12 := .close 16 0x60b560525061b59860b5b865b0545061b598b865b46561949864856496549154
private theorem box30300_0_gram70_checked : box30300_0_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram69_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram70_run (by decide +kernel)

private def box30300_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram69_right.bind (run row30300Orientation.signs 32 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65b865b4654365b265b165316572a4b054605250425361506175ba74b9b598b29863b74286b385ba65b865b46574658265b194619498648564a6549654a2549154))).map Grid.toRows)
private def box30300_0_gram71_run0 : Option (Grid 12) := box30300_0_gram71_run0Rows.map Grid.ofRows
private theorem box30300_0_gram71_run0_eq : (box30300_0_gram69_right.bind (run row30300Orientation.signs 32 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65b865b4654365b265b165316572a4b054605250425361506175ba74b9b598b29863b74286b385ba65b865b46574658265b194619498648564a6549654a2549154)) = box30300_0_gram71_run0 := by decide +kernel

private def box30300_0_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram71_run0.bind (run row30300Orientation.signs 32 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65))).map Grid.toRows)
private def box30300_0_gram71_run32 : Option (Grid 12) := box30300_0_gram71_run32Rows.map Grid.ofRows
private theorem box30300_0_gram71_run32_eq : (box30300_0_gram71_run0.bind (run row30300Orientation.signs 32 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65)) = box30300_0_gram71_run32 := by decide +kernel

private def box30300_0_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram71_run32.bind (run row30300Orientation.signs 2 0x30b770b6))).map Grid.toRows)
private def box30300_0_gram71_run64 : Option (Grid 12) := box30300_0_gram71_run64Rows.map Grid.ofRows
private theorem box30300_0_gram71_run64_eq : (box30300_0_gram71_run32.bind (run row30300Orientation.signs 2 0x30b770b6)) = box30300_0_gram71_run64 := by decide +kernel

private theorem box30300_0_gram71_run : box30300_0_gram69_right.bind (run row30300Orientation.signs 66 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65b865b4654365b265b165316572a4b054605250425361506175ba74b9b598b29863b74286b385ba65b865b46574658265b194619498648564a6549654a2549154) = box30300_0_gram71_run64 :=
  run_from_eq row30300Orientation.signs 32 34 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65b865b4654365b265b165316572a4b054605250425361506175ba74b9b598b29863b74286b385ba65b865b46574658265b194619498648564a6549654a2549154 box30300_0_gram71_run0_eq (run_from_eq row30300Orientation.signs 32 2 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65 box30300_0_gram71_run32_eq (box30300_0_gram71_run64_eq))

def box30300_0_gram71 : Tree 12 := .close 66 0x30b770b6b37676b560b5b365b065608476547583708380738763704276327432506140515360321075ba87b974b9b59863b753b772b642b621b697b580b560b5b385ba65b865b4654365b265b165316572a4b054605250425361506175ba74b9b598b29863b74286b385ba65b865b46574658265b194619498648564a6549654a2549154
private theorem box30300_0_gram71_checked : box30300_0_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram69_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram71_run (by decide +kernel)

def box30300_0_gram69 : Tree 12 := .split 13 0xb59897b5b865603253613210b598316561949864856496549651 4 5 (137547471820817) box30300_0_gram70 box30300_0_gram71
private theorem box30300_0_gram69_checked : box30300_0_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram69_run box30300_0_gram69_left_eq box30300_0_gram69_right_eq box30300_0_gram70_checked box30300_0_gram71_checked

def box30300_0_gram67 : Tree 12 := .split 9 0x60323210b59821a4b5948564a2549154b063 5 6 (29602505390758) box30300_0_gram68 box30300_0_gram69
private theorem box30300_0_gram67_checked : box30300_0_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram63_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram67_run box30300_0_gram67_left_eq box30300_0_gram67_right_eq box30300_0_gram68_checked box30300_0_gram69_checked

def box30300_0_gram63 : Tree 12 := .split 4 0x5310316553625062 4 5 (127992847400437) box30300_0_gram64 box30300_0_gram67
private theorem box30300_0_gram63_checked : box30300_0_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram63_run box30300_0_gram63_left_eq box30300_0_gram63_right_eq box30300_0_gram64_checked box30300_0_gram67_checked

private theorem box30300_0_gram72_run : box30300_0_gram62_right.bind (run row30300Orientation.signs 0 0x0) = box30300_0_gram62_right :=
  run_from_zero row30300Orientation.signs 0 box30300_0_gram62_right

private def box30300_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram62_right 0 0 4 5 (127992847400437) false).map Grid.toRows)
private def box30300_0_gram72_left : Option (Grid 12) := box30300_0_gram72_leftRows.map Grid.ofRows
private theorem box30300_0_gram72_left_eq : splitChild? row30300Orientation.signs box30300_0_gram62_right 0 0 4 5 (127992847400437) false = box30300_0_gram72_left := by decide +kernel

private def box30300_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram62_right 0 0 4 5 (127992847400437) true).map Grid.toRows)
private def box30300_0_gram72_right : Option (Grid 12) := box30300_0_gram72_rightRows.map Grid.ofRows
private theorem box30300_0_gram72_right_eq : splitChild? row30300Orientation.signs box30300_0_gram62_right 0 0 4 5 (127992847400437) true = box30300_0_gram72_right := by decide +kernel

private def box30300_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram72_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_0_gram73_run0 : Option (Grid 12) := box30300_0_gram73_run0Rows.map Grid.ofRows
private theorem box30300_0_gram73_run0_eq : (box30300_0_gram72_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_0_gram73_run0 := by decide +kernel

private theorem box30300_0_gram73_run : box30300_0_gram72_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_0_gram73_run0 :=
  box30300_0_gram73_run0_eq

private def box30300_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram73_run0 0 0 5 6 (61587760024455) false).map Grid.toRows)
private def box30300_0_gram73_left : Option (Grid 12) := box30300_0_gram73_leftRows.map Grid.ofRows
private theorem box30300_0_gram73_left_eq : splitChild? row30300Orientation.signs box30300_0_gram73_run0 0 0 5 6 (61587760024455) false = box30300_0_gram73_left := by decide +kernel

private def box30300_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram73_run0 0 0 5 6 (61587760024455) true).map Grid.toRows)
private def box30300_0_gram73_right : Option (Grid 12) := box30300_0_gram73_rightRows.map Grid.ofRows
private theorem box30300_0_gram73_right_eq : splitChild? row30300Orientation.signs box30300_0_gram73_run0 0 0 5 6 (61587760024455) true = box30300_0_gram73_right := by decide +kernel

private def box30300_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram73_left.bind (run row30300Orientation.signs 19 0xba73b3a7b36553a8a361536142513120b5989386a68531652165619498648564965453629651))).map Grid.toRows)
private def box30300_0_gram74_run0 : Option (Grid 12) := box30300_0_gram74_run0Rows.map Grid.ofRows
private theorem box30300_0_gram74_run0_eq : (box30300_0_gram73_left.bind (run row30300Orientation.signs 19 0xba73b3a7b36553a8a361536142513120b5989386a68531652165619498648564965453629651)) = box30300_0_gram74_run0 := by decide +kernel

private theorem box30300_0_gram74_run : box30300_0_gram73_left.bind (run row30300Orientation.signs 19 0xba73b3a7b36553a8a361536142513120b5989386a68531652165619498648564965453629651) = box30300_0_gram74_run0 :=
  box30300_0_gram74_run0_eq

private def box30300_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram74_run0 0 0 4 5 (118438222980057) false).map Grid.toRows)
private def box30300_0_gram74_left : Option (Grid 12) := box30300_0_gram74_leftRows.map Grid.ofRows
private theorem box30300_0_gram74_left_eq : splitChild? row30300Orientation.signs box30300_0_gram74_run0 0 0 4 5 (118438222980057) false = box30300_0_gram74_left := by decide +kernel

private def box30300_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram74_run0 0 0 4 5 (118438222980057) true).map Grid.toRows)
private def box30300_0_gram74_right : Option (Grid 12) := box30300_0_gram74_rightRows.map Grid.ofRows
private theorem box30300_0_gram74_right_eq : splitChild? row30300Orientation.signs box30300_0_gram74_run0 0 0 4 5 (118438222980057) true = box30300_0_gram74_right := by decide +kernel

private def box30300_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram74_left.bind (run row30300Orientation.signs 4 0x53a8a3b7ba858564))).map Grid.toRows)
private def box30300_0_gram75_run0 : Option (Grid 12) := box30300_0_gram75_run0Rows.map Grid.ofRows
private theorem box30300_0_gram75_run0_eq : (box30300_0_gram74_left.bind (run row30300Orientation.signs 4 0x53a8a3b7ba858564)) = box30300_0_gram75_run0 := by decide +kernel

private theorem box30300_0_gram75_run : box30300_0_gram74_left.bind (run row30300Orientation.signs 4 0x53a8a3b7ba858564) = box30300_0_gram75_run0 :=
  box30300_0_gram75_run0_eq

def box30300_0_gram75 : Tree 12 := .close 4 0x53a8a3b7ba858564
private theorem box30300_0_gram75_checked : box30300_0_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram74_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram75_run (by decide +kernel)

private def box30300_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram74_right.bind (run row30300Orientation.signs 32 0x432121303120321043b93298319893b7b3a797b5b385b865b465a365436581649254ba73a361936153613120321075ba53a8b598a6856385b86582654265816531652165619421949864856496549154))).map Grid.toRows)
private def box30300_0_gram76_run0 : Option (Grid 12) := box30300_0_gram76_run0Rows.map Grid.ofRows
private theorem box30300_0_gram76_run0_eq : (box30300_0_gram74_right.bind (run row30300Orientation.signs 32 0x432121303120321043b93298319893b7b3a797b5b385b865b465a365436581649254ba73a361936153613120321075ba53a8b598a6856385b86582654265816531652165619421949864856496549154)) = box30300_0_gram76_run0 := by decide +kernel

private def box30300_0_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram76_run0.bind (run row30300Orientation.signs 8 0x432121303120321043b93298319893b7))).map Grid.toRows)
private def box30300_0_gram76_run32 : Option (Grid 12) := box30300_0_gram76_run32Rows.map Grid.ofRows
private theorem box30300_0_gram76_run32_eq : (box30300_0_gram76_run0.bind (run row30300Orientation.signs 8 0x432121303120321043b93298319893b7)) = box30300_0_gram76_run32 := by decide +kernel

private theorem box30300_0_gram76_run : box30300_0_gram74_right.bind (run row30300Orientation.signs 40 0x432121303120321043b93298319893b7b3a797b5b385b865b465a365436581649254ba73a361936153613120321075ba53a8b598a6856385b86582654265816531652165619421949864856496549154) = box30300_0_gram76_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x432121303120321043b93298319893b7b3a797b5b385b865b465a365436581649254ba73a361936153613120321075ba53a8b598a6856385b86582654265816531652165619421949864856496549154 box30300_0_gram76_run0_eq (box30300_0_gram76_run32_eq)

def box30300_0_gram76 : Tree 12 := .close 40 0x432121303120321043b93298319893b7b3a797b5b385b865b465a365436581649254ba73a361936153613120321075ba53a8b598a6856385b86582654265816531652165619421949864856496549154
private theorem box30300_0_gram76_checked : box30300_0_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram76_run (by decide +kernel)

def box30300_0_gram74 : Tree 12 := .split 19 0xba73b3a7b36553a8a361536142513120b5989386a68531652165619498648564965453629651 4 5 (118438222980057) box30300_0_gram75 box30300_0_gram76
private theorem box30300_0_gram74_checked : box30300_0_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram73_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram74_run box30300_0_gram74_left_eq box30300_0_gram74_right_eq box30300_0_gram75_checked box30300_0_gram76_checked

private def box30300_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram73_right.bind (run row30300Orientation.signs 7 0x5320326093b8a361502131202165))).map Grid.toRows)
private def box30300_0_gram77_run0 : Option (Grid 12) := box30300_0_gram77_run0Rows.map Grid.ofRows
private theorem box30300_0_gram77_run0_eq : (box30300_0_gram73_right.bind (run row30300Orientation.signs 7 0x5320326093b8a361502131202165)) = box30300_0_gram77_run0 := by decide +kernel

private theorem box30300_0_gram77_run : box30300_0_gram73_right.bind (run row30300Orientation.signs 7 0x5320326093b8a361502131202165) = box30300_0_gram77_run0 :=
  box30300_0_gram77_run0_eq

private def box30300_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram77_run0 0 0 4 5 (118438222980057) false).map Grid.toRows)
private def box30300_0_gram77_left : Option (Grid 12) := box30300_0_gram77_leftRows.map Grid.ofRows
private theorem box30300_0_gram77_left_eq : splitChild? row30300Orientation.signs box30300_0_gram77_run0 0 0 4 5 (118438222980057) false = box30300_0_gram77_left := by decide +kernel

private def box30300_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram77_run0 0 0 4 5 (118438222980057) true).map Grid.toRows)
private def box30300_0_gram77_right : Option (Grid 12) := box30300_0_gram77_rightRows.map Grid.ofRows
private theorem box30300_0_gram77_right_eq : splitChild? row30300Orientation.signs box30300_0_gram77_run0 0 0 4 5 (118438222980057) true = box30300_0_gram77_right := by decide +kernel

private def box30300_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram77_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b3858164ba61a36193615361a6313120321053a8b598a195816531652165619421949864a95496549254a361a941312053a8a6859685826542652165b194856491546154))).map Grid.toRows)
private def box30300_0_gram78_run0 : Option (Grid 12) := box30300_0_gram78_run0Rows.map Grid.ofRows
private theorem box30300_0_gram78_run0_eq : (box30300_0_gram77_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b3858164ba61a36193615361a6313120321053a8b598a195816531652165619421949864a95496549254a361a941312053a8a6859685826542652165b194856491546154)) = box30300_0_gram78_run0 := by decide +kernel

private def box30300_0_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram78_run0.bind (run row30300Orientation.signs 11 0x93212130312032103298319893b7b3a797b5b3858164))).map Grid.toRows)
private def box30300_0_gram78_run32 : Option (Grid 12) := box30300_0_gram78_run32Rows.map Grid.ofRows
private theorem box30300_0_gram78_run32_eq : (box30300_0_gram78_run0.bind (run row30300Orientation.signs 11 0x93212130312032103298319893b7b3a797b5b3858164)) = box30300_0_gram78_run32 := by decide +kernel

private theorem box30300_0_gram78_run : box30300_0_gram77_left.bind (run row30300Orientation.signs 43 0x93212130312032103298319893b7b3a797b5b3858164ba61a36193615361a6313120321053a8b598a195816531652165619421949864a95496549254a361a941312053a8a6859685826542652165b194856491546154) = box30300_0_gram78_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x93212130312032103298319893b7b3a797b5b3858164ba61a36193615361a6313120321053a8b598a195816531652165619421949864a95496549254a361a941312053a8a6859685826542652165b194856491546154 box30300_0_gram78_run0_eq (box30300_0_gram78_run32_eq)

def box30300_0_gram78 : Tree 12 := .close 43 0x93212130312032103298319893b7b3a797b5b3858164ba61a36193615361a6313120321053a8b598a195816531652165619421949864a95496549254a361a941312053a8a6859685826542652165b194856491546154
private theorem box30300_0_gram78_checked : box30300_0_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram77_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram78_run (by decide +kernel)

private def box30300_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram77_right.bind (run row30300Orientation.signs 7 0x6184819596858165856491545342))).map Grid.toRows)
private def box30300_0_gram79_run0 : Option (Grid 12) := box30300_0_gram79_run0Rows.map Grid.ofRows
private theorem box30300_0_gram79_run0_eq : (box30300_0_gram77_right.bind (run row30300Orientation.signs 7 0x6184819596858165856491545342)) = box30300_0_gram79_run0 := by decide +kernel

private theorem box30300_0_gram79_run : box30300_0_gram77_right.bind (run row30300Orientation.signs 7 0x6184819596858165856491545342) = box30300_0_gram79_run0 :=
  box30300_0_gram79_run0_eq

private def box30300_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram79_run0 0 0 5 6 (69584073682879) false).map Grid.toRows)
private def box30300_0_gram79_left : Option (Grid 12) := box30300_0_gram79_leftRows.map Grid.ofRows
private theorem box30300_0_gram79_left_eq : splitChild? row30300Orientation.signs box30300_0_gram79_run0 0 0 5 6 (69584073682879) false = box30300_0_gram79_left := by decide +kernel

private def box30300_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram79_run0 0 0 5 6 (69584073682879) true).map Grid.toRows)
private def box30300_0_gram79_right : Option (Grid 12) := box30300_0_gram79_rightRows.map Grid.ofRows
private theorem box30300_0_gram79_right_eq : splitChild? row30300Orientation.signs box30300_0_gram79_run0 0 0 5 6 (69584073682879) true = box30300_0_gram79_right := by decide +kernel

private def box30300_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram79_left.bind (run row30300Orientation.signs 23 0x32103298319893b7b3a797b5b385b865a365936153619251312053a8b598a6858265316521656194986485649654))).map Grid.toRows)
private def box30300_0_gram80_run0 : Option (Grid 12) := box30300_0_gram80_run0Rows.map Grid.ofRows
private theorem box30300_0_gram80_run0_eq : (box30300_0_gram79_left.bind (run row30300Orientation.signs 23 0x32103298319893b7b3a797b5b385b865a365936153619251312053a8b598a6858265316521656194986485649654)) = box30300_0_gram80_run0 := by decide +kernel

private theorem box30300_0_gram80_run : box30300_0_gram79_left.bind (run row30300Orientation.signs 23 0x32103298319893b7b3a797b5b385b865a365936153619251312053a8b598a6858265316521656194986485649654) = box30300_0_gram80_run0 :=
  box30300_0_gram80_run0_eq

def box30300_0_gram80 : Tree 12 := .close 23 0x32103298319893b7b3a797b5b385b865a365936153619251312053a8b598a6858265316521656194986485649654
private theorem box30300_0_gram80_checked : box30300_0_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram80_run (by decide +kernel)

private def box30300_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram79_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b365a361936153613120321075b9b598a19531652165618498648164a95496548154a942425153a896859285a265826521656194986485649654))).map Grid.toRows)
private def box30300_0_gram81_run0 : Option (Grid 12) := box30300_0_gram81_run0Rows.map Grid.ofRows
private theorem box30300_0_gram81_run0_eq : (box30300_0_gram79_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b365a361936153613120321075b9b598a19531652165618498648164a95496548154a942425153a896859285a265826521656194986485649654)) = box30300_0_gram81_run0 := by decide +kernel

private def box30300_0_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram81_run0.bind (run row30300Orientation.signs 3 0x321032983198))).map Grid.toRows)
private def box30300_0_gram81_run32 : Option (Grid 12) := box30300_0_gram81_run32Rows.map Grid.ofRows
private theorem box30300_0_gram81_run32_eq : (box30300_0_gram81_run0.bind (run row30300Orientation.signs 3 0x321032983198)) = box30300_0_gram81_run32 := by decide +kernel

private theorem box30300_0_gram81_run : box30300_0_gram79_right.bind (run row30300Orientation.signs 35 0x32103298319893b7b3a797b5b365a361936153613120321075b9b598a19531652165618498648164a95496548154a942425153a896859285a265826521656194986485649654) = box30300_0_gram81_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0x32103298319893b7b3a797b5b365a361936153613120321075b9b598a19531652165618498648164a95496548154a942425153a896859285a265826521656194986485649654 box30300_0_gram81_run0_eq (box30300_0_gram81_run32_eq)

def box30300_0_gram81 : Tree 12 := .close 35 0x32103298319893b7b3a797b5b365a361936153613120321075b9b598a19531652165618498648164a95496548154a942425153a896859285a265826521656194986485649654
private theorem box30300_0_gram81_checked : box30300_0_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram81_run (by decide +kernel)

def box30300_0_gram79 : Tree 12 := .split 7 0x6184819596858165856491545342 5 6 (69584073682879) box30300_0_gram80 box30300_0_gram81
private theorem box30300_0_gram79_checked : box30300_0_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram79_run box30300_0_gram79_left_eq box30300_0_gram79_right_eq box30300_0_gram80_checked box30300_0_gram81_checked

def box30300_0_gram77 : Tree 12 := .split 7 0x5320326093b8a361502131202165 4 5 (118438222980057) box30300_0_gram78 box30300_0_gram79
private theorem box30300_0_gram77_checked : box30300_0_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram73_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram77_run box30300_0_gram77_left_eq box30300_0_gram77_right_eq box30300_0_gram78_checked box30300_0_gram79_checked

def box30300_0_gram73 : Tree 12 := .split 2 0x21949154 5 6 (61587760024455) box30300_0_gram74 box30300_0_gram77
private theorem box30300_0_gram73_checked : box30300_0_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram72_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram73_run box30300_0_gram73_left_eq box30300_0_gram73_right_eq box30300_0_gram74_checked box30300_0_gram77_checked

private def box30300_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram72_right.bind (run row30300Orientation.signs 11 0x314040518195b46521a4a6549654a254915450425041))).map Grid.toRows)
private def box30300_0_gram82_run0 : Option (Grid 12) := box30300_0_gram82_run0Rows.map Grid.ofRows
private theorem box30300_0_gram82_run0_eq : (box30300_0_gram72_right.bind (run row30300Orientation.signs 11 0x314040518195b46521a4a6549654a254915450425041)) = box30300_0_gram82_run0 := by decide +kernel

private theorem box30300_0_gram82_run : box30300_0_gram72_right.bind (run row30300Orientation.signs 11 0x314040518195b46521a4a6549654a254915450425041) = box30300_0_gram82_run0 :=
  box30300_0_gram82_run0_eq

private def box30300_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram82_run0 0 0 5 6 (61587760024455) false).map Grid.toRows)
private def box30300_0_gram82_left : Option (Grid 12) := box30300_0_gram82_leftRows.map Grid.ofRows
private theorem box30300_0_gram82_left_eq : splitChild? row30300Orientation.signs box30300_0_gram82_run0 0 0 5 6 (61587760024455) false = box30300_0_gram82_left := by decide +kernel

private def box30300_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram82_run0 0 0 5 6 (61587760024455) true).map Grid.toRows)
private def box30300_0_gram82_right : Option (Grid 12) := box30300_0_gram82_rightRows.map Grid.ofRows
private theorem box30300_0_gram82_right_eq : splitChild? row30300Orientation.signs box30300_0_gram82_run0 0 0 5 6 (61587760024455) true = box30300_0_gram82_right := by decide +kernel

private def box30300_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram82_left.bind (run row30300Orientation.signs 28 0xb19474b993b8b59842b697b5b4959685b865b26581656184986453615320b59896858165618498643260b298968574658265816585646052))).map Grid.toRows)
private def box30300_0_gram83_run0 : Option (Grid 12) := box30300_0_gram83_run0Rows.map Grid.ofRows
private theorem box30300_0_gram83_run0_eq : (box30300_0_gram82_left.bind (run row30300Orientation.signs 28 0xb19474b993b8b59842b697b5b4959685b865b26581656184986453615320b59896858165618498643260b298968574658265816585646052)) = box30300_0_gram83_run0 := by decide +kernel

private theorem box30300_0_gram83_run : box30300_0_gram82_left.bind (run row30300Orientation.signs 28 0xb19474b993b8b59842b697b5b4959685b865b26581656184986453615320b59896858165618498643260b298968574658265816585646052) = box30300_0_gram83_run0 :=
  box30300_0_gram83_run0_eq

private def box30300_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram83_run0 0 0 4 5 (137547471820817) false).map Grid.toRows)
private def box30300_0_gram83_left : Option (Grid 12) := box30300_0_gram83_leftRows.map Grid.ofRows
private theorem box30300_0_gram83_left_eq : splitChild? row30300Orientation.signs box30300_0_gram83_run0 0 0 4 5 (137547471820817) false = box30300_0_gram83_left := by decide +kernel

private def box30300_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram83_run0 0 0 4 5 (137547471820817) true).map Grid.toRows)
private def box30300_0_gram83_right : Option (Grid 12) := box30300_0_gram83_rightRows.map Grid.ofRows
private theorem box30300_0_gram83_right_eq : splitChild? row30300Orientation.signs box30300_0_gram83_run0 0 0 4 5 (137547471820817) true = box30300_0_gram83_right := by decide +kernel

private def box30300_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram83_left.bind (run row30300Orientation.signs 32 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465b26572a4439253425042a36193615361925142515021312075ba74b9b59897b58195a685b865b46582658165316521656194219498648564965491545342ba61))).map Grid.toRows)
private def box30300_0_gram84_run0 : Option (Grid 12) := box30300_0_gram84_run0Rows.map Grid.ofRows
private theorem box30300_0_gram84_run0_eq : (box30300_0_gram83_left.bind (run row30300Orientation.signs 32 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465b26572a4439253425042a36193615361925142515021312075ba74b9b59897b58195a685b865b46582658165316521656194219498648564965491545342ba61)) = box30300_0_gram84_run0 := by decide +kernel

private def box30300_0_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram84_run0.bind (run row30300Orientation.signs 32 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465))).map Grid.toRows)
private def box30300_0_gram84_run32 : Option (Grid 12) := box30300_0_gram84_run32Rows.map Grid.ofRows
private theorem box30300_0_gram84_run32_eq : (box30300_0_gram84_run0.bind (run row30300Orientation.signs 32 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465)) = box30300_0_gram84_run32 := by decide +kernel

private def box30300_0_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram84_run32.bind (run row30300Orientation.signs 4 0x3190312090b83298))).map Grid.toRows)
private def box30300_0_gram84_run64 : Option (Grid 12) := box30300_0_gram84_run64Rows.map Grid.ofRows
private theorem box30300_0_gram84_run64_eq : (box30300_0_gram84_run32.bind (run row30300Orientation.signs 4 0x3190312090b83298)) = box30300_0_gram84_run64 := by decide +kernel

private theorem box30300_0_gram84_run : box30300_0_gram83_left.bind (run row30300Orientation.signs 68 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465b26572a4439253425042a36193615361925142515021312075ba74b9b59897b58195a685b865b46582658165316521656194219498648564965491545342ba61) = box30300_0_gram84_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465b26572a4439253425042a36193615361925142515021312075ba74b9b59897b58195a685b865b46582658165316521656194219498648564965491545342ba61 box30300_0_gram84_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465 box30300_0_gram84_run32_eq (box30300_0_gram84_run64_eq))

def box30300_0_gram84 : Tree 12 := .close 68 0x3190312090b83298319893b7b3a7b865a3659254b073807380427042973274329361536190514051321087b974b9b598319893b763b753b7b3a772b642b697b5a6b5b385b865b465b26572a4439253425042a36193615361925142515021312075ba74b9b59897b58195a685b865b46582658165316521656194219498648564965491545342ba61
private theorem box30300_0_gram84_checked : box30300_0_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram83_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram84_run (by decide +kernel)

private def box30300_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram83_right.bind (run row30300Orientation.signs 32 0x93b7b37697b576b576a5b385b86575a453427432936153613120321075bab59872b642b6b2a5b495ba65b865b4654365b2653165216572a461942194618498648564a6549654a254915481545342))).map Grid.toRows)
private def box30300_0_gram85_run0 : Option (Grid 12) := box30300_0_gram85_run0Rows.map Grid.ofRows
private theorem box30300_0_gram85_run0_eq : (box30300_0_gram83_right.bind (run row30300Orientation.signs 32 0x93b7b37697b576b576a5b385b86575a453427432936153613120321075bab59872b642b6b2a5b495ba65b865b4654365b2653165216572a461942194618498648564a6549654a254915481545342)) = box30300_0_gram85_run0 := by decide +kernel

private def box30300_0_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram85_run0.bind (run row30300Orientation.signs 7 0x93b7b37697b576b576a5b385b865))).map Grid.toRows)
private def box30300_0_gram85_run32 : Option (Grid 12) := box30300_0_gram85_run32Rows.map Grid.ofRows
private theorem box30300_0_gram85_run32_eq : (box30300_0_gram85_run0.bind (run row30300Orientation.signs 7 0x93b7b37697b576b576a5b385b865)) = box30300_0_gram85_run32 := by decide +kernel

private theorem box30300_0_gram85_run : box30300_0_gram83_right.bind (run row30300Orientation.signs 39 0x93b7b37697b576b576a5b385b86575a453427432936153613120321075bab59872b642b6b2a5b495ba65b865b4654365b2653165216572a461942194618498648564a6549654a254915481545342) = box30300_0_gram85_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x93b7b37697b576b576a5b385b86575a453427432936153613120321075bab59872b642b6b2a5b495ba65b865b4654365b2653165216572a461942194618498648564a6549654a254915481545342 box30300_0_gram85_run0_eq (box30300_0_gram85_run32_eq)

def box30300_0_gram85 : Tree 12 := .close 39 0x93b7b37697b576b576a5b385b86575a453427432936153613120321075bab59872b642b6b2a5b495ba65b865b4654365b2653165216572a461942194618498648564a6549654a254915481545342
private theorem box30300_0_gram85_checked : box30300_0_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram83_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram85_run (by decide +kernel)

def box30300_0_gram83 : Tree 12 := .split 28 0xb19474b993b8b59842b697b5b4959685b865b26581656184986453615320b59896858165618498643260b298968574658265816585646052 4 5 (137547471820817) box30300_0_gram84 box30300_0_gram85
private theorem box30300_0_gram83_checked : box30300_0_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram82_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram83_run box30300_0_gram83_left_eq box30300_0_gram83_right_eq box30300_0_gram84_checked box30300_0_gram85_checked

private def box30300_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram82_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b165216575a472a4619421946184986485648164965491545042ba6153614251532031203210b598b29874b6548676a5a6859685746582658165216561948564a6549654))).map Grid.toRows)
private def box30300_0_gram86_run0 : Option (Grid 12) := box30300_0_gram86_run0Rows.map Grid.ofRows
private theorem box30300_0_gram86_run0_eq : (box30300_0_gram82_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b165216575a472a4619421946184986485648164965491545042ba6153614251532031203210b598b29874b6548676a5a6859685746582658165216561948564a6549654)) = box30300_0_gram86_run0 := by decide +kernel

private def box30300_0_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram86_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b1652165))).map Grid.toRows)
private def box30300_0_gram86_run32 : Option (Grid 12) := box30300_0_gram86_run32Rows.map Grid.ofRows
private theorem box30300_0_gram86_run32_eq : (box30300_0_gram86_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b1652165)) = box30300_0_gram86_run32 := by decide +kernel

private def box30300_0_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram86_run32.bind (run row30300Orientation.signs 20 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b8652165))).map Grid.toRows)
private def box30300_0_gram86_run64 : Option (Grid 12) := box30300_0_gram86_run64Rows.map Grid.ofRows
private theorem box30300_0_gram86_run64_eq : (box30300_0_gram86_run32.bind (run row30300Orientation.signs 20 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b8652165)) = box30300_0_gram86_run64 := by decide +kernel

private theorem box30300_0_gram86_run : box30300_0_gram82_right.bind (run row30300Orientation.signs 84 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b165216575a472a4619421946184986485648164965491545042ba6153614251532031203210b598b29874b6548676a5a6859685746582658165216561948564a6549654) = box30300_0_gram86_run64 :=
  run_from_eq row30300Orientation.signs 32 52 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b165216575a472a4619421946184986485648164965491545042ba6153614251532031203210b598b29874b6548676a5a6859685746582658165216561948564a6549654 box30300_0_gram86_run0_eq (run_from_eq row30300Orientation.signs 32 20 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b1652165 box30300_0_gram86_run32_eq (box30300_0_gram86_run64_eq))

def box30300_0_gram86 : Tree 12 := .close 84 0x93b7b3a7b385b865536297329361a3403240312063a8b598a3b793b753b797b5b3859285b865216575a472a4618498648164a04343825342a0427432a6b1a3615361425140513120321075ba74b9b598b19872b697b5b495b195819596854365b2658265b165216575a472a4619421946184986485648164965491545042ba6153614251532031203210b598b29874b6548676a5a6859685746582658165216561948564a6549654
private theorem box30300_0_gram86_checked : box30300_0_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram82_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram86_run (by decide +kernel)

def box30300_0_gram82 : Tree 12 := .split 11 0x314040518195b46521a4a6549654a254915450425041 5 6 (61587760024455) box30300_0_gram83 box30300_0_gram86
private theorem box30300_0_gram82_checked : box30300_0_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram72_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram82_run box30300_0_gram82_left_eq box30300_0_gram82_right_eq box30300_0_gram83_checked box30300_0_gram86_checked

def box30300_0_gram72 : Tree 12 := .split 0 0x0 4 5 (127992847400437) box30300_0_gram73 box30300_0_gram82
private theorem box30300_0_gram72_checked : box30300_0_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram72_run box30300_0_gram72_left_eq box30300_0_gram72_right_eq box30300_0_gram73_checked box30300_0_gram82_checked

def box30300_0_gram62 : Tree 12 := .split 0 0x0 5 6 (45595132707607) box30300_0_gram63 box30300_0_gram72
theorem box30300_0_gram62_checked : box30300_0_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram62_run box30300_0_gram62_left_eq box30300_0_gram62_right_eq box30300_0_gram63_checked box30300_0_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
