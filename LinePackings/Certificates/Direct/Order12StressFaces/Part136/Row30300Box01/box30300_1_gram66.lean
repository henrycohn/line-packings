module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

/-! # Gram checks for row 30300 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_1_gram66_run : box30300_1_gram65_left.bind (run row30300Orientation.signs 0 0x0) = box30300_1_gram65_left :=
  run_from_zero row30300Orientation.signs 0 box30300_1_gram65_left

private def box30300_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram65_left 0 0 5 6 (46173810600774) false).map Grid.toRows)
private def box30300_1_gram66_left : Option (Grid 12) := box30300_1_gram66_leftRows.map Grid.ofRows
private theorem box30300_1_gram66_left_eq : splitChild? row30300Orientation.signs box30300_1_gram65_left 0 0 5 6 (46173810600774) false = box30300_1_gram66_left := by decide +kernel

private def box30300_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram65_left 0 0 5 6 (46173810600774) true).map Grid.toRows)
private def box30300_1_gram66_right : Option (Grid 12) := box30300_1_gram66_rightRows.map Grid.ofRows
private theorem box30300_1_gram66_right_eq : splitChild? row30300Orientation.signs box30300_1_gram65_left 0 0 5 6 (46173810600774) true = box30300_1_gram66_right := by decide +kernel

private def box30300_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram66_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062))).map Grid.toRows)
private def box30300_1_gram67_run0 : Option (Grid 12) := box30300_1_gram67_run0Rows.map Grid.ofRows
private theorem box30300_1_gram67_run0_eq : (box30300_1_gram66_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062)) = box30300_1_gram67_run0 := by decide +kernel

private theorem box30300_1_gram67_run : box30300_1_gram66_left.bind (run row30300Orientation.signs 6 0x316553615310316553625062) = box30300_1_gram67_run0 :=
  box30300_1_gram67_run0_eq

private def box30300_1_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram67_run0 0 0 4 5 (128137714335630) false).map Grid.toRows)
private def box30300_1_gram67_left : Option (Grid 12) := box30300_1_gram67_leftRows.map Grid.ofRows
private theorem box30300_1_gram67_left_eq : splitChild? row30300Orientation.signs box30300_1_gram67_run0 0 0 4 5 (128137714335630) false = box30300_1_gram67_left := by decide +kernel

private def box30300_1_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram67_run0 0 0 4 5 (128137714335630) true).map Grid.toRows)
private def box30300_1_gram67_right : Option (Grid 12) := box30300_1_gram67_rightRows.map Grid.ofRows
private theorem box30300_1_gram67_right_eq : splitChild? row30300Orientation.signs box30300_1_gram67_run0 0 0 4 5 (128137714335630) true = box30300_1_gram67_right := by decide +kernel

private def box30300_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram67_left.bind (run row30300Orientation.signs 21 0xa361506121506194b062506260526032506196513210b29831656194986496549651b594b19421949154))).map Grid.toRows)
private def box30300_1_gram68_run0 : Option (Grid 12) := box30300_1_gram68_run0Rows.map Grid.ofRows
private theorem box30300_1_gram68_run0_eq : (box30300_1_gram67_left.bind (run row30300Orientation.signs 21 0xa361506121506194b062506260526032506196513210b29831656194986496549651b594b19421949154)) = box30300_1_gram68_run0 := by decide +kernel

private theorem box30300_1_gram68_run : box30300_1_gram67_left.bind (run row30300Orientation.signs 21 0xa361506121506194b062506260526032506196513210b29831656194986496549651b594b19421949154) = box30300_1_gram68_run0 :=
  box30300_1_gram68_run0_eq

private def box30300_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram68_run0 0 0 5 6 (30427272415207) false).map Grid.toRows)
private def box30300_1_gram68_left : Option (Grid 12) := box30300_1_gram68_leftRows.map Grid.ofRows
private theorem box30300_1_gram68_left_eq : splitChild? row30300Orientation.signs box30300_1_gram68_run0 0 0 5 6 (30427272415207) false = box30300_1_gram68_left := by decide +kernel

private def box30300_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram68_run0 0 0 5 6 (30427272415207) true).map Grid.toRows)
private def box30300_1_gram68_right : Option (Grid 12) := box30300_1_gram68_rightRows.map Grid.ofRows
private theorem box30300_1_gram68_right_eq : splitChild? row30300Orientation.signs box30300_1_gram68_run0 0 0 5 6 (30427272415207) true = box30300_1_gram68_right := by decide +kernel

private def box30300_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram68_left.bind (run row30300Orientation.signs 7 0x5064506260324051321031655062))).map Grid.toRows)
private def box30300_1_gram69_run0 : Option (Grid 12) := box30300_1_gram69_run0Rows.map Grid.ofRows
private theorem box30300_1_gram69_run0_eq : (box30300_1_gram68_left.bind (run row30300Orientation.signs 7 0x5064506260324051321031655062)) = box30300_1_gram69_run0 := by decide +kernel

private theorem box30300_1_gram69_run : box30300_1_gram68_left.bind (run row30300Orientation.signs 7 0x5064506260324051321031655062) = box30300_1_gram69_run0 :=
  box30300_1_gram69_run0_eq

def box30300_1_gram69 : Tree 12 := .close 7 0x5064506260324051321031655062
private theorem box30300_1_gram69_checked : box30300_1_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram69_run (by decide +kernel)

private def box30300_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram68_right.bind (run row30300Orientation.signs 32 0xb3a7b365a365ba73a653ba61b561b3615361b13053a8b598a3b7b3a76385b865b365a365b165a1653165b0656194986460526032ba615361506196513120321053a8b598b198b098a685816521658065619498648564a3526032965153203210))).map Grid.toRows)
private def box30300_1_gram70_run0 : Option (Grid 12) := box30300_1_gram70_run0Rows.map Grid.ofRows
private theorem box30300_1_gram70_run0_eq : (box30300_1_gram68_right.bind (run row30300Orientation.signs 32 0xb3a7b365a365ba73a653ba61b561b3615361b13053a8b598a3b7b3a76385b865b365a365b165a1653165b0656194986460526032ba615361506196513120321053a8b598b198b098a685816521658065619498648564a3526032965153203210)) = box30300_1_gram70_run0 := by decide +kernel

private def box30300_1_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram70_run0.bind (run row30300Orientation.signs 16 0xb3a7b365a365ba73a653ba61b561b3615361b13053a8b598a3b7b3a76385b865))).map Grid.toRows)
private def box30300_1_gram70_run32 : Option (Grid 12) := box30300_1_gram70_run32Rows.map Grid.ofRows
private theorem box30300_1_gram70_run32_eq : (box30300_1_gram70_run0.bind (run row30300Orientation.signs 16 0xb3a7b365a365ba73a653ba61b561b3615361b13053a8b598a3b7b3a76385b865)) = box30300_1_gram70_run32 := by decide +kernel

private theorem box30300_1_gram70_run : box30300_1_gram68_right.bind (run row30300Orientation.signs 48 0xb3a7b365a365ba73a653ba61b561b3615361b13053a8b598a3b7b3a76385b865b365a365b165a1653165b0656194986460526032ba615361506196513120321053a8b598b198b098a685816521658065619498648564a3526032965153203210) = box30300_1_gram70_run32 :=
  run_from_eq row30300Orientation.signs 32 16 0xb3a7b365a365ba73a653ba61b561b3615361b13053a8b598a3b7b3a76385b865b365a365b165a1653165b0656194986460526032ba615361506196513120321053a8b598b198b098a685816521658065619498648564a3526032965153203210 box30300_1_gram70_run0_eq (box30300_1_gram70_run32_eq)

def box30300_1_gram70 : Tree 12 := .close 48 0xb3a7b365a365ba73a653ba61b561b3615361b13053a8b598a3b7b3a76385b865b365a365b165a1653165b0656194986460526032ba615361506196513120321053a8b598b198b098a685816521658065619498648564a3526032965153203210
private theorem box30300_1_gram70_checked : box30300_1_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram70_run (by decide +kernel)

def box30300_1_gram68 : Tree 12 := .split 21 0xa361506121506194b062506260526032506196513210b29831656194986496549651b594b19421949154 5 6 (30427272415207) box30300_1_gram69 box30300_1_gram70
private theorem box30300_1_gram68_checked : box30300_1_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram67_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram68_run box30300_1_gram68_left_eq box30300_1_gram68_right_eq box30300_1_gram69_checked box30300_1_gram70_checked

private def box30300_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram67_right.bind (run row30300Orientation.signs 8 0x60323210b59821a4b59485649154b063))).map Grid.toRows)
private def box30300_1_gram71_run0 : Option (Grid 12) := box30300_1_gram71_run0Rows.map Grid.ofRows
private theorem box30300_1_gram71_run0_eq : (box30300_1_gram67_right.bind (run row30300Orientation.signs 8 0x60323210b59821a4b59485649154b063)) = box30300_1_gram71_run0 := by decide +kernel

private theorem box30300_1_gram71_run : box30300_1_gram67_right.bind (run row30300Orientation.signs 8 0x60323210b59821a4b59485649154b063) = box30300_1_gram71_run0 :=
  box30300_1_gram71_run0_eq

private def box30300_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram71_run0 0 0 5 6 (30427272415207) false).map Grid.toRows)
private def box30300_1_gram71_left : Option (Grid 12) := box30300_1_gram71_leftRows.map Grid.ofRows
private theorem box30300_1_gram71_left_eq : splitChild? row30300Orientation.signs box30300_1_gram71_run0 0 0 5 6 (30427272415207) false = box30300_1_gram71_left := by decide +kernel

private def box30300_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram71_run0 0 0 5 6 (30427272415207) true).map Grid.toRows)
private def box30300_1_gram71_right : Option (Grid 12) := box30300_1_gram71_rightRows.map Grid.ofRows
private theorem box30300_1_gram71_right_eq : splitChild? row30300Orientation.signs box30300_1_gram71_run0 0 0 5 6 (30427272415207) true = box30300_1_gram71_right := by decide +kernel

private def box30300_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram71_left.bind (run row30300Orientation.signs 28 0x651060b990b8b8658065906480645064b0549054506260325061605140513210b598b865b465316521656194986485649654536250629651))).map Grid.toRows)
private def box30300_1_gram72_run0 : Option (Grid 12) := box30300_1_gram72_run0Rows.map Grid.ofRows
private theorem box30300_1_gram72_run0_eq : (box30300_1_gram71_left.bind (run row30300Orientation.signs 28 0x651060b990b8b8658065906480645064b0549054506260325061605140513210b598b865b465316521656194986485649654536250629651)) = box30300_1_gram72_run0 := by decide +kernel

private theorem box30300_1_gram72_run : box30300_1_gram71_left.bind (run row30300Orientation.signs 28 0x651060b990b8b8658065906480645064b0549054506260325061605140513210b598b865b465316521656194986485649654536250629651) = box30300_1_gram72_run0 :=
  box30300_1_gram72_run0_eq

def box30300_1_gram72 : Tree 12 := .close 28 0x651060b990b8b8658065906480645064b0549054506260325061605140513210b598b865b465316521656194986485649654536250629651
private theorem box30300_1_gram72_checked : box30300_1_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram72_run (by decide +kernel)

private def box30300_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram71_right.bind (run row30300Orientation.signs 8 0x97b5ba65b59898648564a65496549651))).map Grid.toRows)
private def box30300_1_gram73_run0 : Option (Grid 12) := box30300_1_gram73_run0Rows.map Grid.ofRows
private theorem box30300_1_gram73_run0_eq : (box30300_1_gram71_right.bind (run row30300Orientation.signs 8 0x97b5ba65b59898648564a65496549651)) = box30300_1_gram73_run0 := by decide +kernel

private theorem box30300_1_gram73_run : box30300_1_gram71_right.bind (run row30300Orientation.signs 8 0x97b5ba65b59898648564a65496549651) = box30300_1_gram73_run0 :=
  box30300_1_gram73_run0_eq

private def box30300_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram73_run0 0 0 4 5 (137404699207941) false).map Grid.toRows)
private def box30300_1_gram73_left : Option (Grid 12) := box30300_1_gram73_leftRows.map Grid.ofRows
private theorem box30300_1_gram73_left_eq : splitChild? row30300Orientation.signs box30300_1_gram73_run0 0 0 4 5 (137404699207941) false = box30300_1_gram73_left := by decide +kernel

private def box30300_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram73_run0 0 0 4 5 (137404699207941) true).map Grid.toRows)
private def box30300_1_gram73_right : Option (Grid 12) := box30300_1_gram73_rightRows.map Grid.ofRows
private theorem box30300_1_gram73_right_eq : splitChild? row30300Orientation.signs box30300_1_gram73_run0 0 0 4 5 (137404699207941) true = box30300_1_gram73_right := by decide +kernel

private def box30300_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram73_left.bind (run row30300Orientation.signs 32 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465a365b265b1652165b06572a42154b05460526032ba6153615061321075ba74b9b598b2984286a685b865b4658265b1653165b194619421949864856496549154))).map Grid.toRows)
private def box30300_1_gram74_run0 : Option (Grid 12) := box30300_1_gram74_run0Rows.map Grid.ofRows
private theorem box30300_1_gram74_run0_eq : (box30300_1_gram73_left.bind (run row30300Orientation.signs 32 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465a365b265b1652165b06572a42154b05460526032ba6153615061321075ba74b9b598b2984286a685b865b4658265b1653165b194619421949864856496549154)) = box30300_1_gram74_run0 := by decide +kernel

private def box30300_1_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram74_run0.bind (run row30300Orientation.signs 32 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465))).map Grid.toRows)
private def box30300_1_gram74_run32 : Option (Grid 12) := box30300_1_gram74_run32Rows.map Grid.ofRows
private theorem box30300_1_gram74_run32_eq : (box30300_1_gram74_run0.bind (run row30300Orientation.signs 32 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465)) = box30300_1_gram74_run32 := by decide +kernel

private def box30300_1_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram74_run32.bind (run row30300Orientation.signs 5 0x329797b693b672b6b376))).map Grid.toRows)
private def box30300_1_gram74_run64 : Option (Grid 12) := box30300_1_gram74_run64Rows.map Grid.ofRows
private theorem box30300_1_gram74_run64_eq : (box30300_1_gram74_run32.bind (run row30300Orientation.signs 5 0x329797b693b672b6b376)) = box30300_1_gram74_run64 := by decide +kernel

private theorem box30300_1_gram74_run : box30300_1_gram73_left.bind (run row30300Orientation.signs 69 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465a365b265b1652165b06572a42154b05460526032ba6153615061321075ba74b9b598b2984286a685b865b4658265b1653165b194619421949864856496549154) = box30300_1_gram74_run64 :=
  run_from_eq row30300Orientation.signs 32 37 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465a365b265b1652165b06572a42154b05460526032ba6153615061321075ba74b9b598b2984286a685b865b4658265b1653165b194619421949864856496549154 box30300_1_gram74_run0_eq (run_from_eq row30300Orientation.signs 32 5 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465 box30300_1_gram74_run32_eq (box30300_1_gram74_run64_eq))

def box30300_1_gram74 : Tree 12 := .close 69 0x329797b693b672b6b37676b593856385b26598647654725475837653973296b193615361b25192514251b1203120321075ba87b974b953a8b598a3b793b763b772b697b5b385b865b465a365b265b1652165b06572a42154b05460526032ba6153615061321075ba74b9b598b2984286a685b865b4658265b1653165b194619421949864856496549154
private theorem box30300_1_gram74_checked : box30300_1_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram74_run (by decide +kernel)

private def box30300_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram73_right.bind (run row30300Orientation.signs 19 0x63b7b3655361b59863b753b7b385b865536175bab598ba65b865619498648564a65496549154))).map Grid.toRows)
private def box30300_1_gram75_run0 : Option (Grid 12) := box30300_1_gram75_run0Rows.map Grid.ofRows
private theorem box30300_1_gram75_run0_eq : (box30300_1_gram73_right.bind (run row30300Orientation.signs 19 0x63b7b3655361b59863b753b7b385b865536175bab598ba65b865619498648564a65496549154)) = box30300_1_gram75_run0 := by decide +kernel

private theorem box30300_1_gram75_run : box30300_1_gram73_right.bind (run row30300Orientation.signs 19 0x63b7b3655361b59863b753b7b385b865536175bab598ba65b865619498648564a65496549154) = box30300_1_gram75_run0 :=
  box30300_1_gram75_run0_eq

def box30300_1_gram75 : Tree 12 := .close 19 0x63b7b3655361b59863b753b7b385b865536175bab598ba65b865619498648564a65496549154
private theorem box30300_1_gram75_checked : box30300_1_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram75_run (by decide +kernel)

def box30300_1_gram73 : Tree 12 := .split 8 0x97b5ba65b59898648564a65496549651 4 5 (137404699207941) box30300_1_gram74 box30300_1_gram75
private theorem box30300_1_gram73_checked : box30300_1_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram73_run box30300_1_gram73_left_eq box30300_1_gram73_right_eq box30300_1_gram74_checked box30300_1_gram75_checked

def box30300_1_gram71 : Tree 12 := .split 8 0x60323210b59821a4b59485649154b063 5 6 (30427272415207) box30300_1_gram72 box30300_1_gram73
private theorem box30300_1_gram71_checked : box30300_1_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram67_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram71_run box30300_1_gram71_left_eq box30300_1_gram71_right_eq box30300_1_gram72_checked box30300_1_gram73_checked

def box30300_1_gram67 : Tree 12 := .split 6 0x316553615310316553625062 4 5 (128137714335630) box30300_1_gram68 box30300_1_gram71
private theorem box30300_1_gram67_checked : box30300_1_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram66_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram67_run box30300_1_gram67_left_eq box30300_1_gram67_right_eq box30300_1_gram68_checked box30300_1_gram71_checked

private theorem box30300_1_gram76_run : box30300_1_gram66_right.bind (run row30300Orientation.signs 0 0x0) = box30300_1_gram66_right :=
  run_from_zero row30300Orientation.signs 0 box30300_1_gram66_right

private def box30300_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram66_right 0 0 4 5 (128137714335630) false).map Grid.toRows)
private def box30300_1_gram76_left : Option (Grid 12) := box30300_1_gram76_leftRows.map Grid.ofRows
private theorem box30300_1_gram76_left_eq : splitChild? row30300Orientation.signs box30300_1_gram66_right 0 0 4 5 (128137714335630) false = box30300_1_gram76_left := by decide +kernel

private def box30300_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram66_right 0 0 4 5 (128137714335630) true).map Grid.toRows)
private def box30300_1_gram76_right : Option (Grid 12) := box30300_1_gram76_rightRows.map Grid.ofRows
private theorem box30300_1_gram76_right_eq : splitChild? row30300Orientation.signs box30300_1_gram66_right 0 0 4 5 (128137714335630) true = box30300_1_gram76_right := by decide +kernel

private def box30300_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram76_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_1_gram77_run0 : Option (Grid 12) := box30300_1_gram77_run0Rows.map Grid.ofRows
private theorem box30300_1_gram77_run0_eq : (box30300_1_gram76_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_1_gram77_run0 := by decide +kernel

private theorem box30300_1_gram77_run : box30300_1_gram76_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_1_gram77_run0 :=
  box30300_1_gram77_run0_eq

private def box30300_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram77_run0 0 0 5 6 (61920348786341) false).map Grid.toRows)
private def box30300_1_gram77_left : Option (Grid 12) := box30300_1_gram77_leftRows.map Grid.ofRows
private theorem box30300_1_gram77_left_eq : splitChild? row30300Orientation.signs box30300_1_gram77_run0 0 0 5 6 (61920348786341) false = box30300_1_gram77_left := by decide +kernel

private def box30300_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram77_run0 0 0 5 6 (61920348786341) true).map Grid.toRows)
private def box30300_1_gram77_right : Option (Grid 12) := box30300_1_gram77_rightRows.map Grid.ofRows
private theorem box30300_1_gram77_right_eq : splitChild? row30300Orientation.signs box30300_1_gram77_run0 0 0 5 6 (61920348786341) true = box30300_1_gram77_right := by decide +kernel

private def box30300_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram77_left.bind (run row30300Orientation.signs 16 0xb36553a8a36153613120b5989386a68531652165619498648564965453629651))).map Grid.toRows)
private def box30300_1_gram78_run0 : Option (Grid 12) := box30300_1_gram78_run0Rows.map Grid.ofRows
private theorem box30300_1_gram78_run0_eq : (box30300_1_gram77_left.bind (run row30300Orientation.signs 16 0xb36553a8a36153613120b5989386a68531652165619498648564965453629651)) = box30300_1_gram78_run0 := by decide +kernel

private theorem box30300_1_gram78_run : box30300_1_gram77_left.bind (run row30300Orientation.signs 16 0xb36553a8a36153613120b5989386a68531652165619498648564965453629651) = box30300_1_gram78_run0 :=
  box30300_1_gram78_run0_eq

private def box30300_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram78_run0 0 0 4 5 (118870729463319) false).map Grid.toRows)
private def box30300_1_gram78_left : Option (Grid 12) := box30300_1_gram78_leftRows.map Grid.ofRows
private theorem box30300_1_gram78_left_eq : splitChild? row30300Orientation.signs box30300_1_gram78_run0 0 0 4 5 (118870729463319) false = box30300_1_gram78_left := by decide +kernel

private def box30300_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram78_run0 0 0 4 5 (118870729463319) true).map Grid.toRows)
private def box30300_1_gram78_right : Option (Grid 12) := box30300_1_gram78_rightRows.map Grid.ofRows
private theorem box30300_1_gram78_right_eq : splitChild? row30300Orientation.signs box30300_1_gram78_run0 0 0 4 5 (118870729463319) true = box30300_1_gram78_right := by decide +kernel

private def box30300_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram78_left.bind (run row30300Orientation.signs 15 0x653263513120321053a8a3b7ba85b8653165216561942194856496549154))).map Grid.toRows)
private def box30300_1_gram79_run0 : Option (Grid 12) := box30300_1_gram79_run0Rows.map Grid.ofRows
private theorem box30300_1_gram79_run0_eq : (box30300_1_gram78_left.bind (run row30300Orientation.signs 15 0x653263513120321053a8a3b7ba85b8653165216561942194856496549154)) = box30300_1_gram79_run0 := by decide +kernel

private theorem box30300_1_gram79_run : box30300_1_gram78_left.bind (run row30300Orientation.signs 15 0x653263513120321053a8a3b7ba85b8653165216561942194856496549154) = box30300_1_gram79_run0 :=
  box30300_1_gram79_run0_eq

def box30300_1_gram79 : Tree 12 := .close 15 0x653263513120321053a8a3b7ba85b8653165216561942194856496549154
private theorem box30300_1_gram79_checked : box30300_1_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram78_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram79_run (by decide +kernel)

private def box30300_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram78_right.bind (run row30300Orientation.signs 32 0x826382434392635243a1321053a83198a3b793b763b7b3a797b5a195b385b865a3658164a954ba734382a942a3619361536192513120321053a8b598a6854365826542658165316521656194219498648564965491544251))).map Grid.toRows)
private def box30300_1_gram80_run0 : Option (Grid 12) := box30300_1_gram80_run0Rows.map Grid.ofRows
private theorem box30300_1_gram80_run0_eq : (box30300_1_gram78_right.bind (run row30300Orientation.signs 32 0x826382434392635243a1321053a83198a3b793b763b7b3a797b5a195b385b865a3658164a954ba734382a942a3619361536192513120321053a8b598a6854365826542658165316521656194219498648564965491544251)) = box30300_1_gram80_run0 := by decide +kernel

private def box30300_1_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram80_run0.bind (run row30300Orientation.signs 12 0x826382434392635243a1321053a83198a3b793b763b7b3a7))).map Grid.toRows)
private def box30300_1_gram80_run32 : Option (Grid 12) := box30300_1_gram80_run32Rows.map Grid.ofRows
private theorem box30300_1_gram80_run32_eq : (box30300_1_gram80_run0.bind (run row30300Orientation.signs 12 0x826382434392635243a1321053a83198a3b793b763b7b3a7)) = box30300_1_gram80_run32 := by decide +kernel

private theorem box30300_1_gram80_run : box30300_1_gram78_right.bind (run row30300Orientation.signs 44 0x826382434392635243a1321053a83198a3b793b763b7b3a797b5a195b385b865a3658164a954ba734382a942a3619361536192513120321053a8b598a6854365826542658165316521656194219498648564965491544251) = box30300_1_gram80_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x826382434392635243a1321053a83198a3b793b763b7b3a797b5a195b385b865a3658164a954ba734382a942a3619361536192513120321053a8b598a6854365826542658165316521656194219498648564965491544251 box30300_1_gram80_run0_eq (box30300_1_gram80_run32_eq)

def box30300_1_gram80 : Tree 12 := .close 44 0x826382434392635243a1321053a83198a3b793b763b7b3a797b5a195b385b865a3658164a954ba734382a942a3619361536192513120321053a8b598a6854365826542658165316521656194219498648564965491544251
private theorem box30300_1_gram80_checked : box30300_1_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram78_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram80_run (by decide +kernel)

def box30300_1_gram78 : Tree 12 := .split 16 0xb36553a8a36153613120b5989386a68531652165619498648564965453629651 4 5 (118870729463319) box30300_1_gram79 box30300_1_gram80
private theorem box30300_1_gram78_checked : box30300_1_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram77_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram78_run box30300_1_gram78_left_eq box30300_1_gram78_right_eq box30300_1_gram79_checked box30300_1_gram80_checked

private def box30300_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram77_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165))).map Grid.toRows)
private def box30300_1_gram81_run0 : Option (Grid 12) := box30300_1_gram81_run0Rows.map Grid.ofRows
private theorem box30300_1_gram81_run0_eq : (box30300_1_gram77_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165)) = box30300_1_gram81_run0 := by decide +kernel

private theorem box30300_1_gram81_run : box30300_1_gram77_right.bind (run row30300Orientation.signs 7 0x93b8b361b1943120b465b1652165) = box30300_1_gram81_run0 :=
  box30300_1_gram81_run0_eq

private def box30300_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram81_run0 0 0 4 5 (118870729463319) false).map Grid.toRows)
private def box30300_1_gram81_left : Option (Grid 12) := box30300_1_gram81_leftRows.map Grid.ofRows
private theorem box30300_1_gram81_left_eq : splitChild? row30300Orientation.signs box30300_1_gram81_run0 0 0 4 5 (118870729463319) false = box30300_1_gram81_left := by decide +kernel

private def box30300_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram81_run0 0 0 4 5 (118870729463319) true).map Grid.toRows)
private def box30300_1_gram81_right : Option (Grid 12) := box30300_1_gram81_rightRows.map Grid.ofRows
private theorem box30300_1_gram81_right_eq : splitChild? row30300Orientation.signs box30300_1_gram81_run0 0 0 4 5 (118870729463319) true = box30300_1_gram81_right := by decide +kernel

private def box30300_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram81_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b36553629732ba619361a941a631321053a893b7b3a772b697b5b385316572a4a3615361312053a8b5985398b298a1954265216561949864a9549654a3619361965192514251a9418265216521948564965491546154))).map Grid.toRows)
private def box30300_1_gram82_run0 : Option (Grid 12) := box30300_1_gram82_run0Rows.map Grid.ofRows
private theorem box30300_1_gram82_run0_eq : (box30300_1_gram81_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b36553629732ba619361a941a631321053a893b7b3a772b697b5b385316572a4a3615361312053a8b5985398b298a1954265216561949864a9549654a3619361965192514251a9418265216521948564965491546154)) = box30300_1_gram82_run0 := by decide +kernel

private def box30300_1_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram82_run0.bind (run row30300Orientation.signs 14 0x93b7b3a7a395b36553629732ba619361a941a631321053a893b7b3a7))).map Grid.toRows)
private def box30300_1_gram82_run32 : Option (Grid 12) := box30300_1_gram82_run32Rows.map Grid.ofRows
private theorem box30300_1_gram82_run32_eq : (box30300_1_gram82_run0.bind (run row30300Orientation.signs 14 0x93b7b3a7a395b36553629732ba619361a941a631321053a893b7b3a7)) = box30300_1_gram82_run32 := by decide +kernel

private theorem box30300_1_gram82_run : box30300_1_gram81_left.bind (run row30300Orientation.signs 46 0x93b7b3a7a395b36553629732ba619361a941a631321053a893b7b3a772b697b5b385316572a4a3615361312053a8b5985398b298a1954265216561949864a9549654a3619361965192514251a9418265216521948564965491546154) = box30300_1_gram82_run32 :=
  run_from_eq row30300Orientation.signs 32 14 0x93b7b3a7a395b36553629732ba619361a941a631321053a893b7b3a772b697b5b385316572a4a3615361312053a8b5985398b298a1954265216561949864a9549654a3619361965192514251a9418265216521948564965491546154 box30300_1_gram82_run0_eq (box30300_1_gram82_run32_eq)

def box30300_1_gram82 : Tree 12 := .close 46 0x93b7b3a7a395b36553629732ba619361a941a631321053a893b7b3a772b697b5b385316572a4a3615361312053a8b5985398b298a1954265216561949864a9549654a3619361965192514251a9418265216521948564965491546154
private theorem box30300_1_gram82_checked : box30300_1_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram81_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram82_run (by decide +kernel)

private def box30300_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram81_right.bind (run row30300Orientation.signs 21 0x5398968561848154a6b193614051b29874a581958265b1658165b194619421948564a6549654a2549154))).map Grid.toRows)
private def box30300_1_gram83_run0 : Option (Grid 12) := box30300_1_gram83_run0Rows.map Grid.ofRows
private theorem box30300_1_gram83_run0_eq : (box30300_1_gram81_right.bind (run row30300Orientation.signs 21 0x5398968561848154a6b193614051b29874a581958265b1658165b194619421948564a6549654a2549154)) = box30300_1_gram83_run0 := by decide +kernel

private theorem box30300_1_gram83_run : box30300_1_gram81_right.bind (run row30300Orientation.signs 21 0x5398968561848154a6b193614051b29874a581958265b1658165b194619421948564a6549654a2549154) = box30300_1_gram83_run0 :=
  box30300_1_gram83_run0_eq

private def box30300_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram83_run0 0 0 5 6 (69793617879124) false).map Grid.toRows)
private def box30300_1_gram83_left : Option (Grid 12) := box30300_1_gram83_leftRows.map Grid.ofRows
private theorem box30300_1_gram83_left_eq : splitChild? row30300Orientation.signs box30300_1_gram83_run0 0 0 5 6 (69793617879124) false = box30300_1_gram83_left := by decide +kernel

private def box30300_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram83_run0 0 0 5 6 (69793617879124) true).map Grid.toRows)
private def box30300_1_gram83_right : Option (Grid 12) := box30300_1_gram83_rightRows.map Grid.ofRows
private theorem box30300_1_gram83_right_eq : splitChild? row30300Orientation.signs box30300_1_gram83_run0 0 0 5 6 (69793617879124) true = box30300_1_gram83_right := by decide +kernel

private def box30300_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram83_left.bind (run row30300Orientation.signs 29 0x32103298319893b7b3a797b5b385b865a3659361536192513120321075ba53a8b5988195a6858265816521656194986485649654ba61a3613140))).map Grid.toRows)
private def box30300_1_gram84_run0 : Option (Grid 12) := box30300_1_gram84_run0Rows.map Grid.ofRows
private theorem box30300_1_gram84_run0_eq : (box30300_1_gram83_left.bind (run row30300Orientation.signs 29 0x32103298319893b7b3a797b5b385b865a3659361536192513120321075ba53a8b5988195a6858265816521656194986485649654ba61a3613140)) = box30300_1_gram84_run0 := by decide +kernel

private theorem box30300_1_gram84_run : box30300_1_gram83_left.bind (run row30300Orientation.signs 29 0x32103298319893b7b3a797b5b385b865a3659361536192513120321075ba53a8b5988195a6858265816521656194986485649654ba61a3613140) = box30300_1_gram84_run0 :=
  box30300_1_gram84_run0_eq

def box30300_1_gram84 : Tree 12 := .close 29 0x32103298319893b7b3a797b5b385b865a3659361536192513120321075ba53a8b5988195a6858265816521656194986485649654ba61a3613140
private theorem box30300_1_gram84_checked : box30300_1_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram83_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram84_run (by decide +kernel)

private def box30300_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram83_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b36597329761a36193615361713031203210b59893b772b697b576a5a1957195b3859285b2653165216575a472a4618498648164a95470636052a942536142515021312075ba53a8b59896857465a26582652165619498648564a6549654ba61))).map Grid.toRows)
private def box30300_1_gram85_run0 : Option (Grid 12) := box30300_1_gram85_run0Rows.map Grid.ofRows
private theorem box30300_1_gram85_run0_eq : (box30300_1_gram83_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b36597329761a36193615361713031203210b59893b772b697b576a5a1957195b3859285b2653165216575a472a4618498648164a95470636052a942536142515021312075ba53a8b59896857465a26582652165619498648564a6549654ba61)) = box30300_1_gram85_run0 := by decide +kernel

private def box30300_1_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram85_run0.bind (run row30300Orientation.signs 18 0x93b7b3a7b36597329761a36193615361713031203210b59893b772b697b576a5a1957195))).map Grid.toRows)
private def box30300_1_gram85_run32 : Option (Grid 12) := box30300_1_gram85_run32Rows.map Grid.ofRows
private theorem box30300_1_gram85_run32_eq : (box30300_1_gram85_run0.bind (run row30300Orientation.signs 18 0x93b7b3a7b36597329761a36193615361713031203210b59893b772b697b576a5a1957195)) = box30300_1_gram85_run32 := by decide +kernel

private theorem box30300_1_gram85_run : box30300_1_gram83_right.bind (run row30300Orientation.signs 50 0x93b7b3a7b36597329761a36193615361713031203210b59893b772b697b576a5a1957195b3859285b2653165216575a472a4618498648164a95470636052a942536142515021312075ba53a8b59896857465a26582652165619498648564a6549654ba61) = box30300_1_gram85_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0x93b7b3a7b36597329761a36193615361713031203210b59893b772b697b576a5a1957195b3859285b2653165216575a472a4618498648164a95470636052a942536142515021312075ba53a8b59896857465a26582652165619498648564a6549654ba61 box30300_1_gram85_run0_eq (box30300_1_gram85_run32_eq)

def box30300_1_gram85 : Tree 12 := .close 50 0x93b7b3a7b36597329761a36193615361713031203210b59893b772b697b576a5a1957195b3859285b2653165216575a472a4618498648164a95470636052a942536142515021312075ba53a8b59896857465a26582652165619498648564a6549654ba61
private theorem box30300_1_gram85_checked : box30300_1_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram83_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram85_run (by decide +kernel)

def box30300_1_gram83 : Tree 12 := .split 21 0x5398968561848154a6b193614051b29874a581958265b1658165b194619421948564a6549654a2549154 5 6 (69793617879124) box30300_1_gram84 box30300_1_gram85
private theorem box30300_1_gram83_checked : box30300_1_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram81_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram83_run box30300_1_gram83_left_eq box30300_1_gram83_right_eq box30300_1_gram84_checked box30300_1_gram85_checked

def box30300_1_gram81 : Tree 12 := .split 7 0x93b8b361b1943120b465b1652165 4 5 (118870729463319) box30300_1_gram82 box30300_1_gram83
private theorem box30300_1_gram81_checked : box30300_1_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram77_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram81_run box30300_1_gram81_left_eq box30300_1_gram81_right_eq box30300_1_gram82_checked box30300_1_gram83_checked

def box30300_1_gram77 : Tree 12 := .split 2 0x21949154 5 6 (61920348786341) box30300_1_gram78 box30300_1_gram81
private theorem box30300_1_gram77_checked : box30300_1_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram76_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram77_run box30300_1_gram77_left_eq box30300_1_gram77_right_eq box30300_1_gram78_checked box30300_1_gram81_checked

private def box30300_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram76_right.bind (run row30300Orientation.signs 12 0xba61b194314040518195b465a6549654a254915450425041))).map Grid.toRows)
private def box30300_1_gram86_run0 : Option (Grid 12) := box30300_1_gram86_run0Rows.map Grid.ofRows
private theorem box30300_1_gram86_run0_eq : (box30300_1_gram76_right.bind (run row30300Orientation.signs 12 0xba61b194314040518195b465a6549654a254915450425041)) = box30300_1_gram86_run0 := by decide +kernel

private theorem box30300_1_gram86_run : box30300_1_gram76_right.bind (run row30300Orientation.signs 12 0xba61b194314040518195b465a6549654a254915450425041) = box30300_1_gram86_run0 :=
  box30300_1_gram86_run0_eq

private def box30300_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram86_run0 0 0 5 6 (61920348786341) false).map Grid.toRows)
private def box30300_1_gram86_left : Option (Grid 12) := box30300_1_gram86_leftRows.map Grid.ofRows
private theorem box30300_1_gram86_left_eq : splitChild? row30300Orientation.signs box30300_1_gram86_run0 0 0 5 6 (61920348786341) false = box30300_1_gram86_left := by decide +kernel

private def box30300_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram86_run0 0 0 5 6 (61920348786341) true).map Grid.toRows)
private def box30300_1_gram86_right : Option (Grid 12) := box30300_1_gram86_rightRows.map Grid.ofRows
private theorem box30300_1_gram86_right_eq : splitChild? row30300Orientation.signs box30300_1_gram86_run0 0 0 5 6 (61920348786341) true = box30300_1_gram86_right := by decide +kernel

private def box30300_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram86_left.bind (run row30300Orientation.signs 27 0x536175ba74b9b59842b697b5b49598649685b865b2659864532075ba93b8b598b2989685816561849864326096857465826581658564))).map Grid.toRows)
private def box30300_1_gram87_run0 : Option (Grid 12) := box30300_1_gram87_run0Rows.map Grid.ofRows
private theorem box30300_1_gram87_run0_eq : (box30300_1_gram86_left.bind (run row30300Orientation.signs 27 0x536175ba74b9b59842b697b5b49598649685b865b2659864532075ba93b8b598b2989685816561849864326096857465826581658564)) = box30300_1_gram87_run0 := by decide +kernel

private theorem box30300_1_gram87_run : box30300_1_gram86_left.bind (run row30300Orientation.signs 27 0x536175ba74b9b59842b697b5b49598649685b865b2659864532075ba93b8b598b2989685816561849864326096857465826581658564) = box30300_1_gram87_run0 :=
  box30300_1_gram87_run0_eq

private def box30300_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram87_run0 0 0 4 5 (137404699207941) false).map Grid.toRows)
private def box30300_1_gram87_left : Option (Grid 12) := box30300_1_gram87_leftRows.map Grid.ofRows
private theorem box30300_1_gram87_left_eq : splitChild? row30300Orientation.signs box30300_1_gram87_run0 0 0 4 5 (137404699207941) false = box30300_1_gram87_left := by decide +kernel

private def box30300_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram87_run0 0 0 4 5 (137404699207941) true).map Grid.toRows)
private def box30300_1_gram87_right : Option (Grid 12) := box30300_1_gram87_rightRows.map Grid.ofRows
private theorem box30300_1_gram87_right_eq : splitChild? row30300Orientation.signs box30300_1_gram87_run0 0 0 4 5 (137404699207941) true = box30300_1_gram87_right := by decide +kernel

private def box30300_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram87_left.bind (run row30300Orientation.signs 32 0x653232105398319893b763b7b3a7b385b865a3659732936153613210b598319893b763b753b772b697b5a6b5b385b8655342936153619251312075bab5988165216572a4619421949864856496549154))).map Grid.toRows)
private def box30300_1_gram88_run0 : Option (Grid 12) := box30300_1_gram88_run0Rows.map Grid.ofRows
private theorem box30300_1_gram88_run0_eq : (box30300_1_gram87_left.bind (run row30300Orientation.signs 32 0x653232105398319893b763b7b3a7b385b865a3659732936153613210b598319893b763b753b772b697b5a6b5b385b8655342936153619251312075bab5988165216572a4619421949864856496549154)) = box30300_1_gram88_run0 := by decide +kernel

private def box30300_1_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram88_run0.bind (run row30300Orientation.signs 8 0x653232105398319893b763b7b3a7b385))).map Grid.toRows)
private def box30300_1_gram88_run32 : Option (Grid 12) := box30300_1_gram88_run32Rows.map Grid.ofRows
private theorem box30300_1_gram88_run32_eq : (box30300_1_gram88_run0.bind (run row30300Orientation.signs 8 0x653232105398319893b763b7b3a7b385)) = box30300_1_gram88_run32 := by decide +kernel

private theorem box30300_1_gram88_run : box30300_1_gram87_left.bind (run row30300Orientation.signs 40 0x653232105398319893b763b7b3a7b385b865a3659732936153613210b598319893b763b753b772b697b5a6b5b385b8655342936153619251312075bab5988165216572a4619421949864856496549154) = box30300_1_gram88_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x653232105398319893b763b7b3a7b385b865a3659732936153613210b598319893b763b753b772b697b5a6b5b385b8655342936153619251312075bab5988165216572a4619421949864856496549154 box30300_1_gram88_run0_eq (box30300_1_gram88_run32_eq)

def box30300_1_gram88 : Tree 12 := .close 40 0x653232105398319893b763b7b3a7b385b865a3659732936153613210b598319893b763b753b772b697b5a6b5b385b8655342936153619251312075bab5988165216572a4619421949864856496549154
private theorem box30300_1_gram88_checked : box30300_1_gram88.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram87_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram88_run (by decide +kernel)

private def box30300_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram87_right.bind (run row30300Orientation.signs 32 0x93b7b37676b576a5973293613120321075bab59893b772b697b5b3859285b865b26582653165216572a461942194618498648564a6549654a254915481545342))).map Grid.toRows)
private def box30300_1_gram89_run0 : Option (Grid 12) := box30300_1_gram89_run0Rows.map Grid.ofRows
private theorem box30300_1_gram89_run0_eq : (box30300_1_gram87_right.bind (run row30300Orientation.signs 32 0x93b7b37676b576a5973293613120321075bab59893b772b697b5b3859285b865b26582653165216572a461942194618498648564a6549654a254915481545342)) = box30300_1_gram89_run0 := by decide +kernel

private theorem box30300_1_gram89_run : box30300_1_gram87_right.bind (run row30300Orientation.signs 32 0x93b7b37676b576a5973293613120321075bab59893b772b697b5b3859285b865b26582653165216572a461942194618498648564a6549654a254915481545342) = box30300_1_gram89_run0 :=
  box30300_1_gram89_run0_eq

def box30300_1_gram89 : Tree 12 := .close 32 0x93b7b37676b576a5973293613120321075bab59893b772b697b5b3859285b865b26582653165216572a461942194618498648564a6549654a254915481545342
private theorem box30300_1_gram89_checked : box30300_1_gram89.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram87_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram89_run (by decide +kernel)

def box30300_1_gram87 : Tree 12 := .split 27 0x536175ba74b9b59842b697b5b49598649685b865b2659864532075ba93b8b598b2989685816561849864326096857465826581658564 4 5 (137404699207941) box30300_1_gram88 box30300_1_gram89
private theorem box30300_1_gram87_checked : box30300_1_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram86_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram87_run box30300_1_gram87_left_eq box30300_1_gram87_right_eq box30300_1_gram88_checked box30300_1_gram89_checked

private def box30300_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram86_right.bind (run row30300Orientation.signs 32 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b4958195968574658265b165216575a4619421946184218498648564816496549154a6b1ba6175bab598b29854869685b46574658265b165816561948564a6549654))).map Grid.toRows)
private def box30300_1_gram90_run0 : Option (Grid 12) := box30300_1_gram90_run0Rows.map Grid.ofRows
private theorem box30300_1_gram90_run0_eq : (box30300_1_gram86_right.bind (run row30300Orientation.signs 32 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b4958195968574658265b165216575a4619421946184218498648564816496549154a6b1ba6175bab598b29854869685b46574658265b165816561948564a6549654)) = box30300_1_gram90_run0 := by decide +kernel

private def box30300_1_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram90_run0.bind (run row30300Orientation.signs 32 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b495))).map Grid.toRows)
private def box30300_1_gram90_run32 : Option (Grid 12) := box30300_1_gram90_run32Rows.map Grid.ofRows
private theorem box30300_1_gram90_run32_eq : (box30300_1_gram90_run0.bind (run row30300Orientation.signs 32 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b495)) = box30300_1_gram90_run32 := by decide +kernel

private def box30300_1_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram90_run32.bind (run row30300Orientation.signs 27 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7))).map Grid.toRows)
private def box30300_1_gram90_run64 : Option (Grid 12) := box30300_1_gram90_run64Rows.map Grid.ofRows
private theorem box30300_1_gram90_run64_eq : (box30300_1_gram90_run32.bind (run row30300Orientation.signs 27 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7)) = box30300_1_gram90_run64 := by decide +kernel

private theorem box30300_1_gram90_run : box30300_1_gram86_right.bind (run row30300Orientation.signs 91 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b4958195968574658265b165216575a4619421946184218498648564816496549154a6b1ba6175bab598b29854869685b46574658265b165816561948564a6549654) = box30300_1_gram90_run64 :=
  run_from_eq row30300Orientation.signs 32 59 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b4958195968574658265b165216575a4619421946184218498648564816496549154a6b1ba6175bab598b29854869685b46574658265b165816561948564a6549654 box30300_1_gram90_run0_eq (run_from_eq row30300Orientation.signs 32 27 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b495 box30300_1_gram90_run32_eq (box30300_1_gram90_run64_eq))

def box30300_1_gram90 : Tree 12 := .close 91 0x327676b572a532747654725472937583a243438243725362a3427432936142513120321075ba87b974b963a8b5983198a3b793b753b7b3a772b697b5b495b3859285b865b265216575a472a4618498648164438243525342a6b1ba61a3619361536142513120321075ba74b993b8b598b19897b5b4958195968574658265b165216575a4619421946184218498648564816496549154a6b1ba6175bab598b29854869685b46574658265b165816561948564a6549654
private theorem box30300_1_gram90_checked : box30300_1_gram90.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram86_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram90_run (by decide +kernel)

def box30300_1_gram86 : Tree 12 := .split 12 0xba61b194314040518195b465a6549654a254915450425041 5 6 (61920348786341) box30300_1_gram87 box30300_1_gram90
private theorem box30300_1_gram86_checked : box30300_1_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram76_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram86_run box30300_1_gram86_left_eq box30300_1_gram86_right_eq box30300_1_gram87_checked box30300_1_gram90_checked

def box30300_1_gram76 : Tree 12 := .split 0 0x0 4 5 (128137714335630) box30300_1_gram77 box30300_1_gram86
private theorem box30300_1_gram76_checked : box30300_1_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram66_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram76_run box30300_1_gram76_left_eq box30300_1_gram76_right_eq box30300_1_gram77_checked box30300_1_gram86_checked

def box30300_1_gram66 : Tree 12 := .split 0 0x0 5 6 (46173810600774) box30300_1_gram67 box30300_1_gram76
theorem box30300_1_gram66_checked : box30300_1_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram65_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram66_run box30300_1_gram66_left_eq box30300_1_gram66_right_eq box30300_1_gram67_checked box30300_1_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
