module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9478 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9478_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9478Pattern row9478Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box9478_2_start : Option (Grid 12) := box9478_2_startRows.map Grid.ofRows
private theorem box9478_2_start_eq : (some (angleStart row9478Pattern row9478Cuts (206004498580110, 206743370393976))) = box9478_2_start := by decide +kernel

private def box9478_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_start.bind (run row9478Orientation.signs 32 0x403143804310a29540314380431092a5a295403143804310b38792a5a295b987938792a5a29570838173403143804310a8b9a7b987b974a9b98792a5a295403143804310a7b987b9b98787b993b7b98792a5a2954031438087b9b398a398b987))).map Grid.toRows)
private def box9478_2_gram0_run0 : Option (Grid 12) := box9478_2_gram0_run0Rows.map Grid.ofRows
private theorem box9478_2_gram0_run0_eq : (box9478_2_start.bind (run row9478Orientation.signs 32 0x403143804310a29540314380431092a5a295403143804310b38792a5a295b987938792a5a29570838173403143804310a8b9a7b987b974a9b98792a5a295403143804310a7b987b9b98787b993b7b98792a5a2954031438087b9b398a398b987)) = box9478_2_gram0_run0 := by decide +kernel

private def box9478_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram0_run0.bind (run row9478Orientation.signs 16 0x403143804310a29540314380431092a5a295403143804310b38792a5a295b987))).map Grid.toRows)
private def box9478_2_gram0_run32 : Option (Grid 12) := box9478_2_gram0_run32Rows.map Grid.ofRows
private theorem box9478_2_gram0_run32_eq : (box9478_2_gram0_run0.bind (run row9478Orientation.signs 16 0x403143804310a29540314380431092a5a295403143804310b38792a5a295b987)) = box9478_2_gram0_run32 := by decide +kernel

private theorem box9478_2_gram0_run : box9478_2_start.bind (run row9478Orientation.signs 48 0x403143804310a29540314380431092a5a295403143804310b38792a5a295b987938792a5a29570838173403143804310a8b9a7b987b974a9b98792a5a295403143804310a7b987b9b98787b993b7b98792a5a2954031438087b9b398a398b987) = box9478_2_gram0_run32 :=
  run_from_eq row9478Orientation.signs 32 16 0x403143804310a29540314380431092a5a295403143804310b38792a5a295b987938792a5a29570838173403143804310a8b9a7b987b974a9b98792a5a295403143804310a7b987b9b98787b993b7b98792a5a2954031438087b9b398a398b987 box9478_2_gram0_run0_eq (box9478_2_gram0_run32_eq)

private def box9478_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_2_gram0_run32 0 0 4 7 (-132473887446427) false).map Grid.toRows)
private def box9478_2_gram0_left : Option (Grid 12) := box9478_2_gram0_leftRows.map Grid.ofRows
private theorem box9478_2_gram0_left_eq : splitChild? row9478Orientation.signs box9478_2_gram0_run32 0 0 4 7 (-132473887446427) false = box9478_2_gram0_left := by decide +kernel

private def box9478_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_2_gram0_run32 0 0 4 7 (-132473887446427) true).map Grid.toRows)
private def box9478_2_gram0_right : Option (Grid 12) := box9478_2_gram0_rightRows.map Grid.ofRows
private theorem box9478_2_gram0_right_eq : splitChild? row9478Orientation.signs box9478_2_gram0_run32 0 0 4 7 (-132473887446427) true = box9478_2_gram0_right := by decide +kernel

private def box9478_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram0_left.bind (run row9478Orientation.signs 32 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b672a4b27182314031438032407430213086b9729872a481749643823140314380324074302130b18482414031438032403210b487817443714031438021404310))).map Grid.toRows)
private def box9478_2_gram1_run0 : Option (Grid 12) := box9478_2_gram1_run0Rows.map Grid.ofRows
private theorem box9478_2_gram1_run0_eq : (box9478_2_gram0_left.bind (run row9478Orientation.signs 32 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b672a4b27182314031438032407430213086b9729872a481749643823140314380324074302130b18482414031438032403210b487817443714031438021404310)) = box9478_2_gram1_run0 := by decide +kernel

private def box9478_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram1_run0.bind (run row9478Orientation.signs 32 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b6))).map Grid.toRows)
private def box9478_2_gram1_run32 : Option (Grid 12) := box9478_2_gram1_run32Rows.map Grid.ofRows
private theorem box9478_2_gram1_run32_eq : (box9478_2_gram1_run0.bind (run row9478Orientation.signs 32 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b6)) = box9478_2_gram1_run32 := by decide +kernel

private def box9478_2_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram1_run32.bind (run row9478Orientation.signs 32 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b28486424031438082402130))).map Grid.toRows)
private def box9478_2_gram1_run64 : Option (Grid 12) := box9478_2_gram1_run64Rows.map Grid.ofRows
private theorem box9478_2_gram1_run64_eq : (box9478_2_gram1_run32.bind (run row9478Orientation.signs 32 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b28486424031438082402130)) = box9478_2_gram1_run64 := by decide +kernel

private def box9478_2_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram1_run64.bind (run row9478Orientation.signs 1 0x4210))).map Grid.toRows)
private def box9478_2_gram1_run96 : Option (Grid 12) := box9478_2_gram1_run96Rows.map Grid.ofRows
private theorem box9478_2_gram1_run96_eq : (box9478_2_gram1_run64.bind (run row9478Orientation.signs 1 0x4210)) = box9478_2_gram1_run96 := by decide +kernel

private theorem box9478_2_gram1_run : box9478_2_gram0_left.bind (run row9478Orientation.signs 97 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b672a4b27182314031438032407430213086b9729872a481749643823140314380324074302130b18482414031438032403210b487817443714031438021404310) = box9478_2_gram1_run96 :=
  run_from_eq row9478Orientation.signs 32 65 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b672a4b27182314031438032407430213086b9729872a481749643823140314380324074302130b18482414031438032403210b487817443714031438021404310 box9478_2_gram1_run0_eq (run_from_eq row9478Orientation.signs 32 33 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b6 box9478_2_gram1_run32_eq (run_from_eq row9478Orientation.signs 32 1 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b28486424031438082402130 box9478_2_gram1_run64_eq (box9478_2_gram1_run96_eq)))

def box9478_2_gram1 : Tree 12 := .close 97 0x421040b821b6b183b392b092b172b0629042603240312130321092ba43b821b6a295b284b183b39243808240321092ba82b621b6a295b2848642403143808240213092ba82b6a295b284b172864240314380824092ba729882b621b6a295b2848642403143808240324092ba82b6a2958642b271403143808240213092ba729882b672a4b27182314031438032407430213086b9729872a481749643823140314380324074302130b18482414031438032403210b487817443714031438021404310
private theorem box9478_2_gram1_checked : box9478_2_gram1.checkToFrom row9478Orientation.signs (fun _ => false) box9478_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box9478_2_gram1_run (by decide +kernel)

private def box9478_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram0_right.bind (run row9478Orientation.signs 13 0xa295a754438086b9b4765476927672a472949674403143804310))).map Grid.toRows)
private def box9478_2_gram2_run0 : Option (Grid 12) := box9478_2_gram2_run0Rows.map Grid.ofRows
private theorem box9478_2_gram2_run0_eq : (box9478_2_gram0_right.bind (run row9478Orientation.signs 13 0xa295a754438086b9b4765476927672a472949674403143804310)) = box9478_2_gram2_run0 := by decide +kernel

private theorem box9478_2_gram2_run : box9478_2_gram0_right.bind (run row9478Orientation.signs 13 0xa295a754438086b9b4765476927672a472949674403143804310) = box9478_2_gram2_run0 :=
  box9478_2_gram2_run0_eq

private def box9478_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_2_gram2_run0 0 0 3 4 (95747776633264) false).map Grid.toRows)
private def box9478_2_gram2_left : Option (Grid 12) := box9478_2_gram2_leftRows.map Grid.ofRows
private theorem box9478_2_gram2_left_eq : splitChild? row9478Orientation.signs box9478_2_gram2_run0 0 0 3 4 (95747776633264) false = box9478_2_gram2_left := by decide +kernel

private def box9478_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_2_gram2_run0 0 0 3 4 (95747776633264) true).map Grid.toRows)
private def box9478_2_gram2_right : Option (Grid 12) := box9478_2_gram2_rightRows.map Grid.ofRows
private theorem box9478_2_gram2_right_eq : splitChild? row9478Orientation.signs box9478_2_gram2_run0 0 0 3 4 (95747776633264) true = box9478_2_gram2_right := by decide +kernel

private def box9478_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram2_left.bind (run row9478Orientation.signs 32 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092bab298729882b692a5a2748642b27140314380824021307298b18782b68143a062b27182314031438032402130b187b18460848273a6438143a342403132403210))).map Grid.toRows)
private def box9478_2_gram3_run0 : Option (Grid 12) := box9478_2_gram3_run0Rows.map Grid.ofRows
private theorem box9478_2_gram3_run0_eq : (box9478_2_gram2_left.bind (run row9478Orientation.signs 32 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092bab298729882b692a5a2748642b27140314380824021307298b18782b68143a062b27182314031438032402130b187b18460848273a6438143a342403132403210)) = box9478_2_gram3_run0 := by decide +kernel

private def box9478_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram3_run0.bind (run row9478Orientation.signs 32 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092ba))).map Grid.toRows)
private def box9478_2_gram3_run32 : Option (Grid 12) := box9478_2_gram3_run32Rows.map Grid.ofRows
private theorem box9478_2_gram3_run32_eq : (box9478_2_gram3_run0.bind (run row9478Orientation.signs 32 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092ba)) = box9478_2_gram3_run32 := by decide +kernel

private def box9478_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram3_run32.bind (run row9478Orientation.signs 1 0x42a0))).map Grid.toRows)
private def box9478_2_gram3_run64 : Option (Grid 12) := box9478_2_gram3_run64Rows.map Grid.ofRows
private theorem box9478_2_gram3_run64_eq : (box9478_2_gram3_run32.bind (run row9478Orientation.signs 1 0x42a0)) = box9478_2_gram3_run64 := by decide +kernel

private theorem box9478_2_gram3_run : box9478_2_gram2_left.bind (run row9478Orientation.signs 65 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092bab298729882b692a5a2748642b27140314380824021307298b18782b68143a062b27182314031438032402130b187b18460848273a6438143a342403132403210) = box9478_2_gram3_run64 :=
  run_from_eq row9478Orientation.signs 32 33 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092bab298729882b692a5a2748642b27140314380824021307298b18782b68143a062b27182314031438032402130b187b18460848273a6438143a342403132403210 box9478_2_gram3_run0_eq (run_from_eq row9478Orientation.signs 32 1 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092ba box9478_2_gram3_run32_eq (box9478_2_gram3_run64_eq))

def box9478_2_gram3 : Tree 12 := .close 65 0x42a04280a08782b6a295a47570a4a754a07386a2a6925492a742a342a042804240314380a840824082b9b29854a792a5a29570a4a274a073a742a0424031438092bab298729882b692a5a2748642b27140314380824021307298b18782b68143a062b27182314031438032402130b187b18460848273a6438143a342403132403210
private theorem box9478_2_gram3_checked : box9478_2_gram3.checkToFrom row9478Orientation.signs (fun _ => false) box9478_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box9478_2_gram3_run (by decide +kernel)

private def box9478_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_2_gram2_right.bind (run row9478Orientation.signs 27 0xb084b483b4638043b362b062634260426032b271423140313240213043107298b187b184824381438241403132402140431040313210))).map Grid.toRows)
private def box9478_2_gram4_run0 : Option (Grid 12) := box9478_2_gram4_run0Rows.map Grid.ofRows
private theorem box9478_2_gram4_run0_eq : (box9478_2_gram2_right.bind (run row9478Orientation.signs 27 0xb084b483b4638043b362b062634260426032b271423140313240213043107298b187b184824381438241403132402140431040313210)) = box9478_2_gram4_run0 := by decide +kernel

private theorem box9478_2_gram4_run : box9478_2_gram2_right.bind (run row9478Orientation.signs 27 0xb084b483b4638043b362b062634260426032b271423140313240213043107298b187b184824381438241403132402140431040313210) = box9478_2_gram4_run0 :=
  box9478_2_gram4_run0_eq

def box9478_2_gram4 : Tree 12 := .close 27 0xb084b483b4638043b362b062634260426032b271423140313240213043107298b187b184824381438241403132402140431040313210
private theorem box9478_2_gram4_checked : box9478_2_gram4.checkToFrom row9478Orientation.signs (fun _ => false) box9478_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box9478_2_gram4_run (by decide +kernel)

def box9478_2_gram2 : Tree 12 := .split 13 0xa295a754438086b9b4765476927672a472949674403143804310 3 4 (95747776633264) box9478_2_gram3 box9478_2_gram4
private theorem box9478_2_gram2_checked : box9478_2_gram2.checkToFrom row9478Orientation.signs (fun _ => false) box9478_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box9478_2_gram2_run box9478_2_gram2_left_eq box9478_2_gram2_right_eq box9478_2_gram3_checked box9478_2_gram4_checked

def box9478_2_gram0 : Tree 12 := .split 48 0x403143804310a29540314380431092a5a295403143804310b38792a5a295b987938792a5a29570838173403143804310a8b9a7b987b974a9b98792a5a295403143804310a7b987b9b98787b993b7b98792a5a2954031438087b9b398a398b987 4 7 (-132473887446427) box9478_2_gram1 box9478_2_gram2
private theorem box9478_2_gram0_checked : box9478_2_gram0.checkToFrom row9478Orientation.signs (fun _ => false) box9478_2_start = true :=
  Tree.checkToFrom_split_eq box9478_2_gram0_run box9478_2_gram0_left_eq box9478_2_gram0_right_eq box9478_2_gram1_checked box9478_2_gram2_checked

def box9478_2 : CoherenceTree 12 := .box box9478_2_gram0

theorem box9478_2_checked : box9478_2.withAngles row9478Pattern row9478Orientation.signs row9478Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9478Pattern) (s := row9478Orientation.signs) (cuts := row9478Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box9478_2_gram0)
    box9478_2_start_eq box9478_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
