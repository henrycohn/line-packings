module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box22604_1_start : Option (Grid 12) := box22604_1_startRows.map Grid.ofRows
private theorem box22604_1_start_eq : (some (angleStart row22604Pattern row22604Cuts (204157319045446, 204526754952379))) = box22604_1_start := by decide +kernel

private def box22604_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_start.bind (run row22604Orientation.signs 10 0x7154215332102153a496b1757351853164903280))).map Grid.toRows)
private def box22604_1_gram0_run0 : Option (Grid 12) := box22604_1_gram0_run0Rows.map Grid.ofRows
private theorem box22604_1_gram0_run0_eq : (box22604_1_start.bind (run row22604Orientation.signs 10 0x7154215332102153a496b1757351853164903280)) = box22604_1_gram0_run0 := by decide +kernel

private theorem box22604_1_gram0_run : box22604_1_start.bind (run row22604Orientation.signs 10 0x7154215332102153a496b1757351853164903280) = box22604_1_gram0_run0 :=
  box22604_1_gram0_run0_eq

private def box22604_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram0_run0 0 0 2 3 (39017047893234) false).map Grid.toRows)
private def box22604_1_gram0_left : Option (Grid 12) := box22604_1_gram0_leftRows.map Grid.ofRows
private theorem box22604_1_gram0_left_eq : splitChild? row22604Orientation.signs box22604_1_gram0_run0 0 0 2 3 (39017047893234) false = box22604_1_gram0_left := by decide +kernel

private def box22604_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram0_run0 0 0 2 3 (39017047893234) true).map Grid.toRows)
private def box22604_1_gram0_right : Option (Grid 12) := box22604_1_gram0_rightRows.map Grid.ofRows
private theorem box22604_1_gram0_right_eq : splitChild? row22604Orientation.signs box22604_1_gram0_run0 0 0 2 3 (39017047893234) true = box22604_1_gram0_right := by decide +kernel

private def box22604_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram0_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_1_gram1_run0 : Option (Grid 12) := box22604_1_gram1_run0Rows.map Grid.ofRows
private theorem box22604_1_gram1_run0_eq : (box22604_1_gram0_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_1_gram1_run0 := by decide +kernel

private theorem box22604_1_gram1_run : box22604_1_gram0_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_1_gram1_run0 :=
  box22604_1_gram1_run0_eq

private def box22604_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram1_run0 0 0 0 9 (38747094576212) false).map Grid.toRows)
private def box22604_1_gram1_left : Option (Grid 12) := box22604_1_gram1_leftRows.map Grid.ofRows
private theorem box22604_1_gram1_left_eq : splitChild? row22604Orientation.signs box22604_1_gram1_run0 0 0 0 9 (38747094576212) false = box22604_1_gram1_left := by decide +kernel

private def box22604_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram1_run0 0 0 0 9 (38747094576212) true).map Grid.toRows)
private def box22604_1_gram1_right : Option (Grid 12) := box22604_1_gram1_rightRows.map Grid.ofRows
private theorem box22604_1_gram1_right_eq : splitChild? row22604Orientation.signs box22604_1_gram1_run0 0 0 0 9 (38747094576212) true = box22604_1_gram1_right := by decide +kernel

private def box22604_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260849661746490))).map Grid.toRows)
private def box22604_1_gram2_run0 : Option (Grid 12) := box22604_1_gram2_run0Rows.map Grid.ofRows
private theorem box22604_1_gram2_run0_eq : (box22604_1_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260849661746490)) = box22604_1_gram2_run0 := by decide +kernel

private theorem box22604_1_gram2_run : box22604_1_gram1_left.bind (run row22604Orientation.signs 6 0x654054714260849661746490) = box22604_1_gram2_run0 :=
  box22604_1_gram2_run0_eq

private def box22604_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram2_run0 0 0 2 3 (26848891061437) false).map Grid.toRows)
private def box22604_1_gram2_left : Option (Grid 12) := box22604_1_gram2_leftRows.map Grid.ofRows
private theorem box22604_1_gram2_left_eq : splitChild? row22604Orientation.signs box22604_1_gram2_run0 0 0 2 3 (26848891061437) false = box22604_1_gram2_left := by decide +kernel

private def box22604_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram2_run0 0 0 2 3 (26848891061437) true).map Grid.toRows)
private def box22604_1_gram2_right : Option (Grid 12) := box22604_1_gram2_rightRows.map Grid.ofRows
private theorem box22604_1_gram2_right_eq : splitChild? row22604Orientation.signs box22604_1_gram2_run0 0 0 2 3 (26848891061437) true = box22604_1_gram2_right := by decide +kernel

private def box22604_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram2_left.bind (run row22604Orientation.signs 10 0x9160b28761528721439621536352803250212130))).map Grid.toRows)
private def box22604_1_gram3_run0 : Option (Grid 12) := box22604_1_gram3_run0Rows.map Grid.ofRows
private theorem box22604_1_gram3_run0_eq : (box22604_1_gram2_left.bind (run row22604Orientation.signs 10 0x9160b28761528721439621536352803250212130)) = box22604_1_gram3_run0 := by decide +kernel

private theorem box22604_1_gram3_run : box22604_1_gram2_left.bind (run row22604Orientation.signs 10 0x9160b28761528721439621536352803250212130) = box22604_1_gram3_run0 :=
  box22604_1_gram3_run0_eq

private def box22604_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram3_run0 0 0 0 9 (26713914402926) false).map Grid.toRows)
private def box22604_1_gram3_left : Option (Grid 12) := box22604_1_gram3_leftRows.map Grid.ofRows
private theorem box22604_1_gram3_left_eq : splitChild? row22604Orientation.signs box22604_1_gram3_run0 0 0 0 9 (26713914402926) false = box22604_1_gram3_left := by decide +kernel

private def box22604_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram3_run0 0 0 0 9 (26713914402926) true).map Grid.toRows)
private def box22604_1_gram3_right : Option (Grid 12) := box22604_1_gram3_rightRows.map Grid.ofRows
private theorem box22604_1_gram3_right_eq : splitChild? row22604Orientation.signs box22604_1_gram3_run0 0 0 0 9 (26713914402926) true = box22604_1_gram3_right := by decide +kernel

private def box22604_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram3_left.bind (run row22604Orientation.signs 32 0x8253538285baa8b9b9a5b573b382b53275327321983082968096958673647164b9839283b2736582b3827642853280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642423140316490639043906190983092309130))).map Grid.toRows)
private def box22604_1_gram4_run0 : Option (Grid 12) := box22604_1_gram4_run0Rows.map Grid.ofRows
private theorem box22604_1_gram4_run0_eq : (box22604_1_gram3_left.bind (run row22604Orientation.signs 32 0x8253538285baa8b9b9a5b573b382b53275327321983082968096958673647164b9839283b2736582b3827642853280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642423140316490639043906190983092309130)) = box22604_1_gram4_run0 := by decide +kernel

private def box22604_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram4_run0.bind (run row22604Orientation.signs 21 0x8253538285baa8b9b9a5b573b382b53275327321983082968096958673647164b9839283b2736582b382))).map Grid.toRows)
private def box22604_1_gram4_run32 : Option (Grid 12) := box22604_1_gram4_run32Rows.map Grid.ofRows
private theorem box22604_1_gram4_run32_eq : (box22604_1_gram4_run0.bind (run row22604Orientation.signs 21 0x8253538285baa8b9b9a5b573b382b53275327321983082968096958673647164b9839283b2736582b382)) = box22604_1_gram4_run32 := by decide +kernel

private theorem box22604_1_gram4_run : box22604_1_gram3_left.bind (run row22604Orientation.signs 53 0x8253538285baa8b9b9a5b573b382b53275327321983082968096958673647164b9839283b2736582b3827642853280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642423140316490639043906190983092309130) = box22604_1_gram4_run32 :=
  run_from_eq row22604Orientation.signs 32 21 0x8253538285baa8b9b9a5b573b382b53275327321983082968096958673647164b9839283b2736582b3827642853280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642423140316490639043906190983092309130 box22604_1_gram4_run0_eq (box22604_1_gram4_run32_eq)

def box22604_1_gram4 : Tree 12 := .close 53 0x8253538285baa8b9b9a5b573b382b53275327321983082968096958673647164b9839283b2736582b3827642853280324231732164904390426098307320951085a6a8968296809673647164706492839863956243627642423140316490639043906190983092309130
private theorem box22604_1_gram4_checked : box22604_1_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box22604_1_gram4_run (by decide +kernel)

private def box22604_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram3_right.bind (run row22604Orientation.signs 32 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a095719497647364215387619741534142314031872150216490439095407194976481325471974154319231403164904390719492839741403198607394719497646193986395624391649063904390983092309130))).map Grid.toRows)
private def box22604_1_gram5_run0 : Option (Grid 12) := box22604_1_gram5_run0Rows.map Grid.ofRows
private theorem box22604_1_gram5_run0_eq : (box22604_1_gram3_right.bind (run row22604Orientation.signs 32 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a095719497647364215387619741534142314031872150216490439095407194976481325471974154319231403164904390719492839741403198607394719497646193986395624391649063904390983092309130)) = box22604_1_gram5_run0 := by decide +kernel

private def box22604_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram5_run0.bind (run row22604Orientation.signs 32 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a0957194976473642153876197415341423140318721))).map Grid.toRows)
private def box22604_1_gram5_run32 : Option (Grid 12) := box22604_1_gram5_run32Rows.map Grid.ofRows
private theorem box22604_1_gram5_run32_eq : (box22604_1_gram5_run0.bind (run row22604Orientation.signs 32 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a0957194976473642153876197415341423140318721)) = box22604_1_gram5_run32 := by decide +kernel

private def box22604_1_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram5_run32.bind (run row22604Orientation.signs 10 0x8253538285bab5a9b974a864b983b3829562b532))).map Grid.toRows)
private def box22604_1_gram5_run64 : Option (Grid 12) := box22604_1_gram5_run64Rows.map Grid.ofRows
private theorem box22604_1_gram5_run64_eq : (box22604_1_gram5_run32.bind (run row22604Orientation.signs 10 0x8253538285bab5a9b974a864b983b3829562b532)) = box22604_1_gram5_run64 := by decide +kernel

private theorem box22604_1_gram5_run : box22604_1_gram3_right.bind (run row22604Orientation.signs 74 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a095719497647364215387619741534142314031872150216490439095407194976481325471974154319231403164904390719492839741403198607394719497646193986395624391649063904390983092309130) = box22604_1_gram5_run64 :=
  run_from_eq row22604Orientation.signs 32 42 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a095719497647364215387619741534142314031872150216490439095407194976481325471974154319231403164904390719492839741403198607394719497646193986395624391649063904390983092309130 box22604_1_gram5_run0_eq (run_from_eq row22604Orientation.signs 32 10 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a0957194976473642153876197415341423140318721 box22604_1_gram5_run32_eq (box22604_1_gram5_run64_eq))

def box22604_1_gram5 : Tree 12 := .close 74 0x8253538285bab5a9b974a864b983b3829562b532b43284619741b273b382b273b3828432b273b382b273b3827364b273b3827321a490649043904260b287a095719497647364215387619741534142314031872150216490439095407194976481325471974154319231403164904390719492839741403198607394719497646193986395624391649063904390983092309130
private theorem box22604_1_gram5_checked : box22604_1_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box22604_1_gram5_run (by decide +kernel)

def box22604_1_gram3 : Tree 12 := .split 10 0x9160b28761528721439621536352803250212130 0 9 (26713914402926) box22604_1_gram4 box22604_1_gram5
private theorem box22604_1_gram3_checked : box22604_1_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_1_gram3_run box22604_1_gram3_left_eq box22604_1_gram3_right_eq box22604_1_gram4_checked box22604_1_gram5_checked

private def box22604_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_1_gram6_run0 : Option (Grid 12) := box22604_1_gram6_run0Rows.map Grid.ofRows
private theorem box22604_1_gram6_run0_eq : (box22604_1_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_1_gram6_run0 := by decide +kernel

private theorem box22604_1_gram6_run : box22604_1_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_1_gram6_run0 :=
  box22604_1_gram6_run0_eq

def box22604_1_gram6 : Tree 12 := .close 2 0x50212130
private theorem box22604_1_gram6_checked : box22604_1_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_1_gram6_run (by decide +kernel)

def box22604_1_gram2 : Tree 12 := .split 6 0x654054714260849661746490 2 3 (26848891061437) box22604_1_gram3 box22604_1_gram6
private theorem box22604_1_gram2_checked : box22604_1_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_1_gram2_run box22604_1_gram2_left_eq box22604_1_gram2_right_eq box22604_1_gram3_checked box22604_1_gram6_checked

private def box22604_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram1_right.bind (run row22604Orientation.signs 14 0x71949764649040314390435197415471719443919130976464909140))).map Grid.toRows)
private def box22604_1_gram7_run0 : Option (Grid 12) := box22604_1_gram7_run0Rows.map Grid.ofRows
private theorem box22604_1_gram7_run0_eq : (box22604_1_gram1_right.bind (run row22604Orientation.signs 14 0x71949764649040314390435197415471719443919130976464909140)) = box22604_1_gram7_run0 := by decide +kernel

private theorem box22604_1_gram7_run : box22604_1_gram1_right.bind (run row22604Orientation.signs 14 0x71949764649040314390435197415471719443919130976464909140) = box22604_1_gram7_run0 :=
  box22604_1_gram7_run0_eq

private def box22604_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram7_run0 0 0 2 3 (26848891061437) false).map Grid.toRows)
private def box22604_1_gram7_left : Option (Grid 12) := box22604_1_gram7_leftRows.map Grid.ofRows
private theorem box22604_1_gram7_left_eq : splitChild? row22604Orientation.signs box22604_1_gram7_run0 0 0 2 3 (26848891061437) false = box22604_1_gram7_left := by decide +kernel

private def box22604_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram7_run0 0 0 2 3 (26848891061437) true).map Grid.toRows)
private def box22604_1_gram7_right : Option (Grid 12) := box22604_1_gram7_rightRows.map Grid.ofRows
private theorem box22604_1_gram7_right_eq : splitChild? row22604Orientation.signs box22604_1_gram7_run0 0 0 2 3 (26848891061437) true = box22604_1_gram7_right := by decide +kernel

private def box22604_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram7_left.bind (run row22604Orientation.signs 13 0x7194403143519741719454719741439071949741403143902130))).map Grid.toRows)
private def box22604_1_gram8_run0 : Option (Grid 12) := box22604_1_gram8_run0Rows.map Grid.ofRows
private theorem box22604_1_gram8_run0_eq : (box22604_1_gram7_left.bind (run row22604Orientation.signs 13 0x7194403143519741719454719741439071949741403143902130)) = box22604_1_gram8_run0 := by decide +kernel

private theorem box22604_1_gram8_run : box22604_1_gram7_left.bind (run row22604Orientation.signs 13 0x7194403143519741719454719741439071949741403143902130) = box22604_1_gram8_run0 :=
  box22604_1_gram8_run0_eq

private def box22604_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram8_run0 0 0 0 9 (50780274749498) false).map Grid.toRows)
private def box22604_1_gram8_left : Option (Grid 12) := box22604_1_gram8_leftRows.map Grid.ofRows
private theorem box22604_1_gram8_left_eq : splitChild? row22604Orientation.signs box22604_1_gram8_run0 0 0 0 9 (50780274749498) false = box22604_1_gram8_left := by decide +kernel

private def box22604_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram8_run0 0 0 0 9 (50780274749498) true).map Grid.toRows)
private def box22604_1_gram8_right : Option (Grid 12) := box22604_1_gram8_rightRows.map Grid.ofRows
private theorem box22604_1_gram8_right_eq : splitChild? row22604Orientation.signs box22604_1_gram8_run0 0 0 0 9 (50780274749498) true = box22604_1_gram8_right := by decide +kernel

private def box22604_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram8_left.bind (run row22604Orientation.signs 32 0xb28740318721502171942153b3824390b287547197419541734153414031872143907194617497648132974140316490439071949764619340316490639043909130))).map Grid.toRows)
private def box22604_1_gram9_run0 : Option (Grid 12) := box22604_1_gram9_run0Rows.map Grid.ofRows
private theorem box22604_1_gram9_run0_eq : (box22604_1_gram8_left.bind (run row22604Orientation.signs 32 0xb28740318721502171942153b3824390b287547197419541734153414031872143907194617497648132974140316490439071949764619340316490639043909130)) = box22604_1_gram9_run0 := by decide +kernel

private def box22604_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram9_run0.bind (run row22604Orientation.signs 1 0xb287))).map Grid.toRows)
private def box22604_1_gram9_run32 : Option (Grid 12) := box22604_1_gram9_run32Rows.map Grid.ofRows
private theorem box22604_1_gram9_run32_eq : (box22604_1_gram9_run0.bind (run row22604Orientation.signs 1 0xb287)) = box22604_1_gram9_run32 := by decide +kernel

private theorem box22604_1_gram9_run : box22604_1_gram8_left.bind (run row22604Orientation.signs 33 0xb28740318721502171942153b3824390b287547197419541734153414031872143907194617497648132974140316490439071949764619340316490639043909130) = box22604_1_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0xb28740318721502171942153b3824390b287547197419541734153414031872143907194617497648132974140316490439071949764619340316490639043909130 box22604_1_gram9_run0_eq (box22604_1_gram9_run32_eq)

private def box22604_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram9_run32 0 0 2 3 (20764812645538) false).map Grid.toRows)
private def box22604_1_gram9_left : Option (Grid 12) := box22604_1_gram9_leftRows.map Grid.ofRows
private theorem box22604_1_gram9_left_eq : splitChild? row22604Orientation.signs box22604_1_gram9_run32 0 0 2 3 (20764812645538) false = box22604_1_gram9_left := by decide +kernel

private def box22604_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram9_run32 0 0 2 3 (20764812645538) true).map Grid.toRows)
private def box22604_1_gram9_right : Option (Grid 12) := box22604_1_gram9_rightRows.map Grid.ofRows
private theorem box22604_1_gram9_right_eq : splitChild? row22604Orientation.signs box22604_1_gram9_run32 0 0 2 3 (20764812645538) true = box22604_1_gram9_right := by decide +kernel

private def box22604_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram9_left.bind (run row22604Orientation.signs 32 0xb273b253b382738287b1b271b5a9b375b175b974b983b453b382b1829830b5a9b974b983b2739863b38263529832b5327532b432b13281328032974195417341534154319231423173214390954065402130))).map Grid.toRows)
private def box22604_1_gram10_run0 : Option (Grid 12) := box22604_1_gram10_run0Rows.map Grid.ofRows
private theorem box22604_1_gram10_run0_eq : (box22604_1_gram9_left.bind (run row22604Orientation.signs 32 0xb273b253b382738287b1b271b5a9b375b175b974b983b453b382b1829830b5a9b974b983b2739863b38263529832b5327532b432b13281328032974195417341534154319231423173214390954065402130)) = box22604_1_gram10_run0 := by decide +kernel

private def box22604_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram10_run0.bind (run row22604Orientation.signs 9 0xb273b253b382738287b1b271b5a9b375b175))).map Grid.toRows)
private def box22604_1_gram10_run32 : Option (Grid 12) := box22604_1_gram10_run32Rows.map Grid.ofRows
private theorem box22604_1_gram10_run32_eq : (box22604_1_gram10_run0.bind (run row22604Orientation.signs 9 0xb273b253b382738287b1b271b5a9b375b175)) = box22604_1_gram10_run32 := by decide +kernel

private theorem box22604_1_gram10_run : box22604_1_gram9_left.bind (run row22604Orientation.signs 41 0xb273b253b382738287b1b271b5a9b375b175b974b983b453b382b1829830b5a9b974b983b2739863b38263529832b5327532b432b13281328032974195417341534154319231423173214390954065402130) = box22604_1_gram10_run32 :=
  run_from_eq row22604Orientation.signs 32 9 0xb273b253b382738287b1b271b5a9b375b175b974b983b453b382b1829830b5a9b974b983b2739863b38263529832b5327532b432b13281328032974195417341534154319231423173214390954065402130 box22604_1_gram10_run0_eq (box22604_1_gram10_run32_eq)

def box22604_1_gram10 : Tree 12 := .close 41 0xb273b253b382738287b1b271b5a9b375b175b974b983b453b382b1829830b5a9b974b983b2739863b38263529832b5327532b432b13281328032974195417341534154319231423173214390954065402130
private theorem box22604_1_gram10_checked : box22604_1_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box22604_1_gram10_run (by decide +kernel)

private def box22604_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram9_right.bind (run row22604Orientation.signs 23 0x85bab5a9a876a795b974b983b573986363529832b53285327532b432953192314231872176217321532165402130))).map Grid.toRows)
private def box22604_1_gram11_run0 : Option (Grid 12) := box22604_1_gram11_run0Rows.map Grid.ofRows
private theorem box22604_1_gram11_run0_eq : (box22604_1_gram9_right.bind (run row22604Orientation.signs 23 0x85bab5a9a876a795b974b983b573986363529832b53285327532b432953192314231872176217321532165402130)) = box22604_1_gram11_run0 := by decide +kernel

private theorem box22604_1_gram11_run : box22604_1_gram9_right.bind (run row22604Orientation.signs 23 0x85bab5a9a876a795b974b983b573986363529832b53285327532b432953192314231872176217321532165402130) = box22604_1_gram11_run0 :=
  box22604_1_gram11_run0_eq

def box22604_1_gram11 : Tree 12 := .close 23 0x85bab5a9a876a795b974b983b573986363529832b53285327532b432953192314231872176217321532165402130
private theorem box22604_1_gram11_checked : box22604_1_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_1_gram11_run (by decide +kernel)

def box22604_1_gram9 : Tree 12 := .split 33 0xb28740318721502171942153b3824390b287547197419541734153414031872143907194617497648132974140316490439071949764619340316490639043909130 2 3 (20764812645538) box22604_1_gram10 box22604_1_gram11
private theorem box22604_1_gram9_checked : box22604_1_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box22604_1_gram9_run box22604_1_gram9_left_eq box22604_1_gram9_right_eq box22604_1_gram10_checked box22604_1_gram11_checked

private def box22604_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram8_right.bind (run row22604Orientation.signs 32 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b28773957194975387325471435197419541534154314031872143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073957194547143519741954153415431403143907194547143519741403143907194547143519741403143907194547197417341403143907194976497414031649043909130))).map Grid.toRows)
private def box22604_1_gram12_run0 : Option (Grid 12) := box22604_1_gram12_run0Rows.map Grid.ofRows
private theorem box22604_1_gram12_run0_eq : (box22604_1_gram8_right.bind (run row22604Orientation.signs 32 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b28773957194975387325471435197419541534154314031872143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073957194547143519741954153415431403143907194547143519741403143907194547143519741403143907194547197417341403143907194976497414031649043909130)) = box22604_1_gram12_run0 := by decide +kernel

private def box22604_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram12_run0.bind (run row22604Orientation.signs 32 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b287739571949753873254714351974195415341543140318721439073957194975321535471435197419541534154314031439073957194975354714351974195415341543140314390739571945471))).map Grid.toRows)
private def box22604_1_gram12_run32 : Option (Grid 12) := box22604_1_gram12_run32Rows.map Grid.ofRows
private theorem box22604_1_gram12_run32_eq : (box22604_1_gram12_run0.bind (run row22604Orientation.signs 32 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b287739571949753873254714351974195415341543140318721439073957194975321535471435197419541534154314031439073957194975354714351974195415341543140314390739571945471)) = box22604_1_gram12_run32 := by decide +kernel

private def box22604_1_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram12_run32.bind (run row22604Orientation.signs 32 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b2877395719497538732547143519741))).map Grid.toRows)
private def box22604_1_gram12_run64 : Option (Grid 12) := box22604_1_gram12_run64Rows.map Grid.ofRows
private theorem box22604_1_gram12_run64_eq : (box22604_1_gram12_run32.bind (run row22604Orientation.signs 32 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b2877395719497538732547143519741)) = box22604_1_gram12_run64 := by decide +kernel

private def box22604_1_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram12_run64.bind (run row22604Orientation.signs 18 0x73956193b273b3825471974173957194b273986397534253b38263529741954153415431))).map Grid.toRows)
private def box22604_1_gram12_run96 : Option (Grid 12) := box22604_1_gram12_run96Rows.map Grid.ofRows
private theorem box22604_1_gram12_run96_eq : (box22604_1_gram12_run64.bind (run row22604Orientation.signs 18 0x73956193b273b3825471974173957194b273986397534253b38263529741954153415431)) = box22604_1_gram12_run96 := by decide +kernel

private theorem box22604_1_gram12_run : box22604_1_gram8_right.bind (run row22604Orientation.signs 114 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b28773957194975387325471435197419541534154314031872143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073957194547143519741954153415431403143907194547143519741403143907194547143519741403143907194547197417341403143907194976497414031649043909130) = box22604_1_gram12_run96 :=
  run_from_eq row22604Orientation.signs 32 82 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b28773957194975387325471435197419541534154314031872143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073957194547143519741954153415431403143907194547143519741403143907194547143519741403143907194547197417341403143907194976497414031649043909130 box22604_1_gram12_run0_eq (run_from_eq row22604Orientation.signs 32 50 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b287739571949753873254714351974195415341543140318721439073957194975321535471435197419541534154314031439073957194975354714351974195415341543140314390739571945471 box22604_1_gram12_run32_eq (run_from_eq row22604Orientation.signs 32 18 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b2877395719497538732547143519741 box22604_1_gram12_run64_eq (box22604_1_gram12_run96_eq)))

private def box22604_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram12_run96 0 0 2 3 (20764812645538) false).map Grid.toRows)
private def box22604_1_gram12_left : Option (Grid 12) := box22604_1_gram12_leftRows.map Grid.ofRows
private theorem box22604_1_gram12_left_eq : splitChild? row22604Orientation.signs box22604_1_gram12_run96 0 0 2 3 (20764812645538) false = box22604_1_gram12_left := by decide +kernel

private def box22604_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_1_gram12_run96 0 0 2 3 (20764812645538) true).map Grid.toRows)
private def box22604_1_gram12_right : Option (Grid 12) := box22604_1_gram12_rightRows.map Grid.ofRows
private theorem box22604_1_gram12_right_eq : splitChild? row22604Orientation.signs box22604_1_gram12_run96 0 0 2 3 (20764812645538) true = box22604_1_gram12_right := by decide +kernel

private def box22604_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram12_left.bind (run row22604Orientation.signs 19 0x85bab5a9a896b974b983b5739753b382b342983285327532b432954192314231732192302130))).map Grid.toRows)
private def box22604_1_gram13_run0 : Option (Grid 12) := box22604_1_gram13_run0Rows.map Grid.ofRows
private theorem box22604_1_gram13_run0_eq : (box22604_1_gram12_left.bind (run row22604Orientation.signs 19 0x85bab5a9a896b974b983b5739753b382b342983285327532b432954192314231732192302130)) = box22604_1_gram13_run0 := by decide +kernel

private theorem box22604_1_gram13_run : box22604_1_gram12_left.bind (run row22604Orientation.signs 19 0x85bab5a9a896b974b983b5739753b382b342983285327532b432954192314231732192302130) = box22604_1_gram13_run0 :=
  box22604_1_gram13_run0_eq

def box22604_1_gram13 : Tree 12 := .close 19 0x85bab5a9a896b974b983b5739753b382b342983285327532b432954192314231732192302130
private theorem box22604_1_gram13_checked : box22604_1_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box22604_1_gram13_run (by decide +kernel)

private def box22604_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram12_right.bind (run row22604Orientation.signs 21 0x85bab5a9a876a795b974b983b57398639753b3826352b53285327532b432953187217621732153212130))).map Grid.toRows)
private def box22604_1_gram14_run0 : Option (Grid 12) := box22604_1_gram14_run0Rows.map Grid.ofRows
private theorem box22604_1_gram14_run0_eq : (box22604_1_gram12_right.bind (run row22604Orientation.signs 21 0x85bab5a9a876a795b974b983b57398639753b3826352b53285327532b432953187217621732153212130)) = box22604_1_gram14_run0 := by decide +kernel

private theorem box22604_1_gram14_run : box22604_1_gram12_right.bind (run row22604Orientation.signs 21 0x85bab5a9a876a795b974b983b57398639753b3826352b53285327532b432953187217621732153212130) = box22604_1_gram14_run0 :=
  box22604_1_gram14_run0_eq

def box22604_1_gram14 : Tree 12 := .close 21 0x85bab5a9a876a795b974b983b57398639753b3826352b53285327532b432953187217621732153212130
private theorem box22604_1_gram14_checked : box22604_1_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box22604_1_gram14_run (by decide +kernel)

def box22604_1_gram12 : Tree 12 := .split 114 0x73956193b273b3825471974173957194b273986397534253b382635297419541534154314390654073957194b2739753b38297419541534154314031439073957194b2739753b382974195415341543140314390b28773957194975387325471435197419541534154314031872143907395719497532153547143519741954153415431403143907395719497535471435197419541534154314031439073957194547143519741954153415431403143907194547143519741403143907194547143519741403143907194547197417341403143907194976497414031649043909130 2 3 (20764812645538) box22604_1_gram13 box22604_1_gram14
private theorem box22604_1_gram12_checked : box22604_1_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box22604_1_gram12_run box22604_1_gram12_left_eq box22604_1_gram12_right_eq box22604_1_gram13_checked box22604_1_gram14_checked

def box22604_1_gram8 : Tree 12 := .split 13 0x7194403143519741719454719741439071949741403143902130 0 9 (50780274749498) box22604_1_gram9 box22604_1_gram12
private theorem box22604_1_gram8_checked : box22604_1_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box22604_1_gram8_run box22604_1_gram8_left_eq box22604_1_gram8_right_eq box22604_1_gram9_checked box22604_1_gram12_checked

private def box22604_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram7_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_1_gram15_run0 : Option (Grid 12) := box22604_1_gram15_run0Rows.map Grid.ofRows
private theorem box22604_1_gram15_run0_eq : (box22604_1_gram7_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_1_gram15_run0 := by decide +kernel

private theorem box22604_1_gram15_run : box22604_1_gram7_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_1_gram15_run0 :=
  box22604_1_gram15_run0_eq

def box22604_1_gram15 : Tree 12 := .close 2 0x50212130
private theorem box22604_1_gram15_checked : box22604_1_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_1_gram15_run (by decide +kernel)

def box22604_1_gram7 : Tree 12 := .split 14 0x71949764649040314390435197415471719443919130976464909140 2 3 (26848891061437) box22604_1_gram8 box22604_1_gram15
private theorem box22604_1_gram7_checked : box22604_1_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_1_gram7_run box22604_1_gram7_left_eq box22604_1_gram7_right_eq box22604_1_gram8_checked box22604_1_gram15_checked

def box22604_1_gram1 : Tree 12 := .split 2 0x50212130 0 9 (38747094576212) box22604_1_gram2 box22604_1_gram7
private theorem box22604_1_gram1_checked : box22604_1_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_1_gram1_run box22604_1_gram1_left_eq box22604_1_gram1_right_eq box22604_1_gram2_checked box22604_1_gram7_checked

private def box22604_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_1_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_1_gram16_run0 : Option (Grid 12) := box22604_1_gram16_run0Rows.map Grid.ofRows
private theorem box22604_1_gram16_run0_eq : (box22604_1_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_1_gram16_run0 := by decide +kernel

private theorem box22604_1_gram16_run : box22604_1_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_1_gram16_run0 :=
  box22604_1_gram16_run0_eq

def box22604_1_gram16 : Tree 12 := .close 1 0x3120
private theorem box22604_1_gram16_checked : box22604_1_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_1_gram16_run (by decide +kernel)

def box22604_1_gram0 : Tree 12 := .split 10 0x7154215332102153a496b1757351853164903280 2 3 (39017047893234) box22604_1_gram1 box22604_1_gram16
private theorem box22604_1_gram0_checked : box22604_1_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_1_start = true :=
  Tree.checkToFrom_split_eq box22604_1_gram0_run box22604_1_gram0_left_eq box22604_1_gram0_right_eq box22604_1_gram1_checked box22604_1_gram16_checked

def box22604_1 : CoherenceTree 12 := .box box22604_1_gram0

theorem box22604_1_checked : box22604_1.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box22604_1_gram0)
    box22604_1_start_eq box22604_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
