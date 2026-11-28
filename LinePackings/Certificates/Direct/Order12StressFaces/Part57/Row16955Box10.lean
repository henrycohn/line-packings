module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box16955_10_start : Option (Grid 12) := box16955_10_startRows.map Grid.ofRows
private theorem box16955_10_start_eq : (some (angleStart row16955Pattern row16955Cuts (207851678114774, 208221114021707))) = box16955_10_start := by decide +kernel

private def box16955_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_start.bind (run row16955Orientation.signs 6 0x402121403210a8b6b2a66542))).map Grid.toRows)
private def box16955_10_gram0_run0 : Option (Grid 12) := box16955_10_gram0_run0Rows.map Grid.ofRows
private theorem box16955_10_gram0_run0_eq : (box16955_10_start.bind (run row16955Orientation.signs 6 0x402121403210a8b6b2a66542)) = box16955_10_gram0_run0 := by decide +kernel

private theorem box16955_10_gram0_run : box16955_10_start.bind (run row16955Orientation.signs 6 0x402121403210a8b6b2a66542) = box16955_10_gram0_run0 :=
  box16955_10_gram0_run0_eq

private def box16955_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram0_run0 0 0 0 4 (69737818796687) false).map Grid.toRows)
private def box16955_10_gram0_left : Option (Grid 12) := box16955_10_gram0_leftRows.map Grid.ofRows
private theorem box16955_10_gram0_left_eq : splitChild? row16955Orientation.signs box16955_10_gram0_run0 0 0 0 4 (69737818796687) false = box16955_10_gram0_left := by decide +kernel

private def box16955_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram0_run0 0 0 0 4 (69737818796687) true).map Grid.toRows)
private def box16955_10_gram0_right : Option (Grid 12) := box16955_10_gram0_rightRows.map Grid.ofRows
private theorem box16955_10_gram0_right_eq : splitChild? row16955Orientation.signs box16955_10_gram0_run0 0 0 0 4 (69737818796687) true = box16955_10_gram0_right := by decide +kernel

private def box16955_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram0_left.bind (run row16955Orientation.signs 1 0x7064))).map Grid.toRows)
private def box16955_10_gram1_run0 : Option (Grid 12) := box16955_10_gram1_run0Rows.map Grid.ofRows
private theorem box16955_10_gram1_run0_eq : (box16955_10_gram0_left.bind (run row16955Orientation.signs 1 0x7064)) = box16955_10_gram1_run0 := by decide +kernel

private theorem box16955_10_gram1_run : box16955_10_gram0_left.bind (run row16955Orientation.signs 1 0x7064) = box16955_10_gram1_run0 :=
  box16955_10_gram1_run0_eq

private def box16955_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram1_run0 0 0 0 4 (47616894600892) false).map Grid.toRows)
private def box16955_10_gram1_left : Option (Grid 12) := box16955_10_gram1_leftRows.map Grid.ofRows
private theorem box16955_10_gram1_left_eq : splitChild? row16955Orientation.signs box16955_10_gram1_run0 0 0 0 4 (47616894600892) false = box16955_10_gram1_left := by decide +kernel

private def box16955_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram1_run0 0 0 0 4 (47616894600892) true).map Grid.toRows)
private def box16955_10_gram1_right : Option (Grid 12) := box16955_10_gram1_rightRows.map Grid.ofRows
private theorem box16955_10_gram1_right_eq : splitChild? row16955Orientation.signs box16955_10_gram1_run0 0 0 0 4 (47616894600892) true = box16955_10_gram1_right := by decide +kernel

private def box16955_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram1_left.bind (run row16955Orientation.signs 13 0xb38690434321946063403240b09650966072a142704221404310))).map Grid.toRows)
private def box16955_10_gram2_run0 : Option (Grid 12) := box16955_10_gram2_run0Rows.map Grid.ofRows
private theorem box16955_10_gram2_run0_eq : (box16955_10_gram1_left.bind (run row16955Orientation.signs 13 0xb38690434321946063403240b09650966072a142704221404310)) = box16955_10_gram2_run0 := by decide +kernel

private theorem box16955_10_gram2_run : box16955_10_gram1_left.bind (run row16955Orientation.signs 13 0xb38690434321946063403240b09650966072a142704221404310) = box16955_10_gram2_run0 :=
  box16955_10_gram2_run0_eq

private def box16955_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram2_run0 0 0 0 4 (36556432502995) false).map Grid.toRows)
private def box16955_10_gram2_left : Option (Grid 12) := box16955_10_gram2_leftRows.map Grid.ofRows
private theorem box16955_10_gram2_left_eq : splitChild? row16955Orientation.signs box16955_10_gram2_run0 0 0 0 4 (36556432502995) false = box16955_10_gram2_left := by decide +kernel

private def box16955_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram2_run0 0 0 0 4 (36556432502995) true).map Grid.toRows)
private def box16955_10_gram2_right : Option (Grid 12) := box16955_10_gram2_rightRows.map Grid.ofRows
private theorem box16955_10_gram2_right_eq : splitChild? row16955Orientation.signs box16955_10_gram2_run0 0 0 0 4 (36556432502995) true = box16955_10_gram2_right := by decide +kernel

private def box16955_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram2_left.bind (run row16955Orientation.signs 32 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186b0867164b08390438072753282716590b490976094606140b0a6b386a0867164b083904380726072734263426142704250428271a04194603240614021404310))).map Grid.toRows)
private def box16955_10_gram3_run0 : Option (Grid 12) := box16955_10_gram3_run0Rows.map Grid.ofRows
private theorem box16955_10_gram3_run0_eq : (box16955_10_gram2_left.bind (run row16955Orientation.signs 32 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186b0867164b08390438072753282716590b490976094606140b0a6b386a0867164b083904380726072734263426142704250428271a04194603240614021404310)) = box16955_10_gram3_run0 := by decide +kernel

private def box16955_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram3_run0.bind (run row16955Orientation.signs 32 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186))).map Grid.toRows)
private def box16955_10_gram3_run32 : Option (Grid 12) := box16955_10_gram3_run32Rows.map Grid.ofRows
private theorem box16955_10_gram3_run32_eq : (box16955_10_gram3_run0.bind (run row16955Orientation.signs 32 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186)) = box16955_10_gram3_run32 := by decide +kernel

private def box16955_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram3_run32.bind (run row16955Orientation.signs 32 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b46094606540))).map Grid.toRows)
private def box16955_10_gram3_run64 : Option (Grid 12) := box16955_10_gram3_run64Rows.map Grid.ofRows
private theorem box16955_10_gram3_run64_eq : (box16955_10_gram3_run32.bind (run row16955Orientation.signs 32 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b46094606540)) = box16955_10_gram3_run64 := by decide +kernel

private def box16955_10_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram3_run64.bind (run row16955Orientation.signs 2 0x504254ba))).map Grid.toRows)
private def box16955_10_gram3_run96 : Option (Grid 12) := box16955_10_gram3_run96Rows.map Grid.ofRows
private theorem box16955_10_gram3_run96_eq : (box16955_10_gram3_run64.bind (run row16955Orientation.signs 2 0x504254ba)) = box16955_10_gram3_run96 := by decide +kernel

private theorem box16955_10_gram3_run : box16955_10_gram2_left.bind (run row16955Orientation.signs 98 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186b0867164b08390438072753282716590b490976094606140b0a6b386a0867164b083904380726072734263426142704250428271a04194603240614021404310) = box16955_10_gram3_run96 :=
  run_from_eq row16955Orientation.signs 32 66 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186b0867164b08390438072753282716590b490976094606140b0a6b386a0867164b083904380726072734263426142704250428271a04194603240614021404310 box16955_10_gram3_run0_eq (run_from_eq row16955Orientation.signs 32 34 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186 box16955_10_gram3_run32_eq (run_from_eq row16955Orientation.signs 32 2 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b46094606540 box16955_10_gram3_run64_eq (box16955_10_gram3_run96_eq)))

def box16955_10_gram3 : Tree 12 := .close 98 0x504254ba50b9b087b4a5b795b095b5a49043b562756265425042b781b690b4909760b4609460b240542054ba50b9b086b1a490438072b042b690b490b560b4609460654054ba50b982b6b086b29590438072b0425042b790b490b5609460b240924054ba82b6b086b2959043807250428271b490b56094609260b240924054975097a186b0867164b08390438072753282716590b490976094606140b0a6b386a0867164b083904380726072734263426142704250428271a04194603240614021404310
private theorem box16955_10_gram3_checked : box16955_10_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_10_gram3_run (by decide +kernel)

private def box16955_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram2_right.bind (run row16955Orientation.signs 32 0xb382b3428271b490b38782b6b286b086b795b295b0657164b783b583b283b0839043b342853275328271b4908570976085609460926061405096b295b06585a485947164b0838073b56392439043617260726542734263427142614270425042843254328271924032407140214084304310))).map Grid.toRows)
private def box16955_10_gram4_run0 : Option (Grid 12) := box16955_10_gram4_run0Rows.map Grid.ofRows
private theorem box16955_10_gram4_run0_eq : (box16955_10_gram2_right.bind (run row16955Orientation.signs 32 0xb382b3428271b490b38782b6b286b086b795b295b0657164b783b583b283b0839043b342853275328271b4908570976085609460926061405096b295b06585a485947164b0838073b56392439043617260726542734263427142614270425042843254328271924032407140214084304310)) = box16955_10_gram4_run0 := by decide +kernel

private def box16955_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram4_run0.bind (run row16955Orientation.signs 25 0xb382b3428271b490b38782b6b286b086b795b295b0657164b783b583b283b0839043b342853275328271b490857097608560))).map Grid.toRows)
private def box16955_10_gram4_run32 : Option (Grid 12) := box16955_10_gram4_run32Rows.map Grid.ofRows
private theorem box16955_10_gram4_run32_eq : (box16955_10_gram4_run0.bind (run row16955Orientation.signs 25 0xb382b3428271b490b38782b6b286b086b795b295b0657164b783b583b283b0839043b342853275328271b490857097608560)) = box16955_10_gram4_run32 := by decide +kernel

private theorem box16955_10_gram4_run : box16955_10_gram2_right.bind (run row16955Orientation.signs 57 0xb382b3428271b490b38782b6b286b086b795b295b0657164b783b583b283b0839043b342853275328271b4908570976085609460926061405096b295b06585a485947164b0838073b56392439043617260726542734263427142614270425042843254328271924032407140214084304310) = box16955_10_gram4_run32 :=
  run_from_eq row16955Orientation.signs 32 25 0xb382b3428271b490b38782b6b286b086b795b295b0657164b783b583b283b0839043b342853275328271b4908570976085609460926061405096b295b06585a485947164b0838073b56392439043617260726542734263427142614270425042843254328271924032407140214084304310 box16955_10_gram4_run0_eq (box16955_10_gram4_run32_eq)

def box16955_10_gram4 : Tree 12 := .close 57 0xb382b3428271b490b38782b6b286b086b795b295b0657164b783b583b283b0839043b342853275328271b4908570976085609460926061405096b295b06585a485947164b0838073b56392439043617260726542734263427142614270425042843254328271924032407140214084304310
private theorem box16955_10_gram4_checked : box16955_10_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_10_gram4_run (by decide +kernel)

def box16955_10_gram2 : Tree 12 := .split 13 0xb38690434321946063403240b09650966072a142704221404310 0 4 (36556432502995) box16955_10_gram3 box16955_10_gram4
private theorem box16955_10_gram2_checked : box16955_10_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_10_gram2_run box16955_10_gram2_left_eq box16955_10_gram2_right_eq box16955_10_gram3_checked box16955_10_gram4_checked

private def box16955_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram1_right.bind (run row16955Orientation.signs 24 0x9043504394605497b2957164b493b563924390436142659094609260b397617260727342634270425042324021404310))).map Grid.toRows)
private def box16955_10_gram5_run0 : Option (Grid 12) := box16955_10_gram5_run0Rows.map Grid.ofRows
private theorem box16955_10_gram5_run0_eq : (box16955_10_gram1_right.bind (run row16955Orientation.signs 24 0x9043504394605497b2957164b493b563924390436142659094609260b397617260727342634270425042324021404310)) = box16955_10_gram5_run0 := by decide +kernel

private theorem box16955_10_gram5_run : box16955_10_gram1_right.bind (run row16955Orientation.signs 24 0x9043504394605497b2957164b493b563924390436142659094609260b397617260727342634270425042324021404310) = box16955_10_gram5_run0 :=
  box16955_10_gram5_run0_eq

private def box16955_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram5_run0 0 0 0 4 (58677356698789) false).map Grid.toRows)
private def box16955_10_gram5_left : Option (Grid 12) := box16955_10_gram5_leftRows.map Grid.ofRows
private theorem box16955_10_gram5_left_eq : splitChild? row16955Orientation.signs box16955_10_gram5_run0 0 0 0 4 (58677356698789) false = box16955_10_gram5_left := by decide +kernel

private def box16955_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram5_run0 0 0 0 4 (58677356698789) true).map Grid.toRows)
private def box16955_10_gram5_right : Option (Grid 12) := box16955_10_gram5_rightRows.map Grid.ofRows
private theorem box16955_10_gram5_right_eq : splitChild? row16955Orientation.signs box16955_10_gram5_run0 0 0 0 4 (58677356698789) true = box16955_10_gram5_right := by decide +kernel

private def box16955_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram5_left.bind (run row16955Orientation.signs 22 0xb862827182b6b286b2957164b283b56392436542b34263426142543281328271659094609260324021404310))).map Grid.toRows)
private def box16955_10_gram6_run0 : Option (Grid 12) := box16955_10_gram6_run0Rows.map Grid.ofRows
private theorem box16955_10_gram6_run0_eq : (box16955_10_gram5_left.bind (run row16955Orientation.signs 22 0xb862827182b6b286b2957164b283b56392436542b34263426142543281328271659094609260324021404310)) = box16955_10_gram6_run0 := by decide +kernel

private theorem box16955_10_gram6_run : box16955_10_gram5_left.bind (run row16955Orientation.signs 22 0xb862827182b6b286b2957164b283b56392436542b34263426142543281328271659094609260324021404310) = box16955_10_gram6_run0 :=
  box16955_10_gram6_run0_eq

def box16955_10_gram6 : Tree 12 := .close 22 0xb862827182b6b286b2957164b283b56392436542b34263426142543281328271659094609260324021404310
private theorem box16955_10_gram6_checked : box16955_10_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box16955_10_gram6_run (by decide +kernel)

private def box16955_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram5_right.bind (run row16955Orientation.signs 16 0x32b8b39782b6b795b295b283b5639243b3427342634282719760324021404310))).map Grid.toRows)
private def box16955_10_gram7_run0 : Option (Grid 12) := box16955_10_gram7_run0Rows.map Grid.ofRows
private theorem box16955_10_gram7_run0_eq : (box16955_10_gram5_right.bind (run row16955Orientation.signs 16 0x32b8b39782b6b795b295b283b5639243b3427342634282719760324021404310)) = box16955_10_gram7_run0 := by decide +kernel

private theorem box16955_10_gram7_run : box16955_10_gram5_right.bind (run row16955Orientation.signs 16 0x32b8b39782b6b795b295b283b5639243b3427342634282719760324021404310) = box16955_10_gram7_run0 :=
  box16955_10_gram7_run0_eq

def box16955_10_gram7 : Tree 12 := .close 16 0x32b8b39782b6b795b295b283b5639243b3427342634282719760324021404310
private theorem box16955_10_gram7_checked : box16955_10_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box16955_10_gram7_run (by decide +kernel)

def box16955_10_gram5 : Tree 12 := .split 24 0x9043504394605497b2957164b493b563924390436142659094609260b397617260727342634270425042324021404310 0 4 (58677356698789) box16955_10_gram6 box16955_10_gram7
private theorem box16955_10_gram5_checked : box16955_10_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box16955_10_gram5_run box16955_10_gram5_left_eq box16955_10_gram5_right_eq box16955_10_gram6_checked box16955_10_gram7_checked

def box16955_10_gram1 : Tree 12 := .split 1 0x7064 0 4 (47616894600892) box16955_10_gram2 box16955_10_gram5
private theorem box16955_10_gram1_checked : box16955_10_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_10_gram1_run box16955_10_gram1_left_eq box16955_10_gram1_right_eq box16955_10_gram2_checked box16955_10_gram5_checked

private def box16955_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram0_right.bind (run row16955Orientation.signs 32 0x7164b49361429760946021404310b397b795b29573649264b56360727562704240219460634021404310b39740212140604292314021659032402140736470649254914361726042504240219460634021404310))).map Grid.toRows)
private def box16955_10_gram8_run0 : Option (Grid 12) := box16955_10_gram8_run0Rows.map Grid.ofRows
private theorem box16955_10_gram8_run0_eq : (box16955_10_gram0_right.bind (run row16955Orientation.signs 32 0x7164b49361429760946021404310b397b795b29573649264b56360727562704240219460634021404310b39740212140604292314021659032402140736470649254914361726042504240219460634021404310)) = box16955_10_gram8_run0 := by decide +kernel

private def box16955_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram8_run0.bind (run row16955Orientation.signs 10 0x7164b49361429760946021404310b397b795b295))).map Grid.toRows)
private def box16955_10_gram8_run32 : Option (Grid 12) := box16955_10_gram8_run32Rows.map Grid.ofRows
private theorem box16955_10_gram8_run32_eq : (box16955_10_gram8_run0.bind (run row16955Orientation.signs 10 0x7164b49361429760946021404310b397b795b295)) = box16955_10_gram8_run32 := by decide +kernel

private theorem box16955_10_gram8_run : box16955_10_gram0_right.bind (run row16955Orientation.signs 42 0x7164b49361429760946021404310b397b795b29573649264b56360727562704240219460634021404310b39740212140604292314021659032402140736470649254914361726042504240219460634021404310) = box16955_10_gram8_run32 :=
  run_from_eq row16955Orientation.signs 32 10 0x7164b49361429760946021404310b397b795b29573649264b56360727562704240219460634021404310b39740212140604292314021659032402140736470649254914361726042504240219460634021404310 box16955_10_gram8_run0_eq (box16955_10_gram8_run32_eq)

private def box16955_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram8_run32 0 0 0 4 (85668225243724) false).map Grid.toRows)
private def box16955_10_gram8_left : Option (Grid 12) := box16955_10_gram8_leftRows.map Grid.ofRows
private theorem box16955_10_gram8_left_eq : splitChild? row16955Orientation.signs box16955_10_gram8_run32 0 0 0 4 (85668225243724) false = box16955_10_gram8_left := by decide +kernel

private def box16955_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_10_gram8_run32 0 0 0 4 (85668225243724) true).map Grid.toRows)
private def box16955_10_gram8_right : Option (Grid 12) := box16955_10_gram8_rightRows.map Grid.ofRows
private theorem box16955_10_gram8_right_eq : splitChild? row16955Orientation.signs box16955_10_gram8_run32 0 0 0 4 (85668225243724) true = box16955_10_gram8_right := by decide +kernel

private def box16955_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310))).map Grid.toRows)
private def box16955_10_gram9_run0 : Option (Grid 12) := box16955_10_gram9_run0Rows.map Grid.ofRows
private theorem box16955_10_gram9_run0_eq : (box16955_10_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310)) = box16955_10_gram9_run0 := by decide +kernel

private theorem box16955_10_gram9_run : box16955_10_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310) = box16955_10_gram9_run0 :=
  box16955_10_gram9_run0_eq

def box16955_10_gram9 : Tree 12 := .close 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310
private theorem box16955_10_gram9_checked : box16955_10_gram9.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box16955_10_gram9_run (by decide +kernel)

private def box16955_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_10_gram8_right.bind (run row16955Orientation.signs 12 0x32b8b396b386b295b2839283987182716340324021404310))).map Grid.toRows)
private def box16955_10_gram10_run0 : Option (Grid 12) := box16955_10_gram10_run0Rows.map Grid.ofRows
private theorem box16955_10_gram10_run0_eq : (box16955_10_gram8_right.bind (run row16955Orientation.signs 12 0x32b8b396b386b295b2839283987182716340324021404310)) = box16955_10_gram10_run0 := by decide +kernel

private theorem box16955_10_gram10_run : box16955_10_gram8_right.bind (run row16955Orientation.signs 12 0x32b8b396b386b295b2839283987182716340324021404310) = box16955_10_gram10_run0 :=
  box16955_10_gram10_run0_eq

def box16955_10_gram10 : Tree 12 := .close 12 0x32b8b396b386b295b2839283987182716340324021404310
private theorem box16955_10_gram10_checked : box16955_10_gram10.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box16955_10_gram10_run (by decide +kernel)

def box16955_10_gram8 : Tree 12 := .split 42 0x7164b49361429760946021404310b397b795b29573649264b56360727562704240219460634021404310b39740212140604292314021659032402140736470649254914361726042504240219460634021404310 0 4 (85668225243724) box16955_10_gram9 box16955_10_gram10
private theorem box16955_10_gram8_checked : box16955_10_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_10_gram8_run box16955_10_gram8_left_eq box16955_10_gram8_right_eq box16955_10_gram9_checked box16955_10_gram10_checked

def box16955_10_gram0 : Tree 12 := .split 6 0x402121403210a8b6b2a66542 0 4 (69737818796687) box16955_10_gram1 box16955_10_gram8
private theorem box16955_10_gram0_checked : box16955_10_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_10_start = true :=
  Tree.checkToFrom_split_eq box16955_10_gram0_run box16955_10_gram0_left_eq box16955_10_gram0_right_eq box16955_10_gram1_checked box16955_10_gram8_checked

def box16955_10 : CoherenceTree 12 := .box box16955_10_gram0

theorem box16955_10_checked : box16955_10.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box16955_10_gram0)
    box16955_10_start_eq box16955_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
