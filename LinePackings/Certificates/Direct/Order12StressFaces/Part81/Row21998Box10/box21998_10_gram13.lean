module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.Bounds

/-! # Gram checks for row 21998 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram3_right.bind (run row21998Orientation.signs 2 0x71208230))).map Grid.toRows)
private def box21998_10_gram13_run0 : Option (Grid 12) := box21998_10_gram13_run0Rows.map Grid.ofRows
private theorem box21998_10_gram13_run0_eq : (box21998_10_gram3_right.bind (run row21998Orientation.signs 2 0x71208230)) = box21998_10_gram13_run0 := by decide +kernel

private theorem box21998_10_gram13_run : box21998_10_gram3_right.bind (run row21998Orientation.signs 2 0x71208230) = box21998_10_gram13_run0 :=
  box21998_10_gram13_run0_eq

private def box21998_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram13_run0 0 0 2 8 (72739205712942) false).map Grid.toRows)
private def box21998_10_gram13_left : Option (Grid 12) := box21998_10_gram13_leftRows.map Grid.ofRows
private theorem box21998_10_gram13_left_eq : splitChild? row21998Orientation.signs box21998_10_gram13_run0 0 0 2 8 (72739205712942) false = box21998_10_gram13_left := by decide +kernel

private def box21998_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram13_run0 0 0 2 8 (72739205712942) true).map Grid.toRows)
private def box21998_10_gram13_right : Option (Grid 12) := box21998_10_gram13_rightRows.map Grid.ofRows
private theorem box21998_10_gram13_right_eq : splitChild? row21998Orientation.signs box21998_10_gram13_run0 0 0 2 8 (72739205712942) true = box21998_10_gram13_right := by decide +kernel

private def box21998_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram13_left.bind (run row21998Orientation.signs 16 0x7398978373989783739897837398978373989783918081307398978373828032))).map Grid.toRows)
private def box21998_10_gram14_run0 : Option (Grid 12) := box21998_10_gram14_run0Rows.map Grid.ofRows
private theorem box21998_10_gram14_run0_eq : (box21998_10_gram13_left.bind (run row21998Orientation.signs 16 0x7398978373989783739897837398978373989783918081307398978373828032)) = box21998_10_gram14_run0 := by decide +kernel

private theorem box21998_10_gram14_run : box21998_10_gram13_left.bind (run row21998Orientation.signs 16 0x7398978373989783739897837398978373989783918081307398978373828032) = box21998_10_gram14_run0 :=
  box21998_10_gram14_run0_eq

private def box21998_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram14_run0 0 0 2 8 (52249965407669) false).map Grid.toRows)
private def box21998_10_gram14_left : Option (Grid 12) := box21998_10_gram14_leftRows.map Grid.ofRows
private theorem box21998_10_gram14_left_eq : splitChild? row21998Orientation.signs box21998_10_gram14_run0 0 0 2 8 (52249965407669) false = box21998_10_gram14_left := by decide +kernel

private def box21998_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram14_run0 0 0 2 8 (52249965407669) true).map Grid.toRows)
private def box21998_10_gram14_right : Option (Grid 12) := box21998_10_gram14_rightRows.map Grid.ofRows
private theorem box21998_10_gram14_right_eq : splitChild? row21998Orientation.signs box21998_10_gram14_run0 0 0 2 8 (52249965407669) true = box21998_10_gram14_right := by decide +kernel

private def box21998_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram14_left.bind (run row21998Orientation.signs 32 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a89732879083b253738261826072803240919781537176907190946081307398328780324091978171903280946091308130739897839083917376827382718270828032))).map Grid.toRows)
private def box21998_10_gram15_run0 : Option (Grid 12) := box21998_10_gram15_run0Rows.map Grid.ofRows
private theorem box21998_10_gram15_run0_eq : (box21998_10_gram14_left.bind (run row21998Orientation.signs 32 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a89732879083b253738261826072803240919781537176907190946081307398328780324091978171903280946091308130739897839083917376827382718270828032)) = box21998_10_gram15_run0 := by decide +kernel

private def box21998_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram15_run0.bind (run row21998Orientation.signs 32 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a8973287))).map Grid.toRows)
private def box21998_10_gram15_run32 : Option (Grid 12) := box21998_10_gram15_run32Rows.map Grid.ofRows
private theorem box21998_10_gram15_run32_eq : (box21998_10_gram15_run0.bind (run row21998Orientation.signs 32 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a8973287)) = box21998_10_gram15_run32 := by decide +kernel

private def box21998_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram15_run32.bind (run row21998Orientation.signs 32 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7))).map Grid.toRows)
private def box21998_10_gram15_run64 : Option (Grid 12) := box21998_10_gram15_run64Rows.map Grid.ofRows
private theorem box21998_10_gram15_run64_eq : (box21998_10_gram15_run32.bind (run row21998Orientation.signs 32 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7)) = box21998_10_gram15_run64 := by decide +kernel

private def box21998_10_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram15_run64.bind (run row21998Orientation.signs 12 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a0))).map Grid.toRows)
private def box21998_10_gram15_run96 : Option (Grid 12) := box21998_10_gram15_run96Rows.map Grid.ofRows
private theorem box21998_10_gram15_run96_eq : (box21998_10_gram15_run64.bind (run row21998Orientation.signs 12 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a0)) = box21998_10_gram15_run96 := by decide +kernel

private theorem box21998_10_gram15_run : box21998_10_gram14_left.bind (run row21998Orientation.signs 108 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a89732879083b253738261826072803240919781537176907190946081307398328780324091978171903280946091308130739897839083917376827382718270828032) = box21998_10_gram15_run96 :=
  run_from_eq row21998Orientation.signs 32 76 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a89732879083b253738261826072803240919781537176907190946081307398328780324091978171903280946091308130739897839083917376827382718270828032 box21998_10_gram15_run0_eq (run_from_eq row21998Orientation.signs 32 44 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a8973287 box21998_10_gram15_run32_eq (run_from_eq row21998Orientation.signs 32 12 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7 box21998_10_gram15_run64_eq (box21998_10_gram15_run96_eq)))

def box21998_10_gram15 : Tree 12 := .close 108 0xb175b7a4b1a47194a174a1647532749197819471a6b0b4a07190b460946074ba7398b065b093908365b2b6826582b482b3826072b832b732803284914091978142b0b4a0b6907690b49094609130813085b9b398739884a7a897b097a0973287a187a0874296b793b093928390839573b25373826072b832b7327532803274914091978195717690749071909460913081307398a89732879083b253738261826072803240919781537176907190946081307398328780324091978171903280946091308130739897839083917376827382718270828032
private theorem box21998_10_gram15_checked : box21998_10_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram15_run (by decide +kernel)

private def box21998_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram14_right.bind (run row21998Orientation.signs 2 0x70828032))).map Grid.toRows)
private def box21998_10_gram16_run0 : Option (Grid 12) := box21998_10_gram16_run0Rows.map Grid.ofRows
private theorem box21998_10_gram16_run0_eq : (box21998_10_gram14_right.bind (run row21998Orientation.signs 2 0x70828032)) = box21998_10_gram16_run0 := by decide +kernel

private theorem box21998_10_gram16_run : box21998_10_gram14_right.bind (run row21998Orientation.signs 2 0x70828032) = box21998_10_gram16_run0 :=
  box21998_10_gram16_run0_eq

private def box21998_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram16_run0 0 0 0 8 (182183564673434) false).map Grid.toRows)
private def box21998_10_gram16_left : Option (Grid 12) := box21998_10_gram16_leftRows.map Grid.ofRows
private theorem box21998_10_gram16_left_eq : splitChild? row21998Orientation.signs box21998_10_gram16_run0 0 0 0 8 (182183564673434) false = box21998_10_gram16_left := by decide +kernel

private def box21998_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram16_run0 0 0 0 8 (182183564673434) true).map Grid.toRows)
private def box21998_10_gram16_right : Option (Grid 12) := box21998_10_gram16_rightRows.map Grid.ofRows
private theorem box21998_10_gram16_right_eq : splitChild? row21998Orientation.signs box21998_10_gram16_run0 0 0 0 8 (182183564673434) true = box21998_10_gram16_right := by decide +kernel

private def box21998_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram16_left.bind (run row21998Orientation.signs 8 0x7690978171909130b093908391808130))).map Grid.toRows)
private def box21998_10_gram17_run0 : Option (Grid 12) := box21998_10_gram17_run0Rows.map Grid.ofRows
private theorem box21998_10_gram17_run0_eq : (box21998_10_gram16_left.bind (run row21998Orientation.signs 8 0x7690978171909130b093908391808130)) = box21998_10_gram17_run0 := by decide +kernel

private theorem box21998_10_gram17_run : box21998_10_gram16_left.bind (run row21998Orientation.signs 8 0x7690978171909130b093908391808130) = box21998_10_gram17_run0 :=
  box21998_10_gram17_run0_eq

private def box21998_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram17_run0 0 0 2 8 (62494585560305) false).map Grid.toRows)
private def box21998_10_gram17_left : Option (Grid 12) := box21998_10_gram17_leftRows.map Grid.ofRows
private theorem box21998_10_gram17_left_eq : splitChild? row21998Orientation.signs box21998_10_gram17_run0 0 0 2 8 (62494585560305) false = box21998_10_gram17_left := by decide +kernel

private def box21998_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram17_run0 0 0 2 8 (62494585560305) true).map Grid.toRows)
private def box21998_10_gram17_right : Option (Grid 12) := box21998_10_gram17_rightRows.map Grid.ofRows
private theorem box21998_10_gram17_right_eq : splitChild? row21998Orientation.signs box21998_10_gram17_run0 0 0 2 8 (62494585560305) true = box21998_10_gram17_right := by decide +kernel

private def box21998_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram17_left.bind (run row21998Orientation.signs 24 0x74bab762749197817190b4609460b286b253b682607240919781b69071909460b09276827690928370826082b8323280))).map Grid.toRows)
private def box21998_10_gram18_run0 : Option (Grid 12) := box21998_10_gram18_run0Rows.map Grid.ofRows
private theorem box21998_10_gram18_run0_eq : (box21998_10_gram17_left.bind (run row21998Orientation.signs 24 0x74bab762749197817190b4609460b286b253b682607240919781b69071909460b09276827690928370826082b8323280)) = box21998_10_gram18_run0 := by decide +kernel

private theorem box21998_10_gram18_run : box21998_10_gram17_left.bind (run row21998Orientation.signs 24 0x74bab762749197817190b4609460b286b253b682607240919781b69071909460b09276827690928370826082b8323280) = box21998_10_gram18_run0 :=
  box21998_10_gram18_run0_eq

def box21998_10_gram18 : Tree 12 := .close 24 0x74bab762749197817190b4609460b286b253b682607240919781b69071909460b09276827690928370826082b8323280
private theorem box21998_10_gram18_checked : box21998_10_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram18_run (by decide +kernel)

private def box21998_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram17_right.bind (run row21998Orientation.signs 24 0x764074ba749140919781b49071909460b0926072b7324091978194609283b25376827382718270826082409132809460))).map Grid.toRows)
private def box21998_10_gram19_run0 : Option (Grid 12) := box21998_10_gram19_run0Rows.map Grid.ofRows
private theorem box21998_10_gram19_run0_eq : (box21998_10_gram17_right.bind (run row21998Orientation.signs 24 0x764074ba749140919781b49071909460b0926072b7324091978194609283b25376827382718270826082409132809460)) = box21998_10_gram19_run0 := by decide +kernel

private theorem box21998_10_gram19_run : box21998_10_gram17_right.bind (run row21998Orientation.signs 24 0x764074ba749140919781b49071909460b0926072b7324091978194609283b25376827382718270826082409132809460) = box21998_10_gram19_run0 :=
  box21998_10_gram19_run0_eq

def box21998_10_gram19 : Tree 12 := .close 24 0x764074ba749140919781b49071909460b0926072b7324091978194609283b25376827382718270826082409132809460
private theorem box21998_10_gram19_checked : box21998_10_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram19_run (by decide +kernel)

def box21998_10_gram17 : Tree 12 := .split 8 0x7690978171909130b093908391808130 2 8 (62494585560305) box21998_10_gram18 box21998_10_gram19
private theorem box21998_10_gram17_checked : box21998_10_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram17_run box21998_10_gram17_left_eq box21998_10_gram17_right_eq box21998_10_gram18_checked box21998_10_gram19_checked

private def box21998_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram16_right.bind (run row21998Orientation.signs 32 0x974171909460974074bab73240919781b490719094609083b253b392b0927382803240919460913081303210b093928321839083b253607280324091946081302130321021839083768260728032769197817190619091308130213032109783218390837682738270828032328082308130))).map Grid.toRows)
private def box21998_10_gram20_run0 : Option (Grid 12) := box21998_10_gram20_run0Rows.map Grid.ofRows
private theorem box21998_10_gram20_run0_eq : (box21998_10_gram16_right.bind (run row21998Orientation.signs 32 0x974171909460974074bab73240919781b490719094609083b253b392b0927382803240919460913081303210b093928321839083b253607280324091946081302130321021839083768260728032769197817190619091308130213032109783218390837682738270828032328082308130)) = box21998_10_gram20_run0 := by decide +kernel

private def box21998_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram20_run0.bind (run row21998Orientation.signs 25 0x974171909460974074bab73240919781b490719094609083b253b392b0927382803240919460913081303210b09392832183))).map Grid.toRows)
private def box21998_10_gram20_run32 : Option (Grid 12) := box21998_10_gram20_run32Rows.map Grid.ofRows
private theorem box21998_10_gram20_run32_eq : (box21998_10_gram20_run0.bind (run row21998Orientation.signs 25 0x974171909460974074bab73240919781b490719094609083b253b392b0927382803240919460913081303210b09392832183)) = box21998_10_gram20_run32 := by decide +kernel

private theorem box21998_10_gram20_run : box21998_10_gram16_right.bind (run row21998Orientation.signs 57 0x974171909460974074bab73240919781b490719094609083b253b392b0927382803240919460913081303210b093928321839083b253607280324091946081302130321021839083768260728032769197817190619091308130213032109783218390837682738270828032328082308130) = box21998_10_gram20_run32 :=
  run_from_eq row21998Orientation.signs 32 25 0x974171909460974074bab73240919781b490719094609083b253b392b0927382803240919460913081303210b093928321839083b253607280324091946081302130321021839083768260728032769197817190619091308130213032109783218390837682738270828032328082308130 box21998_10_gram20_run0_eq (box21998_10_gram20_run32_eq)

def box21998_10_gram20 : Tree 12 := .close 57 0x974171909460974074bab73240919781b490719094609083b253b392b0927382803240919460913081303210b093928321839083b253607280324091946081302130321021839083768260728032769197817190619091308130213032109783218390837682738270828032328082308130
private theorem box21998_10_gram20_checked : box21998_10_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram20_run (by decide +kernel)

def box21998_10_gram16 : Tree 12 := .split 2 0x70828032 0 8 (182183564673434) box21998_10_gram17 box21998_10_gram20
private theorem box21998_10_gram16_checked : box21998_10_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram16_run box21998_10_gram16_left_eq box21998_10_gram16_right_eq box21998_10_gram17_checked box21998_10_gram20_checked

def box21998_10_gram14 : Tree 12 := .split 16 0x7398978373989783739897837398978373989783918081307398978373828032 2 8 (52249965407669) box21998_10_gram15 box21998_10_gram16
private theorem box21998_10_gram14_checked : box21998_10_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram14_run box21998_10_gram14_left_eq box21998_10_gram14_right_eq box21998_10_gram15_checked box21998_10_gram16_checked

private def box21998_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram13_right.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_10_gram21_run0 : Option (Grid 12) := box21998_10_gram21_run0Rows.map Grid.ofRows
private theorem box21998_10_gram21_run0_eq : (box21998_10_gram13_right.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_10_gram21_run0 := by decide +kernel

private theorem box21998_10_gram21_run : box21998_10_gram13_right.bind (run row21998Orientation.signs 2 0x97837382) = box21998_10_gram21_run0 :=
  box21998_10_gram21_run0_eq

private def box21998_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram21_run0 0 0 0 8 (185444990900470) false).map Grid.toRows)
private def box21998_10_gram21_left : Option (Grid 12) := box21998_10_gram21_leftRows.map Grid.ofRows
private theorem box21998_10_gram21_left_eq : splitChild? row21998Orientation.signs box21998_10_gram21_run0 0 0 0 8 (185444990900470) false = box21998_10_gram21_left := by decide +kernel

private def box21998_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram21_run0 0 0 0 8 (185444990900470) true).map Grid.toRows)
private def box21998_10_gram21_right : Option (Grid 12) := box21998_10_gram21_rightRows.map Grid.ofRows
private theorem box21998_10_gram21_right_eq : splitChild? row21998Orientation.signs box21998_10_gram21_run0 0 0 0 8 (185444990900470) true = box21998_10_gram21_right := by decide +kernel

private def box21998_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram21_left.bind (run row21998Orientation.signs 5 0x9130b093908391808410))).map Grid.toRows)
private def box21998_10_gram22_run0 : Option (Grid 12) := box21998_10_gram22_run0Rows.map Grid.ofRows
private theorem box21998_10_gram22_run0_eq : (box21998_10_gram21_left.bind (run row21998Orientation.signs 5 0x9130b093908391808410)) = box21998_10_gram22_run0 := by decide +kernel

private theorem box21998_10_gram22_run : box21998_10_gram21_left.bind (run row21998Orientation.signs 5 0x9130b093908391808410) = box21998_10_gram22_run0 :=
  box21998_10_gram22_run0_eq

private def box21998_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram22_run0 0 0 2 8 (93228446018214) false).map Grid.toRows)
private def box21998_10_gram22_left : Option (Grid 12) := box21998_10_gram22_leftRows.map Grid.ofRows
private theorem box21998_10_gram22_left_eq : splitChild? row21998Orientation.signs box21998_10_gram22_run0 0 0 2 8 (93228446018214) false = box21998_10_gram22_left := by decide +kernel

private def box21998_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram22_run0 0 0 2 8 (93228446018214) true).map Grid.toRows)
private def box21998_10_gram22_right : Option (Grid 12) := box21998_10_gram22_rightRows.map Grid.ofRows
private theorem box21998_10_gram22_right_eq : splitChild? row21998Orientation.signs box21998_10_gram22_run0 0 0 2 8 (93228446018214) true = box21998_10_gram22_right := by decide +kernel

private def box21998_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram22_left.bind (run row21998Orientation.signs 8 0x71904091978171909460978171907082))).map Grid.toRows)
private def box21998_10_gram23_run0 : Option (Grid 12) := box21998_10_gram23_run0Rows.map Grid.ofRows
private theorem box21998_10_gram23_run0_eq : (box21998_10_gram22_left.bind (run row21998Orientation.signs 8 0x71904091978171909460978171907082)) = box21998_10_gram23_run0 := by decide +kernel

private theorem box21998_10_gram23_run : box21998_10_gram22_left.bind (run row21998Orientation.signs 8 0x71904091978171909460978171907082) = box21998_10_gram23_run0 :=
  box21998_10_gram23_run0_eq

private def box21998_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram23_run0 0 0 0 8 (174241647293318) false).map Grid.toRows)
private def box21998_10_gram23_left : Option (Grid 12) := box21998_10_gram23_leftRows.map Grid.ofRows
private theorem box21998_10_gram23_left_eq : splitChild? row21998Orientation.signs box21998_10_gram23_run0 0 0 0 8 (174241647293318) false = box21998_10_gram23_left := by decide +kernel

private def box21998_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram23_run0 0 0 0 8 (174241647293318) true).map Grid.toRows)
private def box21998_10_gram23_right : Option (Grid 12) := box21998_10_gram23_rightRows.map Grid.ofRows
private theorem box21998_10_gram23_right_eq : splitChild? row21998Orientation.signs box21998_10_gram23_run0 0 0 0 8 (174241647293318) true = box21998_10_gram23_right := by decide +kernel

private def box21998_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram23_left.bind (run row21998Orientation.signs 32 0x764074ba6072b7324091b49074909460b2537682607240919781b05153218690769094609130b198b093918390837382718270826082b8329781328021808130))).map Grid.toRows)
private def box21998_10_gram24_run0 : Option (Grid 12) := box21998_10_gram24_run0Rows.map Grid.ofRows
private theorem box21998_10_gram24_run0_eq : (box21998_10_gram23_left.bind (run row21998Orientation.signs 32 0x764074ba6072b7324091b49074909460b2537682607240919781b05153218690769094609130b198b093918390837382718270826082b8329781328021808130)) = box21998_10_gram24_run0 := by decide +kernel

private theorem box21998_10_gram24_run : box21998_10_gram23_left.bind (run row21998Orientation.signs 32 0x764074ba6072b7324091b49074909460b2537682607240919781b05153218690769094609130b198b093918390837382718270826082b8329781328021808130) = box21998_10_gram24_run0 :=
  box21998_10_gram24_run0_eq

def box21998_10_gram24 : Tree 12 := .close 32 0x764074ba6072b7324091b49074909460b2537682607240919781b05153218690769094609130b198b093918390837382718270826082b8329781328021808130
private theorem box21998_10_gram24_checked : box21998_10_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram24_run (by decide +kernel)

private def box21998_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram23_right.bind (run row21998Orientation.signs 28 0x974074ba4091b490946060724091b0519460b1987682b832b73276914091978171906190946091309083b253738270826082978132808130))).map Grid.toRows)
private def box21998_10_gram25_run0 : Option (Grid 12) := box21998_10_gram25_run0Rows.map Grid.ofRows
private theorem box21998_10_gram25_run0_eq : (box21998_10_gram23_right.bind (run row21998Orientation.signs 28 0x974074ba4091b490946060724091b0519460b1987682b832b73276914091978171906190946091309083b253738270826082978132808130)) = box21998_10_gram25_run0 := by decide +kernel

private theorem box21998_10_gram25_run : box21998_10_gram23_right.bind (run row21998Orientation.signs 28 0x974074ba4091b490946060724091b0519460b1987682b832b73276914091978171906190946091309083b253738270826082978132808130) = box21998_10_gram25_run0 :=
  box21998_10_gram25_run0_eq

def box21998_10_gram25 : Tree 12 := .close 28 0x974074ba4091b490946060724091b0519460b1987682b832b73276914091978171906190946091309083b253738270826082978132808130
private theorem box21998_10_gram25_checked : box21998_10_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram25_run (by decide +kernel)

def box21998_10_gram23 : Tree 12 := .split 8 0x71904091978171909460978171907082 0 8 (174241647293318) box21998_10_gram24 box21998_10_gram25
private theorem box21998_10_gram23_checked : box21998_10_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram23_run box21998_10_gram23_left_eq box21998_10_gram23_right_eq box21998_10_gram24_checked box21998_10_gram25_checked

private def box21998_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram22_right.bind (run row21998Orientation.signs 2 0x40919460))).map Grid.toRows)
private def box21998_10_gram26_run0 : Option (Grid 12) := box21998_10_gram26_run0Rows.map Grid.ofRows
private theorem box21998_10_gram26_run0_eq : (box21998_10_gram22_right.bind (run row21998Orientation.signs 2 0x40919460)) = box21998_10_gram26_run0 := by decide +kernel

private theorem box21998_10_gram26_run : box21998_10_gram22_right.bind (run row21998Orientation.signs 2 0x40919460) = box21998_10_gram26_run0 :=
  box21998_10_gram26_run0_eq

private def box21998_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram26_run0 0 0 0 8 (174241647293318) false).map Grid.toRows)
private def box21998_10_gram26_left : Option (Grid 12) := box21998_10_gram26_leftRows.map Grid.ofRows
private theorem box21998_10_gram26_left_eq : splitChild? row21998Orientation.signs box21998_10_gram26_run0 0 0 0 8 (174241647293318) false = box21998_10_gram26_left := by decide +kernel

private def box21998_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram26_run0 0 0 0 8 (174241647293318) true).map Grid.toRows)
private def box21998_10_gram26_right : Option (Grid 12) := box21998_10_gram26_rightRows.map Grid.ofRows
private theorem box21998_10_gram26_right_eq : splitChild? row21998Orientation.signs box21998_10_gram26_run0 0 0 0 8 (174241647293318) true = box21998_10_gram26_right := by decide +kernel

private def box21998_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram26_left.bind (run row21998Orientation.signs 32 0x74bab732b490749094607385b2536052409197816581b051852153215021869071906190978094609130b198b0939183908371532153658273827082b832b1323251218081308520))).map Grid.toRows)
private def box21998_10_gram27_run0 : Option (Grid 12) := box21998_10_gram27_run0Rows.map Grid.ofRows
private theorem box21998_10_gram27_run0_eq : (box21998_10_gram26_left.bind (run row21998Orientation.signs 32 0x74bab732b490749094607385b2536052409197816581b051852153215021869071906190978094609130b198b0939183908371532153658273827082b832b1323251218081308520)) = box21998_10_gram27_run0 := by decide +kernel

private def box21998_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram27_run0.bind (run row21998Orientation.signs 4 0x74bab732b4907490))).map Grid.toRows)
private def box21998_10_gram27_run32 : Option (Grid 12) := box21998_10_gram27_run32Rows.map Grid.ofRows
private theorem box21998_10_gram27_run32_eq : (box21998_10_gram27_run0.bind (run row21998Orientation.signs 4 0x74bab732b4907490)) = box21998_10_gram27_run32 := by decide +kernel

private theorem box21998_10_gram27_run : box21998_10_gram26_left.bind (run row21998Orientation.signs 36 0x74bab732b490749094607385b2536052409197816581b051852153215021869071906190978094609130b198b0939183908371532153658273827082b832b1323251218081308520) = box21998_10_gram27_run32 :=
  run_from_eq row21998Orientation.signs 32 4 0x74bab732b490749094607385b2536052409197816581b051852153215021869071906190978094609130b198b0939183908371532153658273827082b832b1323251218081308520 box21998_10_gram27_run0_eq (box21998_10_gram27_run32_eq)

def box21998_10_gram27 : Tree 12 := .close 36 0x74bab732b490749094607385b2536052409197816581b051852153215021869071906190978094609130b198b0939183908371532153658273827082b832b1323251218081308520
private theorem box21998_10_gram27_checked : box21998_10_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram27_run (by decide +kernel)

private def box21998_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram26_right.bind (run row21998Orientation.signs 32 0x84717190842074ba42877194847284914091b4907490946074ba4091b49094606072b73240919781b051423171909460b198738571857682b83240919781769071909460b25375324391409197818521532194609130718590832153738271827082852153213280218081308520))).map Grid.toRows)
private def box21998_10_gram28_run0 : Option (Grid 12) := box21998_10_gram28_run0Rows.map Grid.ofRows
private theorem box21998_10_gram28_run0_eq : (box21998_10_gram26_right.bind (run row21998Orientation.signs 32 0x84717190842074ba42877194847284914091b4907490946074ba4091b49094606072b73240919781b051423171909460b198738571857682b83240919781769071909460b25375324391409197818521532194609130718590832153738271827082852153213280218081308520)) = box21998_10_gram28_run0 := by decide +kernel

private def box21998_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram28_run0.bind (run row21998Orientation.signs 23 0x84717190842074ba42877194847284914091b4907490946074ba4091b49094606072b73240919781b05142317190))).map Grid.toRows)
private def box21998_10_gram28_run32 : Option (Grid 12) := box21998_10_gram28_run32Rows.map Grid.ofRows
private theorem box21998_10_gram28_run32_eq : (box21998_10_gram28_run0.bind (run row21998Orientation.signs 23 0x84717190842074ba42877194847284914091b4907490946074ba4091b49094606072b73240919781b05142317190)) = box21998_10_gram28_run32 := by decide +kernel

private theorem box21998_10_gram28_run : box21998_10_gram26_right.bind (run row21998Orientation.signs 55 0x84717190842074ba42877194847284914091b4907490946074ba4091b49094606072b73240919781b051423171909460b198738571857682b83240919781769071909460b25375324391409197818521532194609130718590832153738271827082852153213280218081308520) = box21998_10_gram28_run32 :=
  run_from_eq row21998Orientation.signs 32 23 0x84717190842074ba42877194847284914091b4907490946074ba4091b49094606072b73240919781b051423171909460b198738571857682b83240919781769071909460b25375324391409197818521532194609130718590832153738271827082852153213280218081308520 box21998_10_gram28_run0_eq (box21998_10_gram28_run32_eq)

def box21998_10_gram28 : Tree 12 := .close 55 0x84717190842074ba42877194847284914091b4907490946074ba4091b49094606072b73240919781b051423171909460b198738571857682b83240919781769071909460b25375324391409197818521532194609130718590832153738271827082852153213280218081308520
private theorem box21998_10_gram28_checked : box21998_10_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram28_run (by decide +kernel)

def box21998_10_gram26 : Tree 12 := .split 2 0x40919460 0 8 (174241647293318) box21998_10_gram27 box21998_10_gram28
private theorem box21998_10_gram26_checked : box21998_10_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram26_run box21998_10_gram26_left_eq box21998_10_gram26_right_eq box21998_10_gram27_checked box21998_10_gram28_checked

def box21998_10_gram22 : Tree 12 := .split 5 0x9130b093908391808410 2 8 (93228446018214) box21998_10_gram23 box21998_10_gram26
private theorem box21998_10_gram22_checked : box21998_10_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram22_run box21998_10_gram22_left_eq box21998_10_gram22_right_eq box21998_10_gram23_checked box21998_10_gram26_checked

private def box21998_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram21_right.bind (run row21998Orientation.signs 3 0x913090839180))).map Grid.toRows)
private def box21998_10_gram29_run0 : Option (Grid 12) := box21998_10_gram29_run0Rows.map Grid.ofRows
private theorem box21998_10_gram29_run0_eq : (box21998_10_gram21_right.bind (run row21998Orientation.signs 3 0x913090839180)) = box21998_10_gram29_run0 := by decide +kernel

private theorem box21998_10_gram29_run : box21998_10_gram21_right.bind (run row21998Orientation.signs 3 0x913090839180) = box21998_10_gram29_run0 :=
  box21998_10_gram29_run0_eq

private def box21998_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram29_run0 0 0 2 8 (93228446018214) false).map Grid.toRows)
private def box21998_10_gram29_left : Option (Grid 12) := box21998_10_gram29_leftRows.map Grid.ofRows
private theorem box21998_10_gram29_left_eq : splitChild? row21998Orientation.signs box21998_10_gram29_run0 0 0 2 8 (93228446018214) false = box21998_10_gram29_left := by decide +kernel

private def box21998_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram29_run0 0 0 2 8 (93228446018214) true).map Grid.toRows)
private def box21998_10_gram29_right : Option (Grid 12) := box21998_10_gram29_rightRows.map Grid.ofRows
private theorem box21998_10_gram29_right_eq : splitChild? row21998Orientation.signs box21998_10_gram29_run0 0 0 2 8 (93228446018214) true = box21998_10_gram29_right := by decide +kernel

private def box21998_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram29_left.bind (run row21998Orientation.signs 2 0x71907082))).map Grid.toRows)
private def box21998_10_gram30_run0 : Option (Grid 12) := box21998_10_gram30_run0Rows.map Grid.ofRows
private theorem box21998_10_gram30_run0_eq : (box21998_10_gram29_left.bind (run row21998Orientation.signs 2 0x71907082)) = box21998_10_gram30_run0 := by decide +kernel

private theorem box21998_10_gram30_run : box21998_10_gram29_left.bind (run row21998Orientation.signs 2 0x71907082) = box21998_10_gram30_run0 :=
  box21998_10_gram30_run0_eq

private def box21998_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram30_run0 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box21998_10_gram30_left : Option (Grid 12) := box21998_10_gram30_leftRows.map Grid.ofRows
private theorem box21998_10_gram30_left_eq : splitChild? row21998Orientation.signs box21998_10_gram30_run0 0 0 0 8 (196648334507622) false = box21998_10_gram30_left := by decide +kernel

private def box21998_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram30_run0 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box21998_10_gram30_right : Option (Grid 12) := box21998_10_gram30_rightRows.map Grid.ofRows
private theorem box21998_10_gram30_right_eq : splitChild? row21998Orientation.signs box21998_10_gram30_run0 0 0 0 8 (196648334507622) true = box21998_10_gram30_right := by decide +kernel

private def box21998_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram30_left.bind (run row21998Orientation.signs 32 0x4091946040919460607240919460768260728691409161909460768260728691b051b1987682b83276919781719061909130b0939083b25373827082978132808130))).map Grid.toRows)
private def box21998_10_gram31_run0 : Option (Grid 12) := box21998_10_gram31_run0Rows.map Grid.ofRows
private theorem box21998_10_gram31_run0_eq : (box21998_10_gram30_left.bind (run row21998Orientation.signs 32 0x4091946040919460607240919460768260728691409161909460768260728691b051b1987682b83276919781719061909130b0939083b25373827082978132808130)) = box21998_10_gram31_run0 := by decide +kernel

private def box21998_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram31_run0.bind (run row21998Orientation.signs 1 0x4091))).map Grid.toRows)
private def box21998_10_gram31_run32 : Option (Grid 12) := box21998_10_gram31_run32Rows.map Grid.ofRows
private theorem box21998_10_gram31_run32_eq : (box21998_10_gram31_run0.bind (run row21998Orientation.signs 1 0x4091)) = box21998_10_gram31_run32 := by decide +kernel

private theorem box21998_10_gram31_run : box21998_10_gram30_left.bind (run row21998Orientation.signs 33 0x4091946040919460607240919460768260728691409161909460768260728691b051b1987682b83276919781719061909130b0939083b25373827082978132808130) = box21998_10_gram31_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x4091946040919460607240919460768260728691409161909460768260728691b051b1987682b83276919781719061909130b0939083b25373827082978132808130 box21998_10_gram31_run0_eq (box21998_10_gram31_run32_eq)

private def box21998_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram31_run32 0 0 2 8 (82983825865578) false).map Grid.toRows)
private def box21998_10_gram31_left : Option (Grid 12) := box21998_10_gram31_leftRows.map Grid.ofRows
private theorem box21998_10_gram31_left_eq : splitChild? row21998Orientation.signs box21998_10_gram31_run32 0 0 2 8 (82983825865578) false = box21998_10_gram31_left := by decide +kernel

private def box21998_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram31_run32 0 0 2 8 (82983825865578) true).map Grid.toRows)
private def box21998_10_gram31_right : Option (Grid 12) := box21998_10_gram31_rightRows.map Grid.ofRows
private theorem box21998_10_gram31_right_eq : splitChild? row21998Orientation.signs box21998_10_gram31_run32 0 0 2 8 (82983825865578) true = box21998_10_gram31_right := by decide +kernel

private def box21998_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram31_left.bind (run row21998Orientation.signs 27 0x42b9b4a742874296b7a484917491b4907190946074bab4a784a7b0926072b73274919781719074ba9283768273827082b732b4903280))).map Grid.toRows)
private def box21998_10_gram32_run0 : Option (Grid 12) := box21998_10_gram32_run0Rows.map Grid.ofRows
private theorem box21998_10_gram32_run0_eq : (box21998_10_gram31_left.bind (run row21998Orientation.signs 27 0x42b9b4a742874296b7a484917491b4907190946074bab4a784a7b0926072b73274919781719074ba9283768273827082b732b4903280)) = box21998_10_gram32_run0 := by decide +kernel

private theorem box21998_10_gram32_run : box21998_10_gram31_left.bind (run row21998Orientation.signs 27 0x42b9b4a742874296b7a484917491b4907190946074bab4a784a7b0926072b73274919781719074ba9283768273827082b732b4903280) = box21998_10_gram32_run0 :=
  box21998_10_gram32_run0_eq

def box21998_10_gram32 : Tree 12 := .close 27 0x42b9b4a742874296b7a484917491b4907190946074bab4a784a7b0926072b73274919781719074ba9283768273827082b732b4903280
private theorem box21998_10_gram32_checked : box21998_10_gram32.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram32_run (by decide +kernel)

private def box21998_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram31_right.bind (run row21998Orientation.signs 32 0x80747064768286918491749140918471749071906190946074ba719461746072b7328491749140919781b4907190946074bab253768273827082b73240919781b490719032809460))).map Grid.toRows)
private def box21998_10_gram33_run0 : Option (Grid 12) := box21998_10_gram33_run0Rows.map Grid.ofRows
private theorem box21998_10_gram33_run0_eq : (box21998_10_gram31_right.bind (run row21998Orientation.signs 32 0x80747064768286918491749140918471749071906190946074ba719461746072b7328491749140919781b4907190946074bab253768273827082b73240919781b490719032809460)) = box21998_10_gram33_run0 := by decide +kernel

private def box21998_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram33_run0.bind (run row21998Orientation.signs 4 0x8074706476828691))).map Grid.toRows)
private def box21998_10_gram33_run32 : Option (Grid 12) := box21998_10_gram33_run32Rows.map Grid.ofRows
private theorem box21998_10_gram33_run32_eq : (box21998_10_gram33_run0.bind (run row21998Orientation.signs 4 0x8074706476828691)) = box21998_10_gram33_run32 := by decide +kernel

private theorem box21998_10_gram33_run : box21998_10_gram31_right.bind (run row21998Orientation.signs 36 0x80747064768286918491749140918471749071906190946074ba719461746072b7328491749140919781b4907190946074bab253768273827082b73240919781b490719032809460) = box21998_10_gram33_run32 :=
  run_from_eq row21998Orientation.signs 32 4 0x80747064768286918491749140918471749071906190946074ba719461746072b7328491749140919781b4907190946074bab253768273827082b73240919781b490719032809460 box21998_10_gram33_run0_eq (box21998_10_gram33_run32_eq)

def box21998_10_gram33 : Tree 12 := .close 36 0x80747064768286918491749140918471749071906190946074ba719461746072b7328491749140919781b4907190946074bab253768273827082b73240919781b490719032809460
private theorem box21998_10_gram33_checked : box21998_10_gram33.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram33_run (by decide +kernel)

def box21998_10_gram31 : Tree 12 := .split 33 0x4091946040919460607240919460768260728691409161909460768260728691b051b1987682b83276919781719061909130b0939083b25373827082978132808130 2 8 (82983825865578) box21998_10_gram32 box21998_10_gram33
private theorem box21998_10_gram31_checked : box21998_10_gram31.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram31_run box21998_10_gram31_left_eq box21998_10_gram31_right_eq box21998_10_gram32_checked box21998_10_gram33_checked

private def box21998_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram30_right.bind (run row21998Orientation.signs 32 0x9741946074ba71826072b732703240919781b490719094602130b253b0927682738260727032869140919781537171906190946032109283b253738271826072409194602130321076826072869176919781719061909130213032102183908376827082978182308130))).map Grid.toRows)
private def box21998_10_gram34_run0 : Option (Grid 12) := box21998_10_gram34_run0Rows.map Grid.ofRows
private theorem box21998_10_gram34_run0_eq : (box21998_10_gram30_right.bind (run row21998Orientation.signs 32 0x9741946074ba71826072b732703240919781b490719094602130b253b0927682738260727032869140919781537171906190946032109283b253738271826072409194602130321076826072869176919781719061909130213032102183908376827082978182308130)) = box21998_10_gram34_run0 := by decide +kernel

private def box21998_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram34_run0.bind (run row21998Orientation.signs 21 0x9741946074ba71826072b732703240919781b490719094602130b253b092768273826072703286914091))).map Grid.toRows)
private def box21998_10_gram34_run32 : Option (Grid 12) := box21998_10_gram34_run32Rows.map Grid.ofRows
private theorem box21998_10_gram34_run32_eq : (box21998_10_gram34_run0.bind (run row21998Orientation.signs 21 0x9741946074ba71826072b732703240919781b490719094602130b253b092768273826072703286914091)) = box21998_10_gram34_run32 := by decide +kernel

private theorem box21998_10_gram34_run : box21998_10_gram30_right.bind (run row21998Orientation.signs 53 0x9741946074ba71826072b732703240919781b490719094602130b253b0927682738260727032869140919781537171906190946032109283b253738271826072409194602130321076826072869176919781719061909130213032102183908376827082978182308130) = box21998_10_gram34_run32 :=
  run_from_eq row21998Orientation.signs 32 21 0x9741946074ba71826072b732703240919781b490719094602130b253b0927682738260727032869140919781537171906190946032109283b253738271826072409194602130321076826072869176919781719061909130213032102183908376827082978182308130 box21998_10_gram34_run0_eq (box21998_10_gram34_run32_eq)

def box21998_10_gram34 : Tree 12 := .close 53 0x9741946074ba71826072b732703240919781b490719094602130b253b0927682738260727032869140919781537171906190946032109283b253738271826072409194602130321076826072869176919781719061909130213032102183908376827082978182308130
private theorem box21998_10_gram34_checked : box21998_10_gram34.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram34_run (by decide +kernel)

def box21998_10_gram30 : Tree 12 := .split 2 0x71907082 0 8 (196648334507622) box21998_10_gram31 box21998_10_gram34
private theorem box21998_10_gram30_checked : box21998_10_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram30_run box21998_10_gram30_left_eq box21998_10_gram30_right_eq box21998_10_gram31_checked box21998_10_gram34_checked

private theorem box21998_10_gram35_run : box21998_10_gram29_right.bind (run row21998Orientation.signs 0 0x0) = box21998_10_gram29_right :=
  run_from_zero row21998Orientation.signs 0 box21998_10_gram29_right

private def box21998_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram29_right 0 0 0 8 (196648334507622) false).map Grid.toRows)
private def box21998_10_gram35_left : Option (Grid 12) := box21998_10_gram35_leftRows.map Grid.ofRows
private theorem box21998_10_gram35_left_eq : splitChild? row21998Orientation.signs box21998_10_gram29_right 0 0 0 8 (196648334507622) false = box21998_10_gram35_left := by decide +kernel

private def box21998_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram29_right 0 0 0 8 (196648334507622) true).map Grid.toRows)
private def box21998_10_gram35_right : Option (Grid 12) := box21998_10_gram35_rightRows.map Grid.ofRows
private theorem box21998_10_gram35_right_eq : splitChild? row21998Orientation.signs box21998_10_gram29_right 0 0 0 8 (196648334507622) true = box21998_10_gram35_right := by decide +kernel

private def box21998_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram35_left.bind (run row21998Orientation.signs 13 0x7691978171909781719086919781719061909130908370828130))).map Grid.toRows)
private def box21998_10_gram36_run0 : Option (Grid 12) := box21998_10_gram36_run0Rows.map Grid.ofRows
private theorem box21998_10_gram36_run0_eq : (box21998_10_gram35_left.bind (run row21998Orientation.signs 13 0x7691978171909781719086919781719061909130908370828130)) = box21998_10_gram36_run0 := by decide +kernel

private theorem box21998_10_gram36_run : box21998_10_gram35_left.bind (run row21998Orientation.signs 13 0x7691978171909781719086919781719061909130908370828130) = box21998_10_gram36_run0 :=
  box21998_10_gram36_run0_eq

private def box21998_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram36_run0 0 0 2 8 (103473066170850) false).map Grid.toRows)
private def box21998_10_gram36_left : Option (Grid 12) := box21998_10_gram36_leftRows.map Grid.ofRows
private theorem box21998_10_gram36_left_eq : splitChild? row21998Orientation.signs box21998_10_gram36_run0 0 0 2 8 (103473066170850) false = box21998_10_gram36_left := by decide +kernel

private def box21998_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram36_run0 0 0 2 8 (103473066170850) true).map Grid.toRows)
private def box21998_10_gram36_right : Option (Grid 12) := box21998_10_gram36_rightRows.map Grid.ofRows
private theorem box21998_10_gram36_right_eq : splitChild? row21998Orientation.signs box21998_10_gram36_run0 0 0 2 8 (103473066170850) true = box21998_10_gram36_right := by decide +kernel

private def box21998_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram36_left.bind (run row21998Orientation.signs 22 0x74bab73274919781b49071909460b2536072409197815371b05171909460b1987682738270826082b8323280))).map Grid.toRows)
private def box21998_10_gram37_run0 : Option (Grid 12) := box21998_10_gram37_run0Rows.map Grid.ofRows
private theorem box21998_10_gram37_run0_eq : (box21998_10_gram36_left.bind (run row21998Orientation.signs 22 0x74bab73274919781b49071909460b2536072409197815371b05171909460b1987682738270826082b8323280)) = box21998_10_gram37_run0 := by decide +kernel

private theorem box21998_10_gram37_run : box21998_10_gram36_left.bind (run row21998Orientation.signs 22 0x74bab73274919781b49071909460b2536072409197815371b05171909460b1987682738270826082b8323280) = box21998_10_gram37_run0 :=
  box21998_10_gram37_run0_eq

def box21998_10_gram37 : Tree 12 := .close 22 0x74bab73274919781b49071909460b2536072409197815371b05171909460b1987682738270826082b8323280
private theorem box21998_10_gram37_checked : box21998_10_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram37_run (by decide +kernel)

private def box21998_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram36_right.bind (run row21998Orientation.signs 18 0x74bab732b49074909460b25340919781b05171909460b1986072b8327682738270823280))).map Grid.toRows)
private def box21998_10_gram38_run0 : Option (Grid 12) := box21998_10_gram38_run0Rows.map Grid.ofRows
private theorem box21998_10_gram38_run0_eq : (box21998_10_gram36_right.bind (run row21998Orientation.signs 18 0x74bab732b49074909460b25340919781b05171909460b1986072b8327682738270823280)) = box21998_10_gram38_run0 := by decide +kernel

private theorem box21998_10_gram38_run : box21998_10_gram36_right.bind (run row21998Orientation.signs 18 0x74bab732b49074909460b25340919781b05171909460b1986072b8327682738270823280) = box21998_10_gram38_run0 :=
  box21998_10_gram38_run0_eq

def box21998_10_gram38 : Tree 12 := .close 18 0x74bab732b49074909460b25340919781b05171909460b1986072b8327682738270823280
private theorem box21998_10_gram38_checked : box21998_10_gram38.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram38_run (by decide +kernel)

def box21998_10_gram36 : Tree 12 := .split 13 0x7691978171909781719086919781719061909130908370828130 2 8 (103473066170850) box21998_10_gram37 box21998_10_gram38
private theorem box21998_10_gram36_checked : box21998_10_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram36_run box21998_10_gram36_left_eq box21998_10_gram36_right_eq box21998_10_gram37_checked box21998_10_gram38_checked

private def box21998_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram35_right.bind (run row21998Orientation.signs 23 0x6072409194607682869140916190946060727682769197817190869197817190619091309083b253708232808130))).map Grid.toRows)
private def box21998_10_gram39_run0 : Option (Grid 12) := box21998_10_gram39_run0Rows.map Grid.ofRows
private theorem box21998_10_gram39_run0_eq : (box21998_10_gram35_right.bind (run row21998Orientation.signs 23 0x6072409194607682869140916190946060727682769197817190869197817190619091309083b253708232808130)) = box21998_10_gram39_run0 := by decide +kernel

private theorem box21998_10_gram39_run : box21998_10_gram35_right.bind (run row21998Orientation.signs 23 0x6072409194607682869140916190946060727682769197817190869197817190619091309083b253708232808130) = box21998_10_gram39_run0 :=
  box21998_10_gram39_run0_eq

private def box21998_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram39_run0 0 0 2 8 (103473066170850) false).map Grid.toRows)
private def box21998_10_gram39_left : Option (Grid 12) := box21998_10_gram39_leftRows.map Grid.ofRows
private theorem box21998_10_gram39_left_eq : splitChild? row21998Orientation.signs box21998_10_gram39_run0 0 0 2 8 (103473066170850) false = box21998_10_gram39_left := by decide +kernel

private def box21998_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram39_run0 0 0 2 8 (103473066170850) true).map Grid.toRows)
private def box21998_10_gram39_right : Option (Grid 12) := box21998_10_gram39_rightRows.map Grid.ofRows
private theorem box21998_10_gram39_right_eq : splitChild? row21998Orientation.signs box21998_10_gram39_run0 0 0 2 8 (103473066170850) true = box21998_10_gram39_right := by decide +kernel

private def box21998_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram39_left.bind (run row21998Orientation.signs 24 0x764074ba76828691749140919781b4907190619094606072b7324091b0519460b198768273827082b832409132809460))).map Grid.toRows)
private def box21998_10_gram40_run0 : Option (Grid 12) := box21998_10_gram40_run0Rows.map Grid.ofRows
private theorem box21998_10_gram40_run0_eq : (box21998_10_gram39_left.bind (run row21998Orientation.signs 24 0x764074ba76828691749140919781b4907190619094606072b7324091b0519460b198768273827082b832409132809460)) = box21998_10_gram40_run0 := by decide +kernel

private theorem box21998_10_gram40_run : box21998_10_gram39_left.bind (run row21998Orientation.signs 24 0x764074ba76828691749140919781b4907190619094606072b7324091b0519460b198768273827082b832409132809460) = box21998_10_gram40_run0 :=
  box21998_10_gram40_run0_eq

def box21998_10_gram40 : Tree 12 := .close 24 0x764074ba76828691749140919781b4907190619094606072b7324091b0519460b198768273827082b832409132809460
private theorem box21998_10_gram40_checked : box21998_10_gram40.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram40_run (by decide +kernel)

private def box21998_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram39_right.bind (run row21998Orientation.signs 14 0x764074ba4091b490749094606072b732b051b198768273827082b832))).map Grid.toRows)
private def box21998_10_gram41_run0 : Option (Grid 12) := box21998_10_gram41_run0Rows.map Grid.ofRows
private theorem box21998_10_gram41_run0_eq : (box21998_10_gram39_right.bind (run row21998Orientation.signs 14 0x764074ba4091b490749094606072b732b051b198768273827082b832)) = box21998_10_gram41_run0 := by decide +kernel

private theorem box21998_10_gram41_run : box21998_10_gram39_right.bind (run row21998Orientation.signs 14 0x764074ba4091b490749094606072b732b051b198768273827082b832) = box21998_10_gram41_run0 :=
  box21998_10_gram41_run0_eq

def box21998_10_gram41 : Tree 12 := .close 14 0x764074ba4091b490749094606072b732b051b198768273827082b832
private theorem box21998_10_gram41_checked : box21998_10_gram41.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram41_run (by decide +kernel)

def box21998_10_gram39 : Tree 12 := .split 23 0x6072409194607682869140916190946060727682769197817190869197817190619091309083b253708232808130 2 8 (103473066170850) box21998_10_gram40 box21998_10_gram41
private theorem box21998_10_gram39_checked : box21998_10_gram39.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram39_run box21998_10_gram39_left_eq box21998_10_gram39_right_eq box21998_10_gram40_checked box21998_10_gram41_checked

def box21998_10_gram35 : Tree 12 := .split 0 0x0 0 8 (196648334507622) box21998_10_gram36 box21998_10_gram39
private theorem box21998_10_gram35_checked : box21998_10_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram35_run box21998_10_gram35_left_eq box21998_10_gram35_right_eq box21998_10_gram36_checked box21998_10_gram39_checked

def box21998_10_gram29 : Tree 12 := .split 3 0x913090839180 2 8 (93228446018214) box21998_10_gram30 box21998_10_gram35
private theorem box21998_10_gram29_checked : box21998_10_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram29_run box21998_10_gram29_left_eq box21998_10_gram29_right_eq box21998_10_gram30_checked box21998_10_gram35_checked

def box21998_10_gram21 : Tree 12 := .split 2 0x97837382 0 8 (185444990900470) box21998_10_gram22 box21998_10_gram29
private theorem box21998_10_gram21_checked : box21998_10_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram21_run box21998_10_gram21_left_eq box21998_10_gram21_right_eq box21998_10_gram22_checked box21998_10_gram29_checked

def box21998_10_gram13 : Tree 12 := .split 2 0x71208230 2 8 (72739205712942) box21998_10_gram14 box21998_10_gram21
theorem box21998_10_gram13_checked : box21998_10_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_10_gram13_run box21998_10_gram13_left_eq box21998_10_gram13_right_eq box21998_10_gram14_checked box21998_10_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
