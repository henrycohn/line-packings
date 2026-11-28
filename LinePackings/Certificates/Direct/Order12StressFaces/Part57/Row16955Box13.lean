module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box16955_13_start : Option (Grid 12) := box16955_13_startRows.map Grid.ofRows
private theorem box16955_13_start_eq : (some (angleStart row16955Pattern row16955Cuts (208959985835573, 209329421742506))) = box16955_13_start := by decide +kernel

private def box16955_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_start.bind (run row16955Orientation.signs 6 0x402121406542a04250424021))).map Grid.toRows)
private def box16955_13_gram0_run0 : Option (Grid 12) := box16955_13_gram0_run0Rows.map Grid.ofRows
private theorem box16955_13_gram0_run0_eq : (box16955_13_start.bind (run row16955Orientation.signs 6 0x402121406542a04250424021)) = box16955_13_gram0_run0 := by decide +kernel

private theorem box16955_13_gram0_run : box16955_13_start.bind (run row16955Orientation.signs 6 0x402121406542a04250424021) = box16955_13_gram0_run0 :=
  box16955_13_gram0_run0_eq

private def box16955_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram0_run0 0 0 0 4 (70628218400458) false).map Grid.toRows)
private def box16955_13_gram0_left : Option (Grid 12) := box16955_13_gram0_leftRows.map Grid.ofRows
private theorem box16955_13_gram0_left_eq : splitChild? row16955Orientation.signs box16955_13_gram0_run0 0 0 0 4 (70628218400458) false = box16955_13_gram0_left := by decide +kernel

private def box16955_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram0_run0 0 0 0 4 (70628218400458) true).map Grid.toRows)
private def box16955_13_gram0_right : Option (Grid 12) := box16955_13_gram0_rightRows.map Grid.ofRows
private theorem box16955_13_gram0_right_eq : splitChild? row16955Orientation.signs box16955_13_gram0_run0 0 0 0 4 (70628218400458) true = box16955_13_gram0_right := by decide +kernel

private def box16955_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram0_left.bind (run row16955Orientation.signs 1 0x7064))).map Grid.toRows)
private def box16955_13_gram1_run0 : Option (Grid 12) := box16955_13_gram1_run0Rows.map Grid.ofRows
private theorem box16955_13_gram1_run0_eq : (box16955_13_gram0_left.bind (run row16955Orientation.signs 1 0x7064)) = box16955_13_gram1_run0 := by decide +kernel

private theorem box16955_13_gram1_run : box16955_13_gram0_left.bind (run row16955Orientation.signs 1 0x7064) = box16955_13_gram1_run0 :=
  box16955_13_gram1_run0_eq

private def box16955_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram1_run0 0 0 0 4 (49703290329584) false).map Grid.toRows)
private def box16955_13_gram1_left : Option (Grid 12) := box16955_13_gram1_leftRows.map Grid.ofRows
private theorem box16955_13_gram1_left_eq : splitChild? row16955Orientation.signs box16955_13_gram1_run0 0 0 0 4 (49703290329584) false = box16955_13_gram1_left := by decide +kernel

private def box16955_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram1_run0 0 0 0 4 (49703290329584) true).map Grid.toRows)
private def box16955_13_gram1_right : Option (Grid 12) := box16955_13_gram1_rightRows.map Grid.ofRows
private theorem box16955_13_gram1_right_eq : splitChild? row16955Orientation.signs box16955_13_gram1_run0 0 0 0 4 (49703290329584) true = box16955_13_gram1_right := by decide +kernel

private def box16955_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram1_left.bind (run row16955Orientation.signs 7 0xb5a6807165909460b09660727042))).map Grid.toRows)
private def box16955_13_gram2_run0 : Option (Grid 12) := box16955_13_gram2_run0Rows.map Grid.ofRows
private theorem box16955_13_gram2_run0_eq : (box16955_13_gram1_left.bind (run row16955Orientation.signs 7 0xb5a6807165909460b09660727042)) = box16955_13_gram2_run0 := by decide +kernel

private theorem box16955_13_gram2_run : box16955_13_gram1_left.bind (run row16955Orientation.signs 7 0xb5a6807165909460b09660727042) = box16955_13_gram2_run0 :=
  box16955_13_gram2_run0_eq

private def box16955_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram2_run0 0 0 0 4 (39240826294147) false).map Grid.toRows)
private def box16955_13_gram2_left : Option (Grid 12) := box16955_13_gram2_leftRows.map Grid.ofRows
private theorem box16955_13_gram2_left_eq : splitChild? row16955Orientation.signs box16955_13_gram2_run0 0 0 0 4 (39240826294147) false = box16955_13_gram2_left := by decide +kernel

private def box16955_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram2_run0 0 0 0 4 (39240826294147) true).map Grid.toRows)
private def box16955_13_gram2_right : Option (Grid 12) := box16955_13_gram2_rightRows.map Grid.ofRows
private theorem box16955_13_gram2_right_eq : splitChild? row16955Orientation.signs box16955_13_gram2_run0 0 0 0 4 (39240826294147) true = box16955_13_gram2_right := by decide +kernel

private def box16955_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram2_left.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b49094609260b2959043b042b490b290b560b460b086b2957164b0839460926092406140b0a65096b386904380726072614270428271a04194606340614021404310))).map Grid.toRows)
private def box16955_13_gram3_run0 : Option (Grid 12) := box16955_13_gram3_run0Rows.map Grid.ofRows
private theorem box16955_13_gram3_run0_eq : (box16955_13_gram2_left.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b49094609260b2959043b042b490b290b560b460b086b2957164b0839460926092406140b0a65096b386904380726072614270428271a04194606340614021404310)) = box16955_13_gram3_run0 := by decide +kernel

private def box16955_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram3_run0.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b490))).map Grid.toRows)
private def box16955_13_gram3_run32 : Option (Grid 12) := box16955_13_gram3_run32Rows.map Grid.ofRows
private theorem box16955_13_gram3_run32_eq : (box16955_13_gram3_run0.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b490)) = box16955_13_gram3_run32 := by decide +kernel

private def box16955_13_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram3_run32.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690))).map Grid.toRows)
private def box16955_13_gram3_run64 : Option (Grid 12) := box16955_13_gram3_run64Rows.map Grid.ofRows
private theorem box16955_13_gram3_run64_eq : (box16955_13_gram3_run32.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690)) = box16955_13_gram3_run64 := by decide +kernel

private def box16955_13_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram3_run64.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542))).map Grid.toRows)
private def box16955_13_gram3_run96 : Option (Grid 12) := box16955_13_gram3_run96Rows.map Grid.ofRows
private theorem box16955_13_gram3_run96_eq : (box16955_13_gram3_run64.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542)) = box16955_13_gram3_run96 := by decide +kernel

private def box16955_13_gram3_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram3_run96.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a25492548072))).map Grid.toRows)
private def box16955_13_gram3_run128 : Option (Grid 12) := box16955_13_gram3_run128Rows.map Grid.ofRows
private theorem box16955_13_gram3_run128_eq : (box16955_13_gram3_run96.bind (run row16955Orientation.signs 32 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a25492548072)) = box16955_13_gram3_run128 := by decide +kernel

private def box16955_13_gram3_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram3_run128.bind (run row16955Orientation.signs 5 0x54bab187b08782b6a0b6))).map Grid.toRows)
private def box16955_13_gram3_run160 : Option (Grid 12) := box16955_13_gram3_run160Rows.map Grid.ofRows
private theorem box16955_13_gram3_run160_eq : (box16955_13_gram3_run128.bind (run row16955Orientation.signs 5 0x54bab187b08782b6a0b6)) = box16955_13_gram3_run160 := by decide +kernel

private theorem box16955_13_gram3_run : box16955_13_gram2_left.bind (run row16955Orientation.signs 165 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b49094609260b2959043b042b490b290b560b460b086b2957164b0839460926092406140b0a65096b386904380726072614270428271a04194606340614021404310) = box16955_13_gram3_run160 :=
  run_from_eq row16955Orientation.signs 32 133 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b49094609260b2959043b042b490b290b560b460b086b2957164b0839460926092406140b0a65096b386904380726072614270428271a04194606340614021404310 box16955_13_gram3_run0_eq (run_from_eq row16955Orientation.signs 32 101 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b490 box16955_13_gram3_run32_eq (run_from_eq row16955Orientation.signs 32 69 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690 box16955_13_gram3_run64_eq (run_from_eq row16955Orientation.signs 32 37 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542 box16955_13_gram3_run96_eq (run_from_eq row16955Orientation.signs 32 5 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a25492548072 box16955_13_gram3_run128_eq (box16955_13_gram3_run160_eq)))))

private def box16955_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram3_run160 0 0 0 4 (34009594276428) false).map Grid.toRows)
private def box16955_13_gram3_left : Option (Grid 12) := box16955_13_gram3_leftRows.map Grid.ofRows
private theorem box16955_13_gram3_left_eq : splitChild? row16955Orientation.signs box16955_13_gram3_run160 0 0 0 4 (34009594276428) false = box16955_13_gram3_left := by decide +kernel

private def box16955_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram3_run160 0 0 0 4 (34009594276428) true).map Grid.toRows)
private def box16955_13_gram3_right : Option (Grid 12) := box16955_13_gram3_rightRows.map Grid.ofRows
private theorem box16955_13_gram3_right_eq : splitChild? row16955Orientation.signs box16955_13_gram3_run160 0 0 0 4 (34009594276428) true = box16955_13_gram3_right := by decide +kernel

private def box16955_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram3_left.bind (run row16955Orientation.signs 23 0xb065b5a4b083b4a2b38260726542b342704250428271b3216590b490b4609460b240a24032407140214054204310))).map Grid.toRows)
private def box16955_13_gram4_run0 : Option (Grid 12) := box16955_13_gram4_run0Rows.map Grid.ofRows
private theorem box16955_13_gram4_run0_eq : (box16955_13_gram3_left.bind (run row16955Orientation.signs 23 0xb065b5a4b083b4a2b38260726542b342704250428271b3216590b490b4609460b240a24032407140214054204310)) = box16955_13_gram4_run0 := by decide +kernel

private theorem box16955_13_gram4_run : box16955_13_gram3_left.bind (run row16955Orientation.signs 23 0xb065b5a4b083b4a2b38260726542b342704250428271b3216590b490b4609460b240a24032407140214054204310) = box16955_13_gram4_run0 :=
  box16955_13_gram4_run0_eq

def box16955_13_gram4 : Tree 12 := .close 23 0xb065b5a4b083b4a2b38260726542b342704250428271b3216590b490b4609460b240a24032407140214054204310
private theorem box16955_13_gram4_checked : box16955_13_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box16955_13_gram4_run (by decide +kernel)

private def box16955_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram3_right.bind (run row16955Orientation.signs 8 0xb182b172b7818271b160714061402140))).map Grid.toRows)
private def box16955_13_gram5_run0 : Option (Grid 12) := box16955_13_gram5_run0Rows.map Grid.ofRows
private theorem box16955_13_gram5_run0_eq : (box16955_13_gram3_right.bind (run row16955Orientation.signs 8 0xb182b172b7818271b160714061402140)) = box16955_13_gram5_run0 := by decide +kernel

private theorem box16955_13_gram5_run : box16955_13_gram3_right.bind (run row16955Orientation.signs 8 0xb182b172b7818271b160714061402140) = box16955_13_gram5_run0 :=
  box16955_13_gram5_run0_eq

def box16955_13_gram5 : Tree 12 := .close 8 0xb182b172b7818271b160714061402140
private theorem box16955_13_gram5_checked : box16955_13_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box16955_13_gram5_run (by decide +kernel)

def box16955_13_gram3 : Tree 12 := .split 165 0x54bab187b08782b6a0b65096b086b795b295b0959475a25492549054b4a2976275626542a0425042b781b690b5906590b490b260a640b240a24054baa0b6b086b095b1a4a254925480725042b690b590b490b460a64054bab18782b65096b086b795b295b09592548072756265425042b690b490b560b240a14054ba50b982b6a0b6b086b29580726542b042a0425042b690b490b560b46054ba82b6b086b295a25490438072b5626542b0425042b690b4909760b4609460b24054ba82b6b086b29590438072b042b690b490b560b46094609260b24082b6b086b295b5946542b0425042b690b490b460b24054bab295b5949043b042b490b46094609260b295b5949043b142b042b49094609260b2959043b042b490b290b560b460b086b2957164b0839460926092406140b0a65096b386904380726072614270428271a04194606340614021404310 0 4 (34009594276428) box16955_13_gram4 box16955_13_gram5
private theorem box16955_13_gram3_checked : box16955_13_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box16955_13_gram3_run box16955_13_gram3_left_eq box16955_13_gram3_right_eq box16955_13_gram4_checked box16955_13_gram5_checked

private def box16955_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram2_right.bind (run row16955Orientation.signs 32 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871b4909760946092606340914061405096b2957164b0838073b5639243914390436172607265427342634270425432827194606340924032407140614021404310))).map Grid.toRows)
private def box16955_13_gram6_run0 : Option (Grid 12) := box16955_13_gram6_run0Rows.map Grid.ofRows
private theorem box16955_13_gram6_run0_eq : (box16955_13_gram2_right.bind (run row16955Orientation.signs 32 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871b4909760946092606340914061405096b2957164b0838073b5639243914390436172607265427342634270425432827194606340924032407140614021404310)) = box16955_13_gram6_run0 := by decide +kernel

private def box16955_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram6_run0.bind (run row16955Orientation.signs 32 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871))).map Grid.toRows)
private def box16955_13_gram6_run32 : Option (Grid 12) := box16955_13_gram6_run32Rows.map Grid.ofRows
private theorem box16955_13_gram6_run32_eq : (box16955_13_gram6_run0.bind (run row16955Orientation.signs 32 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871)) = box16955_13_gram6_run32 := by decide +kernel

private def box16955_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram6_run32.bind (run row16955Orientation.signs 6 0x804384b243b2b38284728072))).map Grid.toRows)
private def box16955_13_gram6_run64 : Option (Grid 12) := box16955_13_gram6_run64Rows.map Grid.ofRows
private theorem box16955_13_gram6_run64_eq : (box16955_13_gram6_run32.bind (run row16955Orientation.signs 6 0x804384b243b2b38284728072)) = box16955_13_gram6_run64 := by decide +kernel

private theorem box16955_13_gram6_run : box16955_13_gram2_right.bind (run row16955Orientation.signs 70 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871b4909760946092606340914061405096b2957164b0838073b5639243914390436172607265427342634270425432827194606340924032407140614021404310) = box16955_13_gram6_run64 :=
  run_from_eq row16955Orientation.signs 32 38 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871b4909760946092606340914061405096b2957164b0838073b5639243914390436172607265427342634270425432827194606340924032407140614021404310 box16955_13_gram6_run0_eq (run_from_eq row16955Orientation.signs 32 6 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871 box16955_13_gram6_run32_eq (box16955_13_gram6_run64_eq))

def box16955_13_gram6 : Tree 12 := .close 70 0x804384b243b2b38284728072b49032b8b38782b6b795b295b583b283856275626542b342b0428271b790b4909760924085b95497b086b295b06598747164b283b083b5639043b34284329871b4909760946092606340914061405096b2957164b0838073b5639243914390436172607265427342634270425432827194606340924032407140614021404310
private theorem box16955_13_gram6_checked : box16955_13_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_13_gram6_run (by decide +kernel)

def box16955_13_gram2 : Tree 12 := .split 7 0xb5a6807165909460b09660727042 0 4 (39240826294147) box16955_13_gram3 box16955_13_gram6
private theorem box16955_13_gram2_checked : box16955_13_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_13_gram2_run box16955_13_gram2_left_eq box16955_13_gram2_right_eq box16955_13_gram3_checked box16955_13_gram6_checked

private def box16955_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram1_right.bind (run row16955Orientation.signs 26 0xb283b2957164b493b563904361428271659094609260b397b0965096925491436172607273426342704250429460324021404310))).map Grid.toRows)
private def box16955_13_gram7_run0 : Option (Grid 12) := box16955_13_gram7_run0Rows.map Grid.ofRows
private theorem box16955_13_gram7_run0_eq : (box16955_13_gram1_right.bind (run row16955Orientation.signs 26 0xb283b2957164b493b563904361428271659094609260b397b0965096925491436172607273426342704250429460324021404310)) = box16955_13_gram7_run0 := by decide +kernel

private theorem box16955_13_gram7_run : box16955_13_gram1_right.bind (run row16955Orientation.signs 26 0xb283b2957164b493b563904361428271659094609260b397b0965096925491436172607273426342704250429460324021404310) = box16955_13_gram7_run0 :=
  box16955_13_gram7_run0_eq

private def box16955_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram7_run0 0 0 0 4 (60165754365021) false).map Grid.toRows)
private def box16955_13_gram7_left : Option (Grid 12) := box16955_13_gram7_leftRows.map Grid.ofRows
private theorem box16955_13_gram7_left_eq : splitChild? row16955Orientation.signs box16955_13_gram7_run0 0 0 0 4 (60165754365021) false = box16955_13_gram7_left := by decide +kernel

private def box16955_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram7_run0 0 0 0 4 (60165754365021) true).map Grid.toRows)
private def box16955_13_gram7_right : Option (Grid 12) := box16955_13_gram7_rightRows.map Grid.ofRows
private theorem box16955_13_gram7_right_eq : splitChild? row16955Orientation.signs box16955_13_gram7_run0 0 0 0 4 (60165754365021) true = box16955_13_gram7_right := by decide +kernel

private def box16955_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram7_left.bind (run row16955Orientation.signs 27 0x32b8b397b795b29592437562654282719760b560946092605497b086b083807390436072734270428132827197609460324021404310))).map Grid.toRows)
private def box16955_13_gram8_run0 : Option (Grid 12) := box16955_13_gram8_run0Rows.map Grid.ofRows
private theorem box16955_13_gram8_run0_eq : (box16955_13_gram7_left.bind (run row16955Orientation.signs 27 0x32b8b397b795b29592437562654282719760b560946092605497b086b083807390436072734270428132827197609460324021404310)) = box16955_13_gram8_run0 := by decide +kernel

private theorem box16955_13_gram8_run : box16955_13_gram7_left.bind (run row16955Orientation.signs 27 0x32b8b397b795b29592437562654282719760b560946092605497b086b083807390436072734270428132827197609460324021404310) = box16955_13_gram8_run0 :=
  box16955_13_gram8_run0_eq

def box16955_13_gram8 : Tree 12 := .close 27 0x32b8b397b795b29592437562654282719760b560946092605497b086b083807390436072734270428132827197609460324021404310
private theorem box16955_13_gram8_checked : box16955_13_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box16955_13_gram8_run (by decide +kernel)

private def box16955_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram7_right.bind (run row16955Orientation.signs 30 0xb182b142b13281328271b240b420b086b295b0657164b493b283b0838073b5639243b342734263426142704281328271923194603240914021404310))).map Grid.toRows)
private def box16955_13_gram9_run0 : Option (Grid 12) := box16955_13_gram9_run0Rows.map Grid.ofRows
private theorem box16955_13_gram9_run0_eq : (box16955_13_gram7_right.bind (run row16955Orientation.signs 30 0xb182b142b13281328271b240b420b086b295b0657164b493b283b0838073b5639243b342734263426142704281328271923194603240914021404310)) = box16955_13_gram9_run0 := by decide +kernel

private theorem box16955_13_gram9_run : box16955_13_gram7_right.bind (run row16955Orientation.signs 30 0xb182b142b13281328271b240b420b086b295b0657164b493b283b0838073b5639243b342734263426142704281328271923194603240914021404310) = box16955_13_gram9_run0 :=
  box16955_13_gram9_run0_eq

def box16955_13_gram9 : Tree 12 := .close 30 0xb182b142b13281328271b240b420b086b295b0657164b493b283b0838073b5639243b342734263426142704281328271923194603240914021404310
private theorem box16955_13_gram9_checked : box16955_13_gram9.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box16955_13_gram9_run (by decide +kernel)

def box16955_13_gram7 : Tree 12 := .split 26 0xb283b2957164b493b563904361428271659094609260b397b0965096925491436172607273426342704250429460324021404310 0 4 (60165754365021) box16955_13_gram8 box16955_13_gram9
private theorem box16955_13_gram7_checked : box16955_13_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box16955_13_gram7_run box16955_13_gram7_left_eq box16955_13_gram7_right_eq box16955_13_gram8_checked box16955_13_gram9_checked

def box16955_13_gram1 : Tree 12 := .split 1 0x7064 0 4 (49703290329584) box16955_13_gram2 box16955_13_gram7
private theorem box16955_13_gram1_checked : box16955_13_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_13_gram1_run box16955_13_gram1_left_eq box16955_13_gram1_right_eq box16955_13_gram2_checked box16955_13_gram7_checked

private def box16955_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram0_right.bind (run row16955Orientation.signs 29 0xb397b79573647164b56397606340b3656072756261427042402165906340214043107064b5639453914361726042504240219460634021404310))).map Grid.toRows)
private def box16955_13_gram10_run0 : Option (Grid 12) := box16955_13_gram10_run0Rows.map Grid.ofRows
private theorem box16955_13_gram10_run0_eq : (box16955_13_gram0_right.bind (run row16955Orientation.signs 29 0xb397b79573647164b56397606340b3656072756261427042402165906340214043107064b5639453914361726042504240219460634021404310)) = box16955_13_gram10_run0 := by decide +kernel

private theorem box16955_13_gram10_run : box16955_13_gram0_right.bind (run row16955Orientation.signs 29 0xb397b79573647164b56397606340b3656072756261427042402165906340214043107064b5639453914361726042504240219460634021404310) = box16955_13_gram10_run0 :=
  box16955_13_gram10_run0_eq

private def box16955_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram10_run0 0 0 0 4 (85195556557629) false).map Grid.toRows)
private def box16955_13_gram10_left : Option (Grid 12) := box16955_13_gram10_leftRows.map Grid.ofRows
private theorem box16955_13_gram10_left_eq : splitChild? row16955Orientation.signs box16955_13_gram10_run0 0 0 0 4 (85195556557629) false = box16955_13_gram10_left := by decide +kernel

private def box16955_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_13_gram10_run0 0 0 0 4 (85195556557629) true).map Grid.toRows)
private def box16955_13_gram10_right : Option (Grid 12) := box16955_13_gram10_rightRows.map Grid.ofRows
private theorem box16955_13_gram10_right_eq : splitChild? row16955Orientation.signs box16955_13_gram10_run0 0 0 0 4 (85195556557629) true = box16955_13_gram10_right := by decide +kernel

private def box16955_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram10_left.bind (run row16955Orientation.signs 17 0x32b8b39782b6b386b795b2959254b283b56373428271923163403240914021404310))).map Grid.toRows)
private def box16955_13_gram11_run0 : Option (Grid 12) := box16955_13_gram11_run0Rows.map Grid.ofRows
private theorem box16955_13_gram11_run0_eq : (box16955_13_gram10_left.bind (run row16955Orientation.signs 17 0x32b8b39782b6b386b795b2959254b283b56373428271923163403240914021404310)) = box16955_13_gram11_run0 := by decide +kernel

private theorem box16955_13_gram11_run : box16955_13_gram10_left.bind (run row16955Orientation.signs 17 0x32b8b39782b6b386b795b2959254b283b56373428271923163403240914021404310) = box16955_13_gram11_run0 :=
  box16955_13_gram11_run0_eq

def box16955_13_gram11 : Tree 12 := .close 17 0x32b8b39782b6b386b795b2959254b283b56373428271923163403240914021404310
private theorem box16955_13_gram11_checked : box16955_13_gram11.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box16955_13_gram11_run (by decide +kernel)

private def box16955_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_13_gram10_right.bind (run row16955Orientation.signs 15 0x32b8b397b386b795b29573649254b283b563924382716340324021404310))).map Grid.toRows)
private def box16955_13_gram12_run0 : Option (Grid 12) := box16955_13_gram12_run0Rows.map Grid.ofRows
private theorem box16955_13_gram12_run0_eq : (box16955_13_gram10_right.bind (run row16955Orientation.signs 15 0x32b8b397b386b795b29573649254b283b563924382716340324021404310)) = box16955_13_gram12_run0 := by decide +kernel

private theorem box16955_13_gram12_run : box16955_13_gram10_right.bind (run row16955Orientation.signs 15 0x32b8b397b386b795b29573649254b283b563924382716340324021404310) = box16955_13_gram12_run0 :=
  box16955_13_gram12_run0_eq

def box16955_13_gram12 : Tree 12 := .close 15 0x32b8b397b386b795b29573649254b283b563924382716340324021404310
private theorem box16955_13_gram12_checked : box16955_13_gram12.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box16955_13_gram12_run (by decide +kernel)

def box16955_13_gram10 : Tree 12 := .split 29 0xb397b79573647164b56397606340b3656072756261427042402165906340214043107064b5639453914361726042504240219460634021404310 0 4 (85195556557629) box16955_13_gram11 box16955_13_gram12
private theorem box16955_13_gram10_checked : box16955_13_gram10.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_13_gram10_run box16955_13_gram10_left_eq box16955_13_gram10_right_eq box16955_13_gram11_checked box16955_13_gram12_checked

def box16955_13_gram0 : Tree 12 := .split 6 0x402121406542a04250424021 0 4 (70628218400458) box16955_13_gram1 box16955_13_gram10
private theorem box16955_13_gram0_checked : box16955_13_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_13_start = true :=
  Tree.checkToFrom_split_eq box16955_13_gram0_run box16955_13_gram0_left_eq box16955_13_gram0_right_eq box16955_13_gram1_checked box16955_13_gram10_checked

def box16955_13 : CoherenceTree 12 := .box box16955_13_gram0

theorem box16955_13_checked : box16955_13.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box16955_13_gram0)
    box16955_13_start_eq box16955_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
