module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box22006_2_start : Option (Grid 12) := box22006_2_startRows.map Grid.ofRows
private theorem box22006_2_start_eq : (some (angleStart row22006Pattern row22006Cuts (205265626766245, 205635062673177))) = box22006_2_start := by decide +kernel

private def box22006_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_start.bind (run row22006Orientation.signs 19 0x7420706471832153805150212130742032107385618570642153b68132517490946021303210))).map Grid.toRows)
private def box22006_2_gram0_run0 : Option (Grid 12) := box22006_2_gram0_run0Rows.map Grid.ofRows
private theorem box22006_2_gram0_run0_eq : (box22006_2_start.bind (run row22006Orientation.signs 19 0x7420706471832153805150212130742032107385618570642153b68132517490946021303210)) = box22006_2_gram0_run0 := by decide +kernel

private theorem box22006_2_gram0_run : box22006_2_start.bind (run row22006Orientation.signs 19 0x7420706471832153805150212130742032107385618570642153b68132517490946021303210) = box22006_2_gram0_run0 :=
  box22006_2_gram0_run0_eq

private def box22006_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram0_run0 0 0 7 11 (-111770001300544) false).map Grid.toRows)
private def box22006_2_gram0_left : Option (Grid 12) := box22006_2_gram0_leftRows.map Grid.ofRows
private theorem box22006_2_gram0_left_eq : splitChild? row22006Orientation.signs box22006_2_gram0_run0 0 0 7 11 (-111770001300544) false = box22006_2_gram0_left := by decide +kernel

private def box22006_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram0_run0 0 0 7 11 (-111770001300544) true).map Grid.toRows)
private def box22006_2_gram0_right : Option (Grid 12) := box22006_2_gram0_rightRows.map Grid.ofRows
private theorem box22006_2_gram0_right_eq : splitChild? row22006Orientation.signs box22006_2_gram0_run0 0 0 7 11 (-111770001300544) true = box22006_2_gram0_right := by decide +kernel

private def box22006_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram0_left.bind (run row22006Orientation.signs 32 0xa18771a4a142a190a860a64074a9a197a097427691757194a04271329460213074203210a097427691752153607270427532713270322130321074a973b82130321074ba95b7b397))).map Grid.toRows)
private def box22006_2_gram1_run0 : Option (Grid 12) := box22006_2_gram1_run0Rows.map Grid.ofRows
private theorem box22006_2_gram1_run0_eq : (box22006_2_gram0_left.bind (run row22006Orientation.signs 32 0xa18771a4a142a190a860a64074a9a197a097427691757194a04271329460213074203210a097427691752153607270427532713270322130321074a973b82130321074ba95b7b397)) = box22006_2_gram1_run0 := by decide +kernel

private def box22006_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram1_run0.bind (run row22006Orientation.signs 4 0xa18771a4a142a190))).map Grid.toRows)
private def box22006_2_gram1_run32 : Option (Grid 12) := box22006_2_gram1_run32Rows.map Grid.ofRows
private theorem box22006_2_gram1_run32_eq : (box22006_2_gram1_run0.bind (run row22006Orientation.signs 4 0xa18771a4a142a190)) = box22006_2_gram1_run32 := by decide +kernel

private theorem box22006_2_gram1_run : box22006_2_gram0_left.bind (run row22006Orientation.signs 36 0xa18771a4a142a190a860a64074a9a197a097427691757194a04271329460213074203210a097427691752153607270427532713270322130321074a973b82130321074ba95b7b397) = box22006_2_gram1_run32 :=
  run_from_eq row22006Orientation.signs 32 4 0xa18771a4a142a190a860a64074a9a197a097427691757194a04271329460213074203210a097427691752153607270427532713270322130321074a973b82130321074ba95b7b397 box22006_2_gram1_run0_eq (box22006_2_gram1_run32_eq)

def box22006_2_gram1 : Tree 12 := .close 36 0xa18771a4a142a190a860a64074a9a197a097427691757194a04271329460213074203210a097427691752153607270427532713270322130321074a973b82130321074ba95b7b397
private theorem box22006_2_gram1_checked : box22006_2_gram1.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box22006_2_gram1_run (by decide +kernel)

private def box22006_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram0_right.bind (run row22006Orientation.signs 19 0x8253502121303210215363722130321021532130321084a7215321303210a8b7215321303210))).map Grid.toRows)
private def box22006_2_gram2_run0 : Option (Grid 12) := box22006_2_gram2_run0Rows.map Grid.ofRows
private theorem box22006_2_gram2_run0_eq : (box22006_2_gram0_right.bind (run row22006Orientation.signs 19 0x8253502121303210215363722130321021532130321084a7215321303210a8b7215321303210)) = box22006_2_gram2_run0 := by decide +kernel

private theorem box22006_2_gram2_run : box22006_2_gram0_right.bind (run row22006Orientation.signs 19 0x8253502121303210215363722130321021532130321084a7215321303210a8b7215321303210) = box22006_2_gram2_run0 :=
  box22006_2_gram2_run0_eq

private def box22006_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram2_run0 0 0 6 11 (100686198473807) false).map Grid.toRows)
private def box22006_2_gram2_left : Option (Grid 12) := box22006_2_gram2_leftRows.map Grid.ofRows
private theorem box22006_2_gram2_left_eq : splitChild? row22006Orientation.signs box22006_2_gram2_run0 0 0 6 11 (100686198473807) false = box22006_2_gram2_left := by decide +kernel

private def box22006_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram2_run0 0 0 6 11 (100686198473807) true).map Grid.toRows)
private def box22006_2_gram2_right : Option (Grid 12) := box22006_2_gram2_rightRows.map Grid.ofRows
private theorem box22006_2_gram2_right_eq : splitChild? row22006Orientation.signs box22006_2_gram2_run0 0 0 6 11 (100686198473807) true = box22006_2_gram2_right := by decide +kernel

private theorem box22006_2_gram3_run : box22006_2_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_2_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_2_gram2_left

private def box22006_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram2_left 0 0 7 11 (-64837470614227) false).map Grid.toRows)
private def box22006_2_gram3_left : Option (Grid 12) := box22006_2_gram3_leftRows.map Grid.ofRows
private theorem box22006_2_gram3_left_eq : splitChild? row22006Orientation.signs box22006_2_gram2_left 0 0 7 11 (-64837470614227) false = box22006_2_gram3_left := by decide +kernel

private def box22006_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram2_left 0 0 7 11 (-64837470614227) true).map Grid.toRows)
private def box22006_2_gram3_right : Option (Grid 12) := box22006_2_gram3_rightRows.map Grid.ofRows
private theorem box22006_2_gram3_right_eq : splitChild? row22006Orientation.signs box22006_2_gram2_left 0 0 7 11 (-64837470614227) true = box22006_2_gram3_right := by decide +kernel

private def box22006_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram3_left.bind (run row22006Orientation.signs 1 0xb4a7))).map Grid.toRows)
private def box22006_2_gram4_run0 : Option (Grid 12) := box22006_2_gram4_run0Rows.map Grid.ofRows
private theorem box22006_2_gram4_run0_eq : (box22006_2_gram3_left.bind (run row22006Orientation.signs 1 0xb4a7)) = box22006_2_gram4_run0 := by decide +kernel

private theorem box22006_2_gram4_run : box22006_2_gram3_left.bind (run row22006Orientation.signs 1 0xb4a7) = box22006_2_gram4_run0 :=
  box22006_2_gram4_run0_eq

private def box22006_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram4_run0 0 0 6 11 (59295569200858) false).map Grid.toRows)
private def box22006_2_gram4_left : Option (Grid 12) := box22006_2_gram4_leftRows.map Grid.ofRows
private theorem box22006_2_gram4_left_eq : splitChild? row22006Orientation.signs box22006_2_gram4_run0 0 0 6 11 (59295569200858) false = box22006_2_gram4_left := by decide +kernel

private def box22006_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram4_run0 0 0 6 11 (59295569200858) true).map Grid.toRows)
private def box22006_2_gram4_right : Option (Grid 12) := box22006_2_gram4_rightRows.map Grid.ofRows
private theorem box22006_2_gram4_right_eq : splitChild? row22006Orientation.signs box22006_2_gram4_run0 0 0 6 11 (59295569200858) true = box22006_2_gram4_right := by decide +kernel

private def box22006_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram4_left.bind (run row22006Orientation.signs 14 0x8421824084a742768064407284ba74ba84b6b460b086b052b096b276))).map Grid.toRows)
private def box22006_2_gram5_run0 : Option (Grid 12) := box22006_2_gram5_run0Rows.map Grid.ofRows
private theorem box22006_2_gram5_run0_eq : (box22006_2_gram4_left.bind (run row22006Orientation.signs 14 0x8421824084a742768064407284ba74ba84b6b460b086b052b096b276)) = box22006_2_gram5_run0 := by decide +kernel

private theorem box22006_2_gram5_run : box22006_2_gram4_left.bind (run row22006Orientation.signs 14 0x8421824084a742768064407284ba74ba84b6b460b086b052b096b276) = box22006_2_gram5_run0 :=
  box22006_2_gram5_run0_eq

def box22006_2_gram5 : Tree 12 := .close 14 0x8421824084a742768064407284ba74ba84b6b460b086b052b096b276
private theorem box22006_2_gram5_checked : box22006_2_gram5.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box22006_2_gram5_run (by decide +kernel)

private def box22006_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram4_right.bind (run row22006Orientation.signs 4 0x9240b39663b9b386))).map Grid.toRows)
private def box22006_2_gram6_run0 : Option (Grid 12) := box22006_2_gram6_run0Rows.map Grid.ofRows
private theorem box22006_2_gram6_run0_eq : (box22006_2_gram4_right.bind (run row22006Orientation.signs 4 0x9240b39663b9b386)) = box22006_2_gram6_run0 := by decide +kernel

private theorem box22006_2_gram6_run : box22006_2_gram4_right.bind (run row22006Orientation.signs 4 0x9240b39663b9b386) = box22006_2_gram6_run0 :=
  box22006_2_gram6_run0_eq

private def box22006_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram6_run0 0 0 7 11 (-88303735957386) false).map Grid.toRows)
private def box22006_2_gram6_left : Option (Grid 12) := box22006_2_gram6_leftRows.map Grid.ofRows
private theorem box22006_2_gram6_left_eq : splitChild? row22006Orientation.signs box22006_2_gram6_run0 0 0 7 11 (-88303735957386) false = box22006_2_gram6_left := by decide +kernel

private def box22006_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_2_gram6_run0 0 0 7 11 (-88303735957386) true).map Grid.toRows)
private def box22006_2_gram6_right : Option (Grid 12) := box22006_2_gram6_rightRows.map Grid.ofRows
private theorem box22006_2_gram6_right_eq : splitChild? row22006Orientation.signs box22006_2_gram6_run0 0 0 7 11 (-88303735957386) true = box22006_2_gram6_right := by decide +kernel

private def box22006_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram6_left.bind (run row22006Orientation.signs 24 0xb450b4205420b4a7b096b0864276b254b0548053504254817420542074a9b4a784a7427674bab49694a2a8b792b6b276))).map Grid.toRows)
private def box22006_2_gram7_run0 : Option (Grid 12) := box22006_2_gram7_run0Rows.map Grid.ofRows
private theorem box22006_2_gram7_run0_eq : (box22006_2_gram6_left.bind (run row22006Orientation.signs 24 0xb450b4205420b4a7b096b0864276b254b0548053504254817420542074a9b4a784a7427674bab49694a2a8b792b6b276)) = box22006_2_gram7_run0 := by decide +kernel

private theorem box22006_2_gram7_run : box22006_2_gram6_left.bind (run row22006Orientation.signs 24 0xb450b4205420b4a7b096b0864276b254b0548053504254817420542074a9b4a784a7427674bab49694a2a8b792b6b276) = box22006_2_gram7_run0 :=
  box22006_2_gram7_run0_eq

def box22006_2_gram7 : Tree 12 := .close 24 0xb450b4205420b4a7b096b0864276b254b0548053504254817420542074a9b4a784a7427674bab49694a2a8b792b6b276
private theorem box22006_2_gram7_checked : box22006_2_gram7.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box22006_2_gram7_run (by decide +kernel)

private def box22006_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram6_right.bind (run row22006Orientation.signs 32 0x824182402130321084a7427621a47462a13242312130321074baa3b8b39621a443a2a1324231b460213063103210b096b08621a46184806443a2a13284602130321084a721a4b083a13263b9a3b8a8b7b397b375))).map Grid.toRows)
private def box22006_2_gram8_run0 : Option (Grid 12) := box22006_2_gram8_run0Rows.map Grid.ofRows
private theorem box22006_2_gram8_run0_eq : (box22006_2_gram6_right.bind (run row22006Orientation.signs 32 0x824182402130321084a7427621a47462a13242312130321074baa3b8b39621a443a2a1324231b460213063103210b096b08621a46184806443a2a13284602130321084a721a4b083a13263b9a3b8a8b7b397b375)) = box22006_2_gram8_run0 := by decide +kernel

private def box22006_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram8_run0.bind (run row22006Orientation.signs 10 0x824182402130321084a7427621a47462a1324231))).map Grid.toRows)
private def box22006_2_gram8_run32 : Option (Grid 12) := box22006_2_gram8_run32Rows.map Grid.ofRows
private theorem box22006_2_gram8_run32_eq : (box22006_2_gram8_run0.bind (run row22006Orientation.signs 10 0x824182402130321084a7427621a47462a1324231)) = box22006_2_gram8_run32 := by decide +kernel

private theorem box22006_2_gram8_run : box22006_2_gram6_right.bind (run row22006Orientation.signs 42 0x824182402130321084a7427621a47462a13242312130321074baa3b8b39621a443a2a1324231b460213063103210b096b08621a46184806443a2a13284602130321084a721a4b083a13263b9a3b8a8b7b397b375) = box22006_2_gram8_run32 :=
  run_from_eq row22006Orientation.signs 32 10 0x824182402130321084a7427621a47462a13242312130321074baa3b8b39621a443a2a1324231b460213063103210b096b08621a46184806443a2a13284602130321084a721a4b083a13263b9a3b8a8b7b397b375 box22006_2_gram8_run0_eq (box22006_2_gram8_run32_eq)

def box22006_2_gram8 : Tree 12 := .close 42 0x824182402130321084a7427621a47462a13242312130321074baa3b8b39621a443a2a1324231b460213063103210b096b08621a46184806443a2a13284602130321084a721a4b083a13263b9a3b8a8b7b397b375
private theorem box22006_2_gram8_checked : box22006_2_gram8.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box22006_2_gram8_run (by decide +kernel)

def box22006_2_gram6 : Tree 12 := .split 4 0x9240b39663b9b386 7 11 (-88303735957386) box22006_2_gram7 box22006_2_gram8
private theorem box22006_2_gram6_checked : box22006_2_gram6.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box22006_2_gram6_run box22006_2_gram6_left_eq box22006_2_gram6_right_eq box22006_2_gram7_checked box22006_2_gram8_checked

def box22006_2_gram4 : Tree 12 := .split 1 0xb4a7 6 11 (59295569200858) box22006_2_gram5 box22006_2_gram6
private theorem box22006_2_gram4_checked : box22006_2_gram4.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box22006_2_gram4_run box22006_2_gram4_left_eq box22006_2_gram4_right_eq box22006_2_gram5_checked box22006_2_gram6_checked

private def box22006_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram3_right.bind (run row22006Orientation.signs 17 0xa3424231432121303210a3b8a8b7b397739521a443a2a132a3b8b7a8a8b795b7b375))).map Grid.toRows)
private def box22006_2_gram9_run0 : Option (Grid 12) := box22006_2_gram9_run0Rows.map Grid.ofRows
private theorem box22006_2_gram9_run0_eq : (box22006_2_gram3_right.bind (run row22006Orientation.signs 17 0xa3424231432121303210a3b8a8b7b397739521a443a2a132a3b8b7a8a8b795b7b375)) = box22006_2_gram9_run0 := by decide +kernel

private theorem box22006_2_gram9_run : box22006_2_gram3_right.bind (run row22006Orientation.signs 17 0xa3424231432121303210a3b8a8b7b397739521a443a2a132a3b8b7a8a8b795b7b375) = box22006_2_gram9_run0 :=
  box22006_2_gram9_run0_eq

def box22006_2_gram9 : Tree 12 := .close 17 0xa3424231432121303210a3b8a8b7b397739521a443a2a132a3b8b7a8a8b795b7b375
private theorem box22006_2_gram9_checked : box22006_2_gram9.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box22006_2_gram9_run (by decide +kernel)

def box22006_2_gram3 : Tree 12 := .split 0 0x0 7 11 (-64837470614227) box22006_2_gram4 box22006_2_gram9
private theorem box22006_2_gram3_checked : box22006_2_gram3.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box22006_2_gram3_run box22006_2_gram3_left_eq box22006_2_gram3_right_eq box22006_2_gram4_checked box22006_2_gram9_checked

private def box22006_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_2_gram2_right.bind (run row22006Orientation.signs 8 0x8653864165318460613063b984b6b386))).map Grid.toRows)
private def box22006_2_gram10_run0 : Option (Grid 12) := box22006_2_gram10_run0Rows.map Grid.ofRows
private theorem box22006_2_gram10_run0_eq : (box22006_2_gram2_right.bind (run row22006Orientation.signs 8 0x8653864165318460613063b984b6b386)) = box22006_2_gram10_run0 := by decide +kernel

private theorem box22006_2_gram10_run : box22006_2_gram2_right.bind (run row22006Orientation.signs 8 0x8653864165318460613063b984b6b386) = box22006_2_gram10_run0 :=
  box22006_2_gram10_run0_eq

def box22006_2_gram10 : Tree 12 := .close 8 0x8653864165318460613063b984b6b386
private theorem box22006_2_gram10_checked : box22006_2_gram10.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box22006_2_gram10_run (by decide +kernel)

def box22006_2_gram2 : Tree 12 := .split 19 0x8253502121303210215363722130321021532130321084a7215321303210a8b7215321303210 6 11 (100686198473807) box22006_2_gram3 box22006_2_gram10
private theorem box22006_2_gram2_checked : box22006_2_gram2.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box22006_2_gram2_run box22006_2_gram2_left_eq box22006_2_gram2_right_eq box22006_2_gram3_checked box22006_2_gram10_checked

def box22006_2_gram0 : Tree 12 := .split 19 0x7420706471832153805150212130742032107385618570642153b68132517490946021303210 7 11 (-111770001300544) box22006_2_gram1 box22006_2_gram2
private theorem box22006_2_gram0_checked : box22006_2_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_2_start = true :=
  Tree.checkToFrom_split_eq box22006_2_gram0_run box22006_2_gram0_left_eq box22006_2_gram0_right_eq box22006_2_gram1_checked box22006_2_gram2_checked

def box22006_2 : CoherenceTree 12 := .box box22006_2_gram0

theorem box22006_2_checked : box22006_2.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box22006_2_gram0)
    box22006_2_start_eq box22006_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
