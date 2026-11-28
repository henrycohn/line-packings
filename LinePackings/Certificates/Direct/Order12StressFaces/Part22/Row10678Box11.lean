module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10678_11_start : Option (Grid 12) := box10678_11_startRows.map Grid.ofRows
private theorem box10678_11_start_eq : (some (angleStart row10678Pattern row10678Cuts (208221114021707, 208590549928640))) = box10678_11_start := by decide +kernel

private def box10678_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_start.bind (run row10678Orientation.signs 5 0x21303210908321303210))).map Grid.toRows)
private def box10678_11_gram0_run0 : Option (Grid 12) := box10678_11_gram0_run0Rows.map Grid.ofRows
private theorem box10678_11_gram0_run0_eq : (box10678_11_start.bind (run row10678Orientation.signs 5 0x21303210908321303210)) = box10678_11_gram0_run0 := by decide +kernel

private theorem box10678_11_gram0_run : box10678_11_start.bind (run row10678Orientation.signs 5 0x21303210908321303210) = box10678_11_gram0_run0 :=
  box10678_11_gram0_run0_eq

private def box10678_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram0_run0 0 0 4 7 (-102312193020560) false).map Grid.toRows)
private def box10678_11_gram0_left : Option (Grid 12) := box10678_11_gram0_leftRows.map Grid.ofRows
private theorem box10678_11_gram0_left_eq : splitChild? row10678Orientation.signs box10678_11_gram0_run0 0 0 4 7 (-102312193020560) false = box10678_11_gram0_left := by decide +kernel

private def box10678_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram0_run0 0 0 4 7 (-102312193020560) true).map Grid.toRows)
private def box10678_11_gram0_right : Option (Grid 12) := box10678_11_gram0_rightRows.map Grid.ofRows
private theorem box10678_11_gram0_right_eq : splitChild? row10678Orientation.signs box10678_11_gram0_run0 0 0 4 7 (-102312193020560) true = box10678_11_gram0_right := by decide +kernel

private def box10678_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram0_left.bind (run row10678Orientation.signs 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7))).map Grid.toRows)
private def box10678_11_gram1_run0 : Option (Grid 12) := box10678_11_gram1_run0Rows.map Grid.ofRows
private theorem box10678_11_gram1_run0_eq : (box10678_11_gram0_left.bind (run row10678Orientation.signs 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7)) = box10678_11_gram1_run0 := by decide +kernel

private theorem box10678_11_gram1_run : box10678_11_gram0_left.bind (run row10678Orientation.signs 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7) = box10678_11_gram1_run0 :=
  box10678_11_gram1_run0_eq

def box10678_11_gram1 : Tree 12 := .close 10 0x74bab4a774bab4a774bab4a774bab4a774bab4a7
private theorem box10678_11_gram1_checked : box10678_11_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_11_gram1_run (by decide +kernel)

private def box10678_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031))).map Grid.toRows)
private def box10678_11_gram2_run0 : Option (Grid 12) := box10678_11_gram2_run0Rows.map Grid.ofRows
private theorem box10678_11_gram2_run0_eq : (box10678_11_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031)) = box10678_11_gram2_run0 := by decide +kernel

private theorem box10678_11_gram2_run : box10678_11_gram0_right.bind (run row10678Orientation.signs 4 0x4310403143104031) = box10678_11_gram2_run0 :=
  box10678_11_gram2_run0_eq

private def box10678_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram2_run0 0 0 3 4 (96747122576737) false).map Grid.toRows)
private def box10678_11_gram2_left : Option (Grid 12) := box10678_11_gram2_leftRows.map Grid.ofRows
private theorem box10678_11_gram2_left_eq : splitChild? row10678Orientation.signs box10678_11_gram2_run0 0 0 3 4 (96747122576737) false = box10678_11_gram2_left := by decide +kernel

private def box10678_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram2_run0 0 0 3 4 (96747122576737) true).map Grid.toRows)
private def box10678_11_gram2_right : Option (Grid 12) := box10678_11_gram2_rightRows.map Grid.ofRows
private theorem box10678_11_gram2_right_eq : splitChild? row10678Orientation.signs box10678_11_gram2_run0 0 0 3 4 (96747122576737) true = box10678_11_gram2_right := by decide +kernel

private def box10678_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram2_left.bind (run row10678Orientation.signs 9 0x504390314031439193845384918481434391))).map Grid.toRows)
private def box10678_11_gram3_run0 : Option (Grid 12) := box10678_11_gram3_run0Rows.map Grid.ofRows
private theorem box10678_11_gram3_run0_eq : (box10678_11_gram2_left.bind (run row10678Orientation.signs 9 0x504390314031439193845384918481434391)) = box10678_11_gram3_run0 := by decide +kernel

private theorem box10678_11_gram3_run : box10678_11_gram2_left.bind (run row10678Orientation.signs 9 0x504390314031439193845384918481434391) = box10678_11_gram3_run0 :=
  box10678_11_gram3_run0_eq

private def box10678_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram3_run0 0 0 4 7 (-64450177252509) false).map Grid.toRows)
private def box10678_11_gram3_left : Option (Grid 12) := box10678_11_gram3_leftRows.map Grid.ofRows
private theorem box10678_11_gram3_left_eq : splitChild? row10678Orientation.signs box10678_11_gram3_run0 0 0 4 7 (-64450177252509) false = box10678_11_gram3_left := by decide +kernel

private def box10678_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram3_run0 0 0 4 7 (-64450177252509) true).map Grid.toRows)
private def box10678_11_gram3_right : Option (Grid 12) := box10678_11_gram3_rightRows.map Grid.ofRows
private theorem box10678_11_gram3_right_eq : splitChild? row10678Orientation.signs box10678_11_gram3_run0 0 0 4 7 (-64450177252509) true = box10678_11_gram3_right := by decide +kernel

private def box10678_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram3_left.bind (run row10678Orientation.signs 8 0xb073b0747054b37575b475baa5b4b4a7))).map Grid.toRows)
private def box10678_11_gram4_run0 : Option (Grid 12) := box10678_11_gram4_run0Rows.map Grid.ofRows
private theorem box10678_11_gram4_run0_eq : (box10678_11_gram3_left.bind (run row10678Orientation.signs 8 0xb073b0747054b37575b475baa5b4b4a7)) = box10678_11_gram4_run0 := by decide +kernel

private theorem box10678_11_gram4_run : box10678_11_gram3_left.bind (run row10678Orientation.signs 8 0xb073b0747054b37575b475baa5b4b4a7) = box10678_11_gram4_run0 :=
  box10678_11_gram4_run0_eq

private def box10678_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram4_run0 0 0 3 4 (77756143565692) false).map Grid.toRows)
private def box10678_11_gram4_left : Option (Grid 12) := box10678_11_gram4_leftRows.map Grid.ofRows
private theorem box10678_11_gram4_left_eq : splitChild? row10678Orientation.signs box10678_11_gram4_run0 0 0 3 4 (77756143565692) false = box10678_11_gram4_left := by decide +kernel

private def box10678_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram4_run0 0 0 3 4 (77756143565692) true).map Grid.toRows)
private def box10678_11_gram4_right : Option (Grid 12) := box10678_11_gram4_rightRows.map Grid.ofRows
private theorem box10678_11_gram4_right_eq : splitChild? row10678Orientation.signs box10678_11_gram4_run0 0 0 3 4 (77756143565692) true = box10678_11_gram4_right := by decide +kernel

private def box10678_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram4_left.bind (run row10678Orientation.signs 4 0x7054507370434031))).map Grid.toRows)
private def box10678_11_gram5_run0 : Option (Grid 12) := box10678_11_gram5_run0Rows.map Grid.ofRows
private theorem box10678_11_gram5_run0_eq : (box10678_11_gram4_left.bind (run row10678Orientation.signs 4 0x7054507370434031)) = box10678_11_gram5_run0 := by decide +kernel

private theorem box10678_11_gram5_run : box10678_11_gram4_left.bind (run row10678Orientation.signs 4 0x7054507370434031) = box10678_11_gram5_run0 :=
  box10678_11_gram5_run0_eq

def box10678_11_gram5 : Tree 12 := .close 4 0x7054507370434031
private theorem box10678_11_gram5_checked : box10678_11_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10678_11_gram5_run (by decide +kernel)

private def box10678_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram4_right.bind (run row10678Orientation.signs 32 0xb09660b4b0a4b054a0435062657161b0613061b960b96498b98561b4b9a4b1a486946394a0945174b154b054a1935183a943954364b0b8405340613060b450b4938490845084b074b0547054804350434031))).map Grid.toRows)
private def box10678_11_gram6_run0 : Option (Grid 12) := box10678_11_gram6_run0Rows.map Grid.ofRows
private theorem box10678_11_gram6_run0_eq : (box10678_11_gram4_right.bind (run row10678Orientation.signs 32 0xb09660b4b0a4b054a0435062657161b0613061b960b96498b98561b4b9a4b1a486946394a0945174b154b054a1935183a943954364b0b8405340613060b450b4938490845084b074b0547054804350434031)) = box10678_11_gram6_run0 := by decide +kernel

private def box10678_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram6_run0.bind (run row10678Orientation.signs 9 0xb09660b4b0a4b054a0435062657161b06130))).map Grid.toRows)
private def box10678_11_gram6_run32 : Option (Grid 12) := box10678_11_gram6_run32Rows.map Grid.ofRows
private theorem box10678_11_gram6_run32_eq : (box10678_11_gram6_run0.bind (run row10678Orientation.signs 9 0xb09660b4b0a4b054a0435062657161b06130)) = box10678_11_gram6_run32 := by decide +kernel

private theorem box10678_11_gram6_run : box10678_11_gram4_right.bind (run row10678Orientation.signs 41 0xb09660b4b0a4b054a0435062657161b0613061b960b96498b98561b4b9a4b1a486946394a0945174b154b054a1935183a943954364b0b8405340613060b450b4938490845084b074b0547054804350434031) = box10678_11_gram6_run32 :=
  run_from_eq row10678Orientation.signs 32 9 0xb09660b4b0a4b054a0435062657161b0613061b960b96498b98561b4b9a4b1a486946394a0945174b154b054a1935183a943954364b0b8405340613060b450b4938490845084b074b0547054804350434031 box10678_11_gram6_run0_eq (box10678_11_gram6_run32_eq)

def box10678_11_gram6 : Tree 12 := .close 41 0xb09660b4b0a4b054a0435062657161b0613061b960b96498b98561b4b9a4b1a486946394a0945174b154b054a1935183a943954364b0b8405340613060b450b4938490845084b074b0547054804350434031
private theorem box10678_11_gram6_checked : box10678_11_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box10678_11_gram6_run (by decide +kernel)

def box10678_11_gram4 : Tree 12 := .split 8 0xb073b0747054b37575b475baa5b4b4a7 3 4 (77756143565692) box10678_11_gram5 box10678_11_gram6
private theorem box10678_11_gram4_checked : box10678_11_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10678_11_gram4_run box10678_11_gram4_left_eq box10678_11_gram4_right_eq box10678_11_gram5_checked box10678_11_gram6_checked

private def box10678_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram3_right.bind (run row10678Orientation.signs 7 0x7094978470939073974370438741))).map Grid.toRows)
private def box10678_11_gram7_run0 : Option (Grid 12) := box10678_11_gram7_run0Rows.map Grid.ofRows
private theorem box10678_11_gram7_run0_eq : (box10678_11_gram3_right.bind (run row10678Orientation.signs 7 0x7094978470939073974370438741)) = box10678_11_gram7_run0 := by decide +kernel

private theorem box10678_11_gram7_run : box10678_11_gram3_right.bind (run row10678Orientation.signs 7 0x7094978470939073974370438741) = box10678_11_gram7_run0 :=
  box10678_11_gram7_run0_eq

def box10678_11_gram7 : Tree 12 := .close 7 0x7094978470939073974370438741
private theorem box10678_11_gram7_checked : box10678_11_gram7.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_11_gram7_run (by decide +kernel)

def box10678_11_gram3 : Tree 12 := .split 9 0x504390314031439193845384918481434391 4 7 (-64450177252509) box10678_11_gram4 box10678_11_gram7
private theorem box10678_11_gram3_checked : box10678_11_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_11_gram3_run box10678_11_gram3_left_eq box10678_11_gram3_right_eq box10678_11_gram4_checked box10678_11_gram7_checked

private def box10678_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram2_right.bind (run row10678Orientation.signs 32 0x75baa5b7b4a7b0a4938453849184a540743075baa5b770938143a0434031a540431075baa5b775ba90845084a04380434031a5404310a04340314310508480434031431040314310a04140314310a1835183814340314310403143104031))).map Grid.toRows)
private def box10678_11_gram8_run0 : Option (Grid 12) := box10678_11_gram8_run0Rows.map Grid.ofRows
private theorem box10678_11_gram8_run0_eq : (box10678_11_gram2_right.bind (run row10678Orientation.signs 32 0x75baa5b7b4a7b0a4938453849184a540743075baa5b770938143a0434031a540431075baa5b775ba90845084a04380434031a5404310a04340314310508480434031431040314310a04140314310a1835183814340314310403143104031)) = box10678_11_gram8_run0 := by decide +kernel

private def box10678_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram8_run0.bind (run row10678Orientation.signs 15 0x75baa5b7b4a7b0a4938453849184a540743075baa5b770938143a0434031))).map Grid.toRows)
private def box10678_11_gram8_run32 : Option (Grid 12) := box10678_11_gram8_run32Rows.map Grid.ofRows
private theorem box10678_11_gram8_run32_eq : (box10678_11_gram8_run0.bind (run row10678Orientation.signs 15 0x75baa5b7b4a7b0a4938453849184a540743075baa5b770938143a0434031)) = box10678_11_gram8_run32 := by decide +kernel

private theorem box10678_11_gram8_run : box10678_11_gram2_right.bind (run row10678Orientation.signs 47 0x75baa5b7b4a7b0a4938453849184a540743075baa5b770938143a0434031a540431075baa5b775ba90845084a04380434031a5404310a04340314310508480434031431040314310a04140314310a1835183814340314310403143104031) = box10678_11_gram8_run32 :=
  run_from_eq row10678Orientation.signs 32 15 0x75baa5b7b4a7b0a4938453849184a540743075baa5b770938143a0434031a540431075baa5b775ba90845084a04380434031a5404310a04340314310508480434031431040314310a04140314310a1835183814340314310403143104031 box10678_11_gram8_run0_eq (box10678_11_gram8_run32_eq)

private def box10678_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram8_run32 0 0 4 7 (-67474738777242) false).map Grid.toRows)
private def box10678_11_gram8_left : Option (Grid 12) := box10678_11_gram8_leftRows.map Grid.ofRows
private theorem box10678_11_gram8_left_eq : splitChild? row10678Orientation.signs box10678_11_gram8_run32 0 0 4 7 (-67474738777242) false = box10678_11_gram8_left := by decide +kernel

private def box10678_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_11_gram8_run32 0 0 4 7 (-67474738777242) true).map Grid.toRows)
private def box10678_11_gram8_right : Option (Grid 12) := box10678_11_gram8_rightRows.map Grid.ofRows
private theorem box10678_11_gram8_right_eq : splitChild? row10678Orientation.signs box10678_11_gram8_run32 0 0 4 7 (-67474738777242) true = box10678_11_gram8_right := by decide +kernel

private def box10678_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram8_left.bind (run row10678Orientation.signs 19 0x906292b1b960b94060b4b9a4b174b074b254b154b0545198b4a7b1a4b074a193a94395804210))).map Grid.toRows)
private def box10678_11_gram9_run0 : Option (Grid 12) := box10678_11_gram9_run0Rows.map Grid.ofRows
private theorem box10678_11_gram9_run0_eq : (box10678_11_gram8_left.bind (run row10678Orientation.signs 19 0x906292b1b960b94060b4b9a4b174b074b254b154b0545198b4a7b1a4b074a193a94395804210)) = box10678_11_gram9_run0 := by decide +kernel

private theorem box10678_11_gram9_run : box10678_11_gram8_left.bind (run row10678Orientation.signs 19 0x906292b1b960b94060b4b9a4b174b074b254b154b0545198b4a7b1a4b074a193a94395804210) = box10678_11_gram9_run0 :=
  box10678_11_gram9_run0_eq

def box10678_11_gram9 : Tree 12 := .close 19 0x906292b1b960b94060b4b9a4b174b074b254b154b0545198b4a7b1a4b074a193a94395804210
private theorem box10678_11_gram9_checked : box10678_11_gram9.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box10678_11_gram9_run (by decide +kernel)

private def box10678_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_11_gram8_right.bind (run row10678Orientation.signs 7 0x3075537450747583874370438741))).map Grid.toRows)
private def box10678_11_gram10_run0 : Option (Grid 12) := box10678_11_gram10_run0Rows.map Grid.ofRows
private theorem box10678_11_gram10_run0_eq : (box10678_11_gram8_right.bind (run row10678Orientation.signs 7 0x3075537450747583874370438741)) = box10678_11_gram10_run0 := by decide +kernel

private theorem box10678_11_gram10_run : box10678_11_gram8_right.bind (run row10678Orientation.signs 7 0x3075537450747583874370438741) = box10678_11_gram10_run0 :=
  box10678_11_gram10_run0_eq

def box10678_11_gram10 : Tree 12 := .close 7 0x3075537450747583874370438741
private theorem box10678_11_gram10_checked : box10678_11_gram10.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box10678_11_gram10_run (by decide +kernel)

def box10678_11_gram8 : Tree 12 := .split 47 0x75baa5b7b4a7b0a4938453849184a540743075baa5b770938143a0434031a540431075baa5b775ba90845084a04380434031a5404310a04340314310508480434031431040314310a04140314310a1835183814340314310403143104031 4 7 (-67474738777242) box10678_11_gram9 box10678_11_gram10
private theorem box10678_11_gram8_checked : box10678_11_gram8.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box10678_11_gram8_run box10678_11_gram8_left_eq box10678_11_gram8_right_eq box10678_11_gram9_checked box10678_11_gram10_checked

def box10678_11_gram2 : Tree 12 := .split 4 0x4310403143104031 3 4 (96747122576737) box10678_11_gram3 box10678_11_gram8
private theorem box10678_11_gram2_checked : box10678_11_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_11_gram2_run box10678_11_gram2_left_eq box10678_11_gram2_right_eq box10678_11_gram3_checked box10678_11_gram8_checked

def box10678_11_gram0 : Tree 12 := .split 5 0x21303210908321303210 4 7 (-102312193020560) box10678_11_gram1 box10678_11_gram2
private theorem box10678_11_gram0_checked : box10678_11_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_11_start = true :=
  Tree.checkToFrom_split_eq box10678_11_gram0_run box10678_11_gram0_left_eq box10678_11_gram0_right_eq box10678_11_gram1_checked box10678_11_gram2_checked

def box10678_11 : CoherenceTree 12 := .box box10678_11_gram0

theorem box10678_11_checked : box10678_11.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10678_11_gram0)
    box10678_11_start_eq box10678_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
