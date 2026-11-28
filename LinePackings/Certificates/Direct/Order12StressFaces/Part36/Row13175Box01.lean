module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box13175_1_start : Option (Grid 12) := box13175_1_startRows.map Grid.ofRows
private theorem box13175_1_start_eq : (some (angleStart row13175Pattern row13175Cuts (204157319045446, 204526754952379))) = box13175_1_start := by decide +kernel

private def box13175_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270))).map Grid.toRows)
private def box13175_1_gram0_run0 : Option (Grid 12) := box13175_1_gram0_run0Rows.map Grid.ofRows
private theorem box13175_1_gram0_run0_eq : (box13175_1_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270)) = box13175_1_gram0_run0 := by decide +kernel

private theorem box13175_1_gram0_run : box13175_1_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270) = box13175_1_gram0_run0 :=
  box13175_1_gram0_run0_eq

private def box13175_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram0_run0 0 0 4 7 (-115689487621962) false).map Grid.toRows)
private def box13175_1_gram0_left : Option (Grid 12) := box13175_1_gram0_leftRows.map Grid.ofRows
private theorem box13175_1_gram0_left_eq : splitChild? row13175Orientation.signs box13175_1_gram0_run0 0 0 4 7 (-115689487621962) false = box13175_1_gram0_left := by decide +kernel

private def box13175_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram0_run0 0 0 4 7 (-115689487621962) true).map Grid.toRows)
private def box13175_1_gram0_right : Option (Grid 12) := box13175_1_gram0_rightRows.map Grid.ofRows
private theorem box13175_1_gram0_right_eq : splitChild? row13175Orientation.signs box13175_1_gram0_run0 0 0 4 7 (-115689487621962) true = box13175_1_gram0_right := by decide +kernel

private def box13175_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7))).map Grid.toRows)
private def box13175_1_gram1_run0 : Option (Grid 12) := box13175_1_gram1_run0Rows.map Grid.ofRows
private theorem box13175_1_gram1_run0_eq : (box13175_1_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7)) = box13175_1_gram1_run0 := by decide +kernel

private theorem box13175_1_gram1_run : box13175_1_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7) = box13175_1_gram1_run0 :=
  box13175_1_gram1_run0_eq

def box13175_1_gram1 : Tree 12 := .close 4 0x75b454b774b554b7
private theorem box13175_1_gram1_checked : box13175_1_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_1_gram1_run (by decide +kernel)

private def box13175_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram0_right.bind (run row13175Orientation.signs 9 0x74a554b774a5ba7454b774a554b774a554b7))).map Grid.toRows)
private def box13175_1_gram2_run0 : Option (Grid 12) := box13175_1_gram2_run0Rows.map Grid.ofRows
private theorem box13175_1_gram2_run0_eq : (box13175_1_gram0_right.bind (run row13175Orientation.signs 9 0x74a554b774a5ba7454b774a554b774a554b7)) = box13175_1_gram2_run0 := by decide +kernel

private theorem box13175_1_gram2_run : box13175_1_gram0_right.bind (run row13175Orientation.signs 9 0x74a554b774a5ba7454b774a554b774a554b7) = box13175_1_gram2_run0 :=
  box13175_1_gram2_run0_eq

private def box13175_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram2_run0 0 0 3 4 (83110610129655) false).map Grid.toRows)
private def box13175_1_gram2_left : Option (Grid 12) := box13175_1_gram2_leftRows.map Grid.ofRows
private theorem box13175_1_gram2_left_eq : splitChild? row13175Orientation.signs box13175_1_gram2_run0 0 0 3 4 (83110610129655) false = box13175_1_gram2_left := by decide +kernel

private def box13175_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram2_run0 0 0 3 4 (83110610129655) true).map Grid.toRows)
private def box13175_1_gram2_right : Option (Grid 12) := box13175_1_gram2_rightRows.map Grid.ofRows
private theorem box13175_1_gram2_right_eq : splitChild? row13175Orientation.signs box13175_1_gram2_run0 0 0 3 4 (83110610129655) true = box13175_1_gram2_right := by decide +kernel

private def box13175_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram2_left.bind (run row13175Orientation.signs 2 0x84934031))).map Grid.toRows)
private def box13175_1_gram3_run0 : Option (Grid 12) := box13175_1_gram3_run0Rows.map Grid.ofRows
private theorem box13175_1_gram3_run0_eq : (box13175_1_gram2_left.bind (run row13175Orientation.signs 2 0x84934031)) = box13175_1_gram3_run0 := by decide +kernel

private theorem box13175_1_gram3_run : box13175_1_gram2_left.bind (run row13175Orientation.signs 2 0x84934031) = box13175_1_gram3_run0 :=
  box13175_1_gram3_run0_eq

private def box13175_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram3_run0 0 0 4 7 (-76686952312163) false).map Grid.toRows)
private def box13175_1_gram3_left : Option (Grid 12) := box13175_1_gram3_leftRows.map Grid.ofRows
private theorem box13175_1_gram3_left_eq : splitChild? row13175Orientation.signs box13175_1_gram3_run0 0 0 4 7 (-76686952312163) false = box13175_1_gram3_left := by decide +kernel

private def box13175_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram3_run0 0 0 4 7 (-76686952312163) true).map Grid.toRows)
private def box13175_1_gram3_right : Option (Grid 12) := box13175_1_gram3_rightRows.map Grid.ofRows
private theorem box13175_1_gram3_right_eq : splitChild? row13175Orientation.signs box13175_1_gram3_run0 0 0 4 7 (-76686952312163) true = box13175_1_gram3_right := by decide +kernel

private def box13175_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram3_left.bind (run row13175Orientation.signs 3 0xa5b754b7ba74))).map Grid.toRows)
private def box13175_1_gram4_run0 : Option (Grid 12) := box13175_1_gram4_run0Rows.map Grid.ofRows
private theorem box13175_1_gram4_run0_eq : (box13175_1_gram3_left.bind (run row13175Orientation.signs 3 0xa5b754b7ba74)) = box13175_1_gram4_run0 := by decide +kernel

private theorem box13175_1_gram4_run : box13175_1_gram3_left.bind (run row13175Orientation.signs 3 0xa5b754b7ba74) = box13175_1_gram4_run0 :=
  box13175_1_gram4_run0_eq

private def box13175_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram4_run0 0 0 3 4 (48895672179647) false).map Grid.toRows)
private def box13175_1_gram4_left : Option (Grid 12) := box13175_1_gram4_leftRows.map Grid.ofRows
private theorem box13175_1_gram4_left_eq : splitChild? row13175Orientation.signs box13175_1_gram4_run0 0 0 3 4 (48895672179647) false = box13175_1_gram4_left := by decide +kernel

private def box13175_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_1_gram4_run0 0 0 3 4 (48895672179647) true).map Grid.toRows)
private def box13175_1_gram4_right : Option (Grid 12) := box13175_1_gram4_rightRows.map Grid.ofRows
private theorem box13175_1_gram4_right_eq : splitChild? row13175Orientation.signs box13175_1_gram4_run0 0 0 3 4 (48895672179647) true = box13175_1_gram4_right := by decide +kernel

private def box13175_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram4_left.bind (run row13175Orientation.signs 32 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785a27192714251217093b8a154a973b94397439543914351439043704393b853b89785b8755174a35470548753b9439543504393b851b45374b183b94381434031))).map Grid.toRows)
private def box13175_1_gram5_run0 : Option (Grid 12) := box13175_1_gram5_run0Rows.map Grid.ofRows
private theorem box13175_1_gram5_run0_eq : (box13175_1_gram4_left.bind (run row13175Orientation.signs 32 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785a27192714251217093b8a154a973b94397439543914351439043704393b853b89785b8755174a35470548753b9439543504393b851b45374b183b94381434031)) = box13175_1_gram5_run0 := by decide +kernel

private def box13175_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram5_run0.bind (run row13175Orientation.signs 32 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785))).map Grid.toRows)
private def box13175_1_gram5_run32 : Option (Grid 12) := box13175_1_gram5_run32Rows.map Grid.ofRows
private theorem box13175_1_gram5_run32_eq : (box13175_1_gram5_run0.bind (run row13175Orientation.signs 32 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785)) = box13175_1_gram5_run32 := by decide +kernel

private def box13175_1_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram5_run32.bind (run row13175Orientation.signs 2 0xa291a971))).map Grid.toRows)
private def box13175_1_gram5_run64 : Option (Grid 12) := box13175_1_gram5_run64Rows.map Grid.ofRows
private theorem box13175_1_gram5_run64_eq : (box13175_1_gram5_run32.bind (run row13175Orientation.signs 2 0xa291a971)) = box13175_1_gram5_run64 := by decide +kernel

private theorem box13175_1_gram5_run : box13175_1_gram4_left.bind (run row13175Orientation.signs 66 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785a27192714251217093b8a154a973b94397439543914351439043704393b853b89785b8755174a35470548753b9439543504393b851b45374b183b94381434031) = box13175_1_gram5_run64 :=
  run_from_eq row13175Orientation.signs 32 34 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785a27192714251217093b8a154a973b94397439543914351439043704393b853b89785b8755174a35470548753b9439543504393b851b45374b183b94381434031 box13175_1_gram5_run0_eq (run_from_eq row13175Orientation.signs 32 2 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785 box13175_1_gram5_run32_eq (box13175_1_gram5_run64_eq))

def box13175_1_gram5 : Tree 12 := .close 66 0xa291a971a271924197219170423021309720321092a6a29672b52174b254a25472543254b293429370939072a9629052a2719271427121303210329792a642a6a2969785a27192714251217093b8a154a973b94397439543914351439043704393b853b89785b8755174a35470548753b9439543504393b851b45374b183b94381434031
private theorem box13175_1_gram5_checked : box13175_1_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box13175_1_gram5_run (by decide +kernel)

private def box13175_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram4_right.bind (run row13175Orientation.signs 24 0x312032a721a7a296a394a9b3a3723240421042a7a2969271213097a4a94032404210a0549743914390435043a0414031))).map Grid.toRows)
private def box13175_1_gram6_run0 : Option (Grid 12) := box13175_1_gram6_run0Rows.map Grid.ofRows
private theorem box13175_1_gram6_run0_eq : (box13175_1_gram4_right.bind (run row13175Orientation.signs 24 0x312032a721a7a296a394a9b3a3723240421042a7a2969271213097a4a94032404210a0549743914390435043a0414031)) = box13175_1_gram6_run0 := by decide +kernel

private theorem box13175_1_gram6_run : box13175_1_gram4_right.bind (run row13175Orientation.signs 24 0x312032a721a7a296a394a9b3a3723240421042a7a2969271213097a4a94032404210a0549743914390435043a0414031) = box13175_1_gram6_run0 :=
  box13175_1_gram6_run0_eq

def box13175_1_gram6 : Tree 12 := .close 24 0x312032a721a7a296a394a9b3a3723240421042a7a2969271213097a4a94032404210a0549743914390435043a0414031
private theorem box13175_1_gram6_checked : box13175_1_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box13175_1_gram6_run (by decide +kernel)

def box13175_1_gram4 : Tree 12 := .split 3 0xa5b754b7ba74 3 4 (48895672179647) box13175_1_gram5 box13175_1_gram6
private theorem box13175_1_gram4_checked : box13175_1_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_1_gram4_run box13175_1_gram4_left_eq box13175_1_gram4_right_eq box13175_1_gram5_checked box13175_1_gram6_checked

private def box13175_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram3_right.bind (run row13175Orientation.signs 32 0xa296a98595a4a894a9629271a251217097437043403192a6a985a875847543759174705495b3a873875397435043a25193b853b89785b8755174a35495b38753a5b751a751b4537454a7b1a7ba74))).map Grid.toRows)
private def box13175_1_gram7_run0 : Option (Grid 12) := box13175_1_gram7_run0Rows.map Grid.ofRows
private theorem box13175_1_gram7_run0_eq : (box13175_1_gram3_right.bind (run row13175Orientation.signs 32 0xa296a98595a4a894a9629271a251217097437043403192a6a985a875847543759174705495b3a873875397435043a25193b853b89785b8755174a35495b38753a5b751a751b4537454a7b1a7ba74)) = box13175_1_gram7_run0 := by decide +kernel

private def box13175_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram7_run0.bind (run row13175Orientation.signs 7 0xa296a98595a4a894a9629271a251))).map Grid.toRows)
private def box13175_1_gram7_run32 : Option (Grid 12) := box13175_1_gram7_run32Rows.map Grid.ofRows
private theorem box13175_1_gram7_run32_eq : (box13175_1_gram7_run0.bind (run row13175Orientation.signs 7 0xa296a98595a4a894a9629271a251)) = box13175_1_gram7_run32 := by decide +kernel

private theorem box13175_1_gram7_run : box13175_1_gram3_right.bind (run row13175Orientation.signs 39 0xa296a98595a4a894a9629271a251217097437043403192a6a985a875847543759174705495b3a873875397435043a25193b853b89785b8755174a35495b38753a5b751a751b4537454a7b1a7ba74) = box13175_1_gram7_run32 :=
  run_from_eq row13175Orientation.signs 32 7 0xa296a98595a4a894a9629271a251217097437043403192a6a985a875847543759174705495b3a873875397435043a25193b853b89785b8755174a35495b38753a5b751a751b4537454a7b1a7ba74 box13175_1_gram7_run0_eq (box13175_1_gram7_run32_eq)

def box13175_1_gram7 : Tree 12 := .close 39 0xa296a98595a4a894a9629271a251217097437043403192a6a985a875847543759174705495b3a873875397435043a25193b853b89785b8755174a35495b38753a5b751a751b4537454a7b1a7ba74
private theorem box13175_1_gram7_checked : box13175_1_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box13175_1_gram7_run (by decide +kernel)

def box13175_1_gram3 : Tree 12 := .split 2 0x84934031 4 7 (-76686952312163) box13175_1_gram4 box13175_1_gram7
private theorem box13175_1_gram3_checked : box13175_1_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_1_gram3_run box13175_1_gram3_left_eq box13175_1_gram3_right_eq box13175_1_gram4_checked box13175_1_gram7_checked

private def box13175_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_1_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a5a254429354a2a271423132402130431042103210b2a742a721a7a29692714031a9404310a0b497a4b094a9b397439143b043904340314310a3944031))).map Grid.toRows)
private def box13175_1_gram8_run0 : Option (Grid 12) := box13175_1_gram8_run0Rows.map Grid.ofRows
private theorem box13175_1_gram8_run0_eq : (box13175_1_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a5a254429354a2a271423132402130431042103210b2a742a721a7a29692714031a9404310a0b497a4b094a9b397439143b043904340314310a3944031)) = box13175_1_gram8_run0 := by decide +kernel

private theorem box13175_1_gram8_run : box13175_1_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a5a254429354a2a271423132402130431042103210b2a742a721a7a29692714031a9404310a0b497a4b094a9b397439143b043904340314310a3944031) = box13175_1_gram8_run0 :=
  box13175_1_gram8_run0_eq

def box13175_1_gram8 : Tree 12 := .close 32 0x42b542a5a254429354a2a271423132402130431042103210b2a742a721a7a29692714031a9404310a0b497a4b094a9b397439143b043904340314310a3944031
private theorem box13175_1_gram8_checked : box13175_1_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_1_gram8_run (by decide +kernel)

def box13175_1_gram2 : Tree 12 := .split 9 0x74a554b774a5ba7454b774a554b774a554b7 3 4 (83110610129655) box13175_1_gram3 box13175_1_gram8
private theorem box13175_1_gram2_checked : box13175_1_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_1_gram2_run box13175_1_gram2_left_eq box13175_1_gram2_right_eq box13175_1_gram3_checked box13175_1_gram8_checked

def box13175_1_gram0 : Tree 12 := .split 8 0x9083213043b993b853b842a6a2763270 4 7 (-115689487621962) box13175_1_gram1 box13175_1_gram2
private theorem box13175_1_gram0_checked : box13175_1_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_1_start = true :=
  Tree.checkToFrom_split_eq box13175_1_gram0_run box13175_1_gram0_left_eq box13175_1_gram0_right_eq box13175_1_gram1_checked box13175_1_gram2_checked

def box13175_1 : CoherenceTree 12 := .box box13175_1_gram0

theorem box13175_1_checked : box13175_1.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box13175_1_gram0)
    box13175_1_start_eq box13175_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
