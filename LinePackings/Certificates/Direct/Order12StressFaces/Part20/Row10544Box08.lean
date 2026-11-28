module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10544_8_start : Option (Grid 12) := box10544_8_startRows.map Grid.ofRows
private theorem box10544_8_start_eq : (some (angleStart row10544Pattern row10544Cuts (206743370393976, 207112806300908))) = box10544_8_start := by decide +kernel

private def box10544_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_start.bind (run row10544Orientation.signs 17 0x4031213043103210b2652130321021303210903140312130321082b6908365b24391))).map Grid.toRows)
private def box10544_8_gram0_run0 : Option (Grid 12) := box10544_8_gram0_run0Rows.map Grid.ofRows
private theorem box10544_8_gram0_run0_eq : (box10544_8_start.bind (run row10544Orientation.signs 17 0x4031213043103210b2652130321021303210903140312130321082b6908365b24391)) = box10544_8_gram0_run0 := by decide +kernel

private theorem box10544_8_gram0_run : box10544_8_start.bind (run row10544Orientation.signs 17 0x4031213043103210b2652130321021303210903140312130321082b6908365b24391) = box10544_8_gram0_run0 :=
  box10544_8_gram0_run0_eq

private def box10544_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram0_run0 0 0 7 8 (116604320289673) false).map Grid.toRows)
private def box10544_8_gram0_left : Option (Grid 12) := box10544_8_gram0_leftRows.map Grid.ofRows
private theorem box10544_8_gram0_left_eq : splitChild? row10544Orientation.signs box10544_8_gram0_run0 0 0 7 8 (116604320289673) false = box10544_8_gram0_left := by decide +kernel

private def box10544_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram0_run0 0 0 7 8 (116604320289673) true).map Grid.toRows)
private def box10544_8_gram0_right : Option (Grid 12) := box10544_8_gram0_rightRows.map Grid.ofRows
private theorem box10544_8_gram0_right_eq : splitChild? row10544Orientation.signs box10544_8_gram0_run0 0 0 7 8 (116604320289673) true = box10544_8_gram0_right := by decide +kernel

private def box10544_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram0_left.bind (run row10544Orientation.signs 12 0x814343104031431064984031431086b94031431040314310))).map Grid.toRows)
private def box10544_8_gram1_run0 : Option (Grid 12) := box10544_8_gram1_run0Rows.map Grid.ofRows
private theorem box10544_8_gram1_run0_eq : (box10544_8_gram0_left.bind (run row10544Orientation.signs 12 0x814343104031431064984031431086b94031431040314310)) = box10544_8_gram1_run0 := by decide +kernel

private theorem box10544_8_gram1_run : box10544_8_gram0_left.bind (run row10544Orientation.signs 12 0x814343104031431064984031431086b94031431040314310) = box10544_8_gram1_run0 :=
  box10544_8_gram1_run0_eq

private def box10544_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram1_run0 0 0 4 7 (-100083827179892) false).map Grid.toRows)
private def box10544_8_gram1_left : Option (Grid 12) := box10544_8_gram1_leftRows.map Grid.ofRows
private theorem box10544_8_gram1_left_eq : splitChild? row10544Orientation.signs box10544_8_gram1_run0 0 0 4 7 (-100083827179892) false = box10544_8_gram1_left := by decide +kernel

private def box10544_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram1_run0 0 0 4 7 (-100083827179892) true).map Grid.toRows)
private def box10544_8_gram1_right : Option (Grid 12) := box10544_8_gram1_rightRows.map Grid.ofRows
private theorem box10544_8_gram1_right_eq : splitChild? row10544Orientation.signs box10544_8_gram1_run0 0 0 4 7 (-100083827179892) true = box10544_8_gram1_right := by decide +kernel

private theorem box10544_8_gram2_run : box10544_8_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_8_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_8_gram1_left

private def box10544_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram1_left 0 0 7 8 (71579279943797) false).map Grid.toRows)
private def box10544_8_gram2_left : Option (Grid 12) := box10544_8_gram2_leftRows.map Grid.ofRows
private theorem box10544_8_gram2_left_eq : splitChild? row10544Orientation.signs box10544_8_gram1_left 0 0 7 8 (71579279943797) false = box10544_8_gram2_left := by decide +kernel

private def box10544_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram1_left 0 0 7 8 (71579279943797) true).map Grid.toRows)
private def box10544_8_gram2_right : Option (Grid 12) := box10544_8_gram2_rightRows.map Grid.ofRows
private theorem box10544_8_gram2_right_eq : splitChild? row10544Orientation.signs box10544_8_gram1_left 0 0 7 8 (71579279943797) true = box10544_8_gram2_right := by decide +kernel

private def box10544_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram2_left.bind (run row10544Orientation.signs 22 0x9062923121303210219661b492b1b9616498b98661b4869464b061b0b48060b4b183b0736120b38770838173))).map Grid.toRows)
private def box10544_8_gram3_run0 : Option (Grid 12) := box10544_8_gram3_run0Rows.map Grid.ofRows
private theorem box10544_8_gram3_run0_eq : (box10544_8_gram2_left.bind (run row10544Orientation.signs 22 0x9062923121303210219661b492b1b9616498b98661b4869464b061b0b48060b4b183b0736120b38770838173)) = box10544_8_gram3_run0 := by decide +kernel

private theorem box10544_8_gram3_run : box10544_8_gram2_left.bind (run row10544Orientation.signs 22 0x9062923121303210219661b492b1b9616498b98661b4869464b061b0b48060b4b183b0736120b38770838173) = box10544_8_gram3_run0 :=
  box10544_8_gram3_run0_eq

def box10544_8_gram3 : Tree 12 := .close 22 0x9062923121303210219661b492b1b9616498b98661b4869464b061b0b48060b4b183b0736120b38770838173
private theorem box10544_8_gram3_checked : box10544_8_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram3_run (by decide +kernel)

private def box10544_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram2_right.bind (run row10544Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10544_8_gram4_run0 : Option (Grid 12) := box10544_8_gram4_run0Rows.map Grid.ofRows
private theorem box10544_8_gram4_run0_eq : (box10544_8_gram2_right.bind (run row10544Orientation.signs 1 0x6487)) = box10544_8_gram4_run0 := by decide +kernel

private theorem box10544_8_gram4_run : box10544_8_gram2_right.bind (run row10544Orientation.signs 1 0x6487) = box10544_8_gram4_run0 :=
  box10544_8_gram4_run0_eq

private def box10544_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram4_run0 0 0 4 7 (-132977671346080) false).map Grid.toRows)
private def box10544_8_gram4_left : Option (Grid 12) := box10544_8_gram4_leftRows.map Grid.ofRows
private theorem box10544_8_gram4_left_eq : splitChild? row10544Orientation.signs box10544_8_gram4_run0 0 0 4 7 (-132977671346080) false = box10544_8_gram4_left := by decide +kernel

private def box10544_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram4_run0 0 0 4 7 (-132977671346080) true).map Grid.toRows)
private def box10544_8_gram4_right : Option (Grid 12) := box10544_8_gram4_rightRows.map Grid.ofRows
private theorem box10544_8_gram4_right_eq : splitChild? row10544Orientation.signs box10544_8_gram4_run0 0 0 4 7 (-132977671346080) true = box10544_8_gram4_right := by decide +kernel

private def box10544_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram4_left.bind (run row10544Orientation.signs 1 0x8074))).map Grid.toRows)
private def box10544_8_gram5_run0 : Option (Grid 12) := box10544_8_gram5_run0Rows.map Grid.ofRows
private theorem box10544_8_gram5_run0_eq : (box10544_8_gram4_left.bind (run row10544Orientation.signs 1 0x8074)) = box10544_8_gram5_run0 := by decide +kernel

private theorem box10544_8_gram5_run : box10544_8_gram4_left.bind (run row10544Orientation.signs 1 0x8074) = box10544_8_gram5_run0 :=
  box10544_8_gram5_run0_eq

def box10544_8_gram5 : Tree 12 := .close 1 0x8074
private theorem box10544_8_gram5_checked : box10544_8_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram5_run (by decide +kernel)

private def box10544_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram4_right.bind (run row10544Orientation.signs 12 0x649886946498869464988694a04164988694a194a9749784))).map Grid.toRows)
private def box10544_8_gram6_run0 : Option (Grid 12) := box10544_8_gram6_run0Rows.map Grid.ofRows
private theorem box10544_8_gram6_run0_eq : (box10544_8_gram4_right.bind (run row10544Orientation.signs 12 0x649886946498869464988694a04164988694a194a9749784)) = box10544_8_gram6_run0 := by decide +kernel

private theorem box10544_8_gram6_run : box10544_8_gram4_right.bind (run row10544Orientation.signs 12 0x649886946498869464988694a04164988694a194a9749784) = box10544_8_gram6_run0 :=
  box10544_8_gram6_run0_eq

private def box10544_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram6_run0 0 0 7 8 (94091800116735) false).map Grid.toRows)
private def box10544_8_gram6_left : Option (Grid 12) := box10544_8_gram6_leftRows.map Grid.ofRows
private theorem box10544_8_gram6_left_eq : splitChild? row10544Orientation.signs box10544_8_gram6_run0 0 0 7 8 (94091800116735) false = box10544_8_gram6_left := by decide +kernel

private def box10544_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram6_run0 0 0 7 8 (94091800116735) true).map Grid.toRows)
private def box10544_8_gram6_right : Option (Grid 12) := box10544_8_gram6_rightRows.map Grid.ofRows
private theorem box10544_8_gram6_right_eq : splitChild? row10544Orientation.signs box10544_8_gram6_run0 0 0 7 8 (94091800116735) true = box10544_8_gram6_right := by decide +kernel

private def box10544_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram6_left.bind (run row10544Orientation.signs 22 0x649886946498869464988694649886946498869464988694649842b68694b1836498a6876487b38786947083))).map Grid.toRows)
private def box10544_8_gram7_run0 : Option (Grid 12) := box10544_8_gram7_run0Rows.map Grid.ofRows
private theorem box10544_8_gram7_run0_eq : (box10544_8_gram6_left.bind (run row10544Orientation.signs 22 0x649886946498869464988694649886946498869464988694649842b68694b1836498a6876487b38786947083)) = box10544_8_gram7_run0 := by decide +kernel

private theorem box10544_8_gram7_run : box10544_8_gram6_left.bind (run row10544Orientation.signs 22 0x649886946498869464988694649886946498869464988694649842b68694b1836498a6876487b38786947083) = box10544_8_gram7_run0 :=
  box10544_8_gram7_run0_eq

private def box10544_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram7_run0 0 0 4 7 (-116530749262986) false).map Grid.toRows)
private def box10544_8_gram7_left : Option (Grid 12) := box10544_8_gram7_leftRows.map Grid.ofRows
private theorem box10544_8_gram7_left_eq : splitChild? row10544Orientation.signs box10544_8_gram7_run0 0 0 4 7 (-116530749262986) false = box10544_8_gram7_left := by decide +kernel

private def box10544_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram7_run0 0 0 4 7 (-116530749262986) true).map Grid.toRows)
private def box10544_8_gram7_right : Option (Grid 12) := box10544_8_gram7_rightRows.map Grid.ofRows
private theorem box10544_8_gram7_right_eq : splitChild? row10544Orientation.signs box10544_8_gram7_run0 0 0 4 7 (-116530749262986) true = box10544_8_gram7_right := by decide +kernel

private def box10544_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram7_left.bind (run row10544Orientation.signs 14 0x72919271972121707260713060877086978491847084608486748174))).map Grid.toRows)
private def box10544_8_gram8_run0 : Option (Grid 12) := box10544_8_gram8_run0Rows.map Grid.ofRows
private theorem box10544_8_gram8_run0_eq : (box10544_8_gram7_left.bind (run row10544Orientation.signs 14 0x72919271972121707260713060877086978491847084608486748174)) = box10544_8_gram8_run0 := by decide +kernel

private theorem box10544_8_gram8_run : box10544_8_gram7_left.bind (run row10544Orientation.signs 14 0x72919271972121707260713060877086978491847084608486748174) = box10544_8_gram8_run0 :=
  box10544_8_gram8_run0_eq

def box10544_8_gram8 : Tree 12 := .close 14 0x72919271972121707260713060877086978491847084608486748174
private theorem box10544_8_gram8_checked : box10544_8_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram8_run (by decide +kernel)

private def box10544_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram7_right.bind (run row10544Orientation.signs 19 0x42966184608492b14031613063b880a37183b94343914387b986a08691846084a674b1748174))).map Grid.toRows)
private def box10544_8_gram9_run0 : Option (Grid 12) := box10544_8_gram9_run0Rows.map Grid.ofRows
private theorem box10544_8_gram9_run0_eq : (box10544_8_gram7_right.bind (run row10544Orientation.signs 19 0x42966184608492b14031613063b880a37183b94343914387b986a08691846084a674b1748174)) = box10544_8_gram9_run0 := by decide +kernel

private theorem box10544_8_gram9_run : box10544_8_gram7_right.bind (run row10544Orientation.signs 19 0x42966184608492b14031613063b880a37183b94343914387b986a08691846084a674b1748174) = box10544_8_gram9_run0 :=
  box10544_8_gram9_run0_eq

private def box10544_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram9_run0 0 0 7 8 (82835540030266) false).map Grid.toRows)
private def box10544_8_gram9_left : Option (Grid 12) := box10544_8_gram9_leftRows.map Grid.ofRows
private theorem box10544_8_gram9_left_eq : splitChild? row10544Orientation.signs box10544_8_gram9_run0 0 0 7 8 (82835540030266) false = box10544_8_gram9_left := by decide +kernel

private def box10544_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram9_run0 0 0 7 8 (82835540030266) true).map Grid.toRows)
private def box10544_8_gram9_right : Option (Grid 12) := box10544_8_gram9_rightRows.map Grid.ofRows
private theorem box10544_8_gram9_right_eq : splitChild? row10544Orientation.signs box10544_8_gram9_run0 0 0 7 8 (82835540030266) true = box10544_8_gram9_right := by decide +kernel

private def box10544_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram9_left.bind (run row10544Orientation.signs 11 0x40988094906292717261613021306387729697843240))).map Grid.toRows)
private def box10544_8_gram10_run0 : Option (Grid 12) := box10544_8_gram10_run0Rows.map Grid.ofRows
private theorem box10544_8_gram10_run0_eq : (box10544_8_gram9_left.bind (run row10544Orientation.signs 11 0x40988094906292717261613021306387729697843240)) = box10544_8_gram10_run0 := by decide +kernel

private theorem box10544_8_gram10_run : box10544_8_gram9_left.bind (run row10544Orientation.signs 11 0x40988094906292717261613021306387729697843240) = box10544_8_gram10_run0 :=
  box10544_8_gram10_run0_eq

def box10544_8_gram10 : Tree 12 := .close 11 0x40988094906292717261613021306387729697843240
private theorem box10544_8_gram10_checked : box10544_8_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram10_run (by decide +kernel)

private def box10544_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram9_right.bind (run row10544Orientation.signs 17 0x906292717261903172606130213070a86387a0869784918461848674817471833240))).map Grid.toRows)
private def box10544_8_gram11_run0 : Option (Grid 12) := box10544_8_gram11_run0Rows.map Grid.ofRows
private theorem box10544_8_gram11_run0_eq : (box10544_8_gram9_right.bind (run row10544Orientation.signs 17 0x906292717261903172606130213070a86387a0869784918461848674817471833240)) = box10544_8_gram11_run0 := by decide +kernel

private theorem box10544_8_gram11_run : box10544_8_gram9_right.bind (run row10544Orientation.signs 17 0x906292717261903172606130213070a86387a0869784918461848674817471833240) = box10544_8_gram11_run0 :=
  box10544_8_gram11_run0_eq

def box10544_8_gram11 : Tree 12 := .close 17 0x906292717261903172606130213070a86387a0869784918461848674817471833240
private theorem box10544_8_gram11_checked : box10544_8_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram11_run (by decide +kernel)

def box10544_8_gram9 : Tree 12 := .split 19 0x42966184608492b14031613063b880a37183b94343914387b986a08691846084a674b1748174 7 8 (82835540030266) box10544_8_gram10 box10544_8_gram11
private theorem box10544_8_gram9_checked : box10544_8_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram9_run box10544_8_gram9_left_eq box10544_8_gram9_right_eq box10544_8_gram10_checked box10544_8_gram11_checked

def box10544_8_gram7 : Tree 12 := .split 22 0x649886946498869464988694649886946498869464988694649842b68694b1836498a6876487b38786947083 4 7 (-116530749262986) box10544_8_gram8 box10544_8_gram9
private theorem box10544_8_gram7_checked : box10544_8_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box10544_8_gram7_run box10544_8_gram7_left_eq box10544_8_gram7_right_eq box10544_8_gram8_checked box10544_8_gram9_checked

private def box10544_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674))).map Grid.toRows)
private def box10544_8_gram12_run0 : Option (Grid 12) := box10544_8_gram12_run0Rows.map Grid.ofRows
private theorem box10544_8_gram12_run0_eq : (box10544_8_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674)) = box10544_8_gram12_run0 := by decide +kernel

private theorem box10544_8_gram12_run : box10544_8_gram6_right.bind (run row10544Orientation.signs 3 0x649864878674) = box10544_8_gram12_run0 :=
  box10544_8_gram12_run0_eq

def box10544_8_gram12 : Tree 12 := .close 3 0x649864878674
private theorem box10544_8_gram12_checked : box10544_8_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram12_run (by decide +kernel)

def box10544_8_gram6 : Tree 12 := .split 12 0x649886946498869464988694a04164988694a194a9749784 7 8 (94091800116735) box10544_8_gram7 box10544_8_gram12
private theorem box10544_8_gram6_checked : box10544_8_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram6_run box10544_8_gram6_left_eq box10544_8_gram6_right_eq box10544_8_gram7_checked box10544_8_gram12_checked

def box10544_8_gram4 : Tree 12 := .split 1 0x6487 4 7 (-132977671346080) box10544_8_gram5 box10544_8_gram6
private theorem box10544_8_gram4_checked : box10544_8_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram4_run box10544_8_gram4_left_eq box10544_8_gram4_right_eq box10544_8_gram5_checked box10544_8_gram6_checked

def box10544_8_gram2 : Tree 12 := .split 0 0x0 7 8 (71579279943797) box10544_8_gram3 box10544_8_gram4
private theorem box10544_8_gram2_checked : box10544_8_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_8_gram2_run box10544_8_gram2_left_eq box10544_8_gram2_right_eq box10544_8_gram3_checked box10544_8_gram4_checked

private theorem box10544_8_gram13_run : box10544_8_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_8_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_8_gram1_right

private def box10544_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram1_right 0 0 7 8 (71579279943797) false).map Grid.toRows)
private def box10544_8_gram13_left : Option (Grid 12) := box10544_8_gram13_leftRows.map Grid.ofRows
private theorem box10544_8_gram13_left_eq : splitChild? row10544Orientation.signs box10544_8_gram1_right 0 0 7 8 (71579279943797) false = box10544_8_gram13_left := by decide +kernel

private def box10544_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram1_right 0 0 7 8 (71579279943797) true).map Grid.toRows)
private def box10544_8_gram13_right : Option (Grid 12) := box10544_8_gram13_rightRows.map Grid.ofRows
private theorem box10544_8_gram13_right_eq : splitChild? row10544Orientation.signs box10544_8_gram1_right 0 0 7 8 (71579279943797) true = box10544_8_gram13_right := by decide +kernel

private def box10544_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram13_left.bind (run row10544Orientation.signs 19 0x9487978487b3976161b061b497b364b061b0b480b38760b487b3b183b073b943b38770838173))).map Grid.toRows)
private def box10544_8_gram14_run0 : Option (Grid 12) := box10544_8_gram14_run0Rows.map Grid.ofRows
private theorem box10544_8_gram14_run0_eq : (box10544_8_gram13_left.bind (run row10544Orientation.signs 19 0x9487978487b3976161b061b497b364b061b0b480b38760b487b3b183b073b943b38770838173)) = box10544_8_gram14_run0 := by decide +kernel

private theorem box10544_8_gram14_run : box10544_8_gram13_left.bind (run row10544Orientation.signs 19 0x9487978487b3976161b061b497b364b061b0b480b38760b487b3b183b073b943b38770838173) = box10544_8_gram14_run0 :=
  box10544_8_gram14_run0_eq

def box10544_8_gram14 : Tree 12 := .close 19 0x9487978487b3976161b061b497b364b061b0b480b38760b487b3b183b073b943b38770838173
private theorem box10544_8_gram14_checked : box10544_8_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram14_run (by decide +kernel)

private def box10544_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram13_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_8_gram15_run0 : Option (Grid 12) := box10544_8_gram15_run0Rows.map Grid.ofRows
private theorem box10544_8_gram15_run0_eq : (box10544_8_gram13_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_8_gram15_run0 := by decide +kernel

private theorem box10544_8_gram15_run : box10544_8_gram13_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_8_gram15_run0 :=
  box10544_8_gram15_run0_eq

private def box10544_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram15_run0 0 0 4 7 (-61157430788992) false).map Grid.toRows)
private def box10544_8_gram15_left : Option (Grid 12) := box10544_8_gram15_leftRows.map Grid.ofRows
private theorem box10544_8_gram15_left_eq : splitChild? row10544Orientation.signs box10544_8_gram15_run0 0 0 4 7 (-61157430788992) false = box10544_8_gram15_left := by decide +kernel

private def box10544_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram15_run0 0 0 4 7 (-61157430788992) true).map Grid.toRows)
private def box10544_8_gram15_right : Option (Grid 12) := box10544_8_gram15_rightRows.map Grid.ofRows
private theorem box10544_8_gram15_right_eq : splitChild? row10544Orientation.signs box10544_8_gram15_run0 0 0 4 7 (-61157430788992) true = box10544_8_gram15_right := by decide +kernel

private theorem box10544_8_gram16_run : box10544_8_gram15_left.bind (run row10544Orientation.signs 0 0x0) = box10544_8_gram15_left :=
  run_from_zero row10544Orientation.signs 0 box10544_8_gram15_left

private def box10544_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram15_left 0 0 7 8 (94091800116735) false).map Grid.toRows)
private def box10544_8_gram16_left : Option (Grid 12) := box10544_8_gram16_leftRows.map Grid.ofRows
private theorem box10544_8_gram16_left_eq : splitChild? row10544Orientation.signs box10544_8_gram15_left 0 0 7 8 (94091800116735) false = box10544_8_gram16_left := by decide +kernel

private def box10544_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram15_left 0 0 7 8 (94091800116735) true).map Grid.toRows)
private def box10544_8_gram16_right : Option (Grid 12) := box10544_8_gram16_rightRows.map Grid.ofRows
private theorem box10544_8_gram16_right_eq : splitChild? row10544Orientation.signs box10544_8_gram15_left 0 0 7 8 (94091800116735) true = box10544_8_gram16_right := by decide +kernel

private def box10544_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram16_left.bind (run row10544Orientation.signs 3 0xb073b3877083))).map Grid.toRows)
private def box10544_8_gram17_run0 : Option (Grid 12) := box10544_8_gram17_run0Rows.map Grid.ofRows
private theorem box10544_8_gram17_run0_eq : (box10544_8_gram16_left.bind (run row10544Orientation.signs 3 0xb073b3877083)) = box10544_8_gram17_run0 := by decide +kernel

private theorem box10544_8_gram17_run : box10544_8_gram16_left.bind (run row10544Orientation.signs 3 0xb073b3877083) = box10544_8_gram17_run0 :=
  box10544_8_gram17_run0_eq

private def box10544_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram17_run0 0 0 4 7 (-80620628984442) false).map Grid.toRows)
private def box10544_8_gram17_left : Option (Grid 12) := box10544_8_gram17_leftRows.map Grid.ofRows
private theorem box10544_8_gram17_left_eq : splitChild? row10544Orientation.signs box10544_8_gram17_run0 0 0 4 7 (-80620628984442) false = box10544_8_gram17_left := by decide +kernel

private def box10544_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram17_run0 0 0 4 7 (-80620628984442) true).map Grid.toRows)
private def box10544_8_gram17_right : Option (Grid 12) := box10544_8_gram17_rightRows.map Grid.ofRows
private theorem box10544_8_gram17_right_eq : splitChild? row10544Orientation.signs box10544_8_gram17_run0 0 0 4 7 (-80620628984442) true = box10544_8_gram17_right := by decide +kernel

private def box10544_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram17_left.bind (run row10544Orientation.signs 1 0xba83))).map Grid.toRows)
private def box10544_8_gram18_run0 : Option (Grid 12) := box10544_8_gram18_run0Rows.map Grid.ofRows
private theorem box10544_8_gram18_run0_eq : (box10544_8_gram17_left.bind (run row10544Orientation.signs 1 0xba83)) = box10544_8_gram18_run0 := by decide +kernel

private theorem box10544_8_gram18_run : box10544_8_gram17_left.bind (run row10544Orientation.signs 1 0xba83) = box10544_8_gram18_run0 :=
  box10544_8_gram18_run0_eq

private def box10544_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram18_run0 0 0 7 8 (82835540030266) false).map Grid.toRows)
private def box10544_8_gram18_left : Option (Grid 12) := box10544_8_gram18_leftRows.map Grid.ofRows
private theorem box10544_8_gram18_left_eq : splitChild? row10544Orientation.signs box10544_8_gram18_run0 0 0 7 8 (82835540030266) false = box10544_8_gram18_left := by decide +kernel

private def box10544_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram18_run0 0 0 7 8 (82835540030266) true).map Grid.toRows)
private def box10544_8_gram18_right : Option (Grid 12) := box10544_8_gram18_rightRows.map Grid.ofRows
private theorem box10544_8_gram18_right_eq : splitChild? row10544Orientation.signs box10544_8_gram18_run0 0 0 7 8 (82835540030266) true = box10544_8_gram18_right := by decide +kernel

private def box10544_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram18_left.bind (run row10544Orientation.signs 17 0x9760973060877096907660b486949084b073403164b06497b487b387438797847083))).map Grid.toRows)
private def box10544_8_gram19_run0 : Option (Grid 12) := box10544_8_gram19_run0Rows.map Grid.ofRows
private theorem box10544_8_gram19_run0_eq : (box10544_8_gram18_left.bind (run row10544Orientation.signs 17 0x9760973060877096907660b486949084b073403164b06497b487b387438797847083)) = box10544_8_gram19_run0 := by decide +kernel

private theorem box10544_8_gram19_run : box10544_8_gram18_left.bind (run row10544Orientation.signs 17 0x9760973060877096907660b486949084b073403164b06497b487b387438797847083) = box10544_8_gram19_run0 :=
  box10544_8_gram19_run0_eq

def box10544_8_gram19 : Tree 12 := .close 17 0x9760973060877096907660b486949084b073403164b06497b487b387438797847083
private theorem box10544_8_gram19_checked : box10544_8_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram19_run (by decide +kernel)

private def box10544_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram18_right.bind (run row10544Orientation.signs 20 0x319090629271729660b49271649872968694927164b093a8a97472a3b073a3b7ba87b3879784a874))).map Grid.toRows)
private def box10544_8_gram20_run0 : Option (Grid 12) := box10544_8_gram20_run0Rows.map Grid.ofRows
private theorem box10544_8_gram20_run0_eq : (box10544_8_gram18_right.bind (run row10544Orientation.signs 20 0x319090629271729660b49271649872968694927164b093a8a97472a3b073a3b7ba87b3879784a874)) = box10544_8_gram20_run0 := by decide +kernel

private theorem box10544_8_gram20_run : box10544_8_gram18_right.bind (run row10544Orientation.signs 20 0x319090629271729660b49271649872968694927164b093a8a97472a3b073a3b7ba87b3879784a874) = box10544_8_gram20_run0 :=
  box10544_8_gram20_run0_eq

def box10544_8_gram20 : Tree 12 := .close 20 0x319090629271729660b49271649872968694927164b093a8a97472a3b073a3b7ba87b3879784a874
private theorem box10544_8_gram20_checked : box10544_8_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram20_run (by decide +kernel)

def box10544_8_gram18 : Tree 12 := .split 1 0xba83 7 8 (82835540030266) box10544_8_gram19 box10544_8_gram20
private theorem box10544_8_gram18_checked : box10544_8_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box10544_8_gram18_run box10544_8_gram18_left_eq box10544_8_gram18_right_eq box10544_8_gram19_checked box10544_8_gram20_checked

private def box10544_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram17_right.bind (run row10544Orientation.signs 18 0x9084906292718041403143104387729660b49271403172a843b7649797849184a8748174))).map Grid.toRows)
private def box10544_8_gram21_run0 : Option (Grid 12) := box10544_8_gram21_run0Rows.map Grid.ofRows
private theorem box10544_8_gram21_run0_eq : (box10544_8_gram17_right.bind (run row10544Orientation.signs 18 0x9084906292718041403143104387729660b49271403172a843b7649797849184a8748174)) = box10544_8_gram21_run0 := by decide +kernel

private theorem box10544_8_gram21_run : box10544_8_gram17_right.bind (run row10544Orientation.signs 18 0x9084906292718041403143104387729660b49271403172a843b7649797849184a8748174) = box10544_8_gram21_run0 :=
  box10544_8_gram21_run0_eq

def box10544_8_gram21 : Tree 12 := .close 18 0x9084906292718041403143104387729660b49271403172a843b7649797849184a8748174
private theorem box10544_8_gram21_checked : box10544_8_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram21_run (by decide +kernel)

def box10544_8_gram17 : Tree 12 := .split 3 0xb073b3877083 4 7 (-80620628984442) box10544_8_gram18 box10544_8_gram21
private theorem box10544_8_gram17_checked : box10544_8_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box10544_8_gram17_run box10544_8_gram17_left_eq box10544_8_gram17_right_eq box10544_8_gram18_checked box10544_8_gram21_checked

private def box10544_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram16_right.bind (run row10544Orientation.signs 7 0x64988694b183ba876487b3878174))).map Grid.toRows)
private def box10544_8_gram22_run0 : Option (Grid 12) := box10544_8_gram22_run0Rows.map Grid.ofRows
private theorem box10544_8_gram22_run0_eq : (box10544_8_gram16_right.bind (run row10544Orientation.signs 7 0x64988694b183ba876487b3878174)) = box10544_8_gram22_run0 := by decide +kernel

private theorem box10544_8_gram22_run : box10544_8_gram16_right.bind (run row10544Orientation.signs 7 0x64988694b183ba876487b3878174) = box10544_8_gram22_run0 :=
  box10544_8_gram22_run0_eq

private def box10544_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram22_run0 0 0 4 7 (-80620628984442) false).map Grid.toRows)
private def box10544_8_gram22_left : Option (Grid 12) := box10544_8_gram22_leftRows.map Grid.ofRows
private theorem box10544_8_gram22_left_eq : splitChild? row10544Orientation.signs box10544_8_gram22_run0 0 0 4 7 (-80620628984442) false = box10544_8_gram22_left := by decide +kernel

private def box10544_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram22_run0 0 0 4 7 (-80620628984442) true).map Grid.toRows)
private def box10544_8_gram22_right : Option (Grid 12) := box10544_8_gram22_rightRows.map Grid.ofRows
private theorem box10544_8_gram22_right_eq : splitChild? row10544Orientation.signs box10544_8_gram22_run0 0 0 4 7 (-80620628984442) true = box10544_8_gram22_right := by decide +kernel

private def box10544_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram22_left.bind (run row10544Orientation.signs 32 0x9062927172619031913061302130931063876184608472a3906292b1403132406130213063a86498a3b74296b98686946084a674ba93b1933240431064984296b986869492b1b9714031649842b6b9868694a9747183439164986487978491848674b1748174))).map Grid.toRows)
private def box10544_8_gram23_run0 : Option (Grid 12) := box10544_8_gram23_run0Rows.map Grid.ofRows
private theorem box10544_8_gram23_run0_eq : (box10544_8_gram22_left.bind (run row10544Orientation.signs 32 0x9062927172619031913061302130931063876184608472a3906292b1403132406130213063a86498a3b74296b98686946084a674ba93b1933240431064984296b986869492b1b9714031649842b6b9868694a9747183439164986487978491848674b1748174)) = box10544_8_gram23_run0 := by decide +kernel

private def box10544_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram23_run0.bind (run row10544Orientation.signs 19 0x9062927172619031913061302130931063876184608472a3906292b1403132406130213063a8))).map Grid.toRows)
private def box10544_8_gram23_run32 : Option (Grid 12) := box10544_8_gram23_run32Rows.map Grid.ofRows
private theorem box10544_8_gram23_run32_eq : (box10544_8_gram23_run0.bind (run row10544Orientation.signs 19 0x9062927172619031913061302130931063876184608472a3906292b1403132406130213063a8)) = box10544_8_gram23_run32 := by decide +kernel

private theorem box10544_8_gram23_run : box10544_8_gram22_left.bind (run row10544Orientation.signs 51 0x9062927172619031913061302130931063876184608472a3906292b1403132406130213063a86498a3b74296b98686946084a674ba93b1933240431064984296b986869492b1b9714031649842b6b9868694a9747183439164986487978491848674b1748174) = box10544_8_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 19 0x9062927172619031913061302130931063876184608472a3906292b1403132406130213063a86498a3b74296b98686946084a674ba93b1933240431064984296b986869492b1b9714031649842b6b9868694a9747183439164986487978491848674b1748174 box10544_8_gram23_run0_eq (box10544_8_gram23_run32_eq)

def box10544_8_gram23 : Tree 12 := .close 51 0x9062927172619031913061302130931063876184608472a3906292b1403132406130213063a86498a3b74296b98686946084a674ba93b1933240431064984296b986869492b1b9714031649842b6b9868694a9747183439164986487978491848674b1748174
private theorem box10544_8_gram23_checked : box10544_8_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram23_run (by decide +kernel)

private def box10544_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram22_right.bind (run row10544Orientation.signs 8 0x64988694649886946498869464988694))).map Grid.toRows)
private def box10544_8_gram24_run0 : Option (Grid 12) := box10544_8_gram24_run0Rows.map Grid.ofRows
private theorem box10544_8_gram24_run0_eq : (box10544_8_gram22_right.bind (run row10544Orientation.signs 8 0x64988694649886946498869464988694)) = box10544_8_gram24_run0 := by decide +kernel

private theorem box10544_8_gram24_run : box10544_8_gram22_right.bind (run row10544Orientation.signs 8 0x64988694649886946498869464988694) = box10544_8_gram24_run0 :=
  box10544_8_gram24_run0_eq

private def box10544_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram24_run0 0 0 7 8 (105348060203204) false).map Grid.toRows)
private def box10544_8_gram24_left : Option (Grid 12) := box10544_8_gram24_leftRows.map Grid.ofRows
private theorem box10544_8_gram24_left_eq : splitChild? row10544Orientation.signs box10544_8_gram24_run0 0 0 7 8 (105348060203204) false = box10544_8_gram24_left := by decide +kernel

private def box10544_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram24_run0 0 0 7 8 (105348060203204) true).map Grid.toRows)
private def box10544_8_gram24_right : Option (Grid 12) := box10544_8_gram24_rightRows.map Grid.ofRows
private theorem box10544_8_gram24_right_eq : splitChild? row10544Orientation.signs box10544_8_gram24_run0 0 0 7 8 (105348060203204) true = box10544_8_gram24_right := by decide +kernel

private def box10544_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram24_left.bind (run row10544Orientation.signs 19 0x90629271729660b49184908481747183b0439271403172a843b7b487b38797849184a8748174))).map Grid.toRows)
private def box10544_8_gram25_run0 : Option (Grid 12) := box10544_8_gram25_run0Rows.map Grid.ofRows
private theorem box10544_8_gram25_run0_eq : (box10544_8_gram24_left.bind (run row10544Orientation.signs 19 0x90629271729660b49184908481747183b0439271403172a843b7b487b38797849184a8748174)) = box10544_8_gram25_run0 := by decide +kernel

private theorem box10544_8_gram25_run : box10544_8_gram24_left.bind (run row10544Orientation.signs 19 0x90629271729660b49184908481747183b0439271403172a843b7b487b38797849184a8748174) = box10544_8_gram25_run0 :=
  box10544_8_gram25_run0_eq

def box10544_8_gram25 : Tree 12 := .close 19 0x90629271729660b49184908481747183b0439271403172a843b7b487b38797849184a8748174
private theorem box10544_8_gram25_checked : box10544_8_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram25_run (by decide +kernel)

private def box10544_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram24_right.bind (run row10544Orientation.signs 32 0x90629231903132409130431093b842b64296b98691849084608481747183b94390629271403143106498869491846084867481747183403172a8649843b7b4876487b387978486748174))).map Grid.toRows)
private def box10544_8_gram26_run0 : Option (Grid 12) := box10544_8_gram26_run0Rows.map Grid.ofRows
private theorem box10544_8_gram26_run0_eq : (box10544_8_gram24_right.bind (run row10544Orientation.signs 32 0x90629231903132409130431093b842b64296b98691849084608481747183b94390629271403143106498869491846084867481747183403172a8649843b7b4876487b387978486748174)) = box10544_8_gram26_run0 := by decide +kernel

private def box10544_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram26_run0.bind (run row10544Orientation.signs 5 0x90629231903132409130))).map Grid.toRows)
private def box10544_8_gram26_run32 : Option (Grid 12) := box10544_8_gram26_run32Rows.map Grid.ofRows
private theorem box10544_8_gram26_run32_eq : (box10544_8_gram26_run0.bind (run row10544Orientation.signs 5 0x90629231903132409130)) = box10544_8_gram26_run32 := by decide +kernel

private theorem box10544_8_gram26_run : box10544_8_gram24_right.bind (run row10544Orientation.signs 37 0x90629231903132409130431093b842b64296b98691849084608481747183b94390629271403143106498869491846084867481747183403172a8649843b7b4876487b387978486748174) = box10544_8_gram26_run32 :=
  run_from_eq row10544Orientation.signs 32 5 0x90629231903132409130431093b842b64296b98691849084608481747183b94390629271403143106498869491846084867481747183403172a8649843b7b4876487b387978486748174 box10544_8_gram26_run0_eq (box10544_8_gram26_run32_eq)

def box10544_8_gram26 : Tree 12 := .close 37 0x90629231903132409130431093b842b64296b98691849084608481747183b94390629271403143106498869491846084867481747183403172a8649843b7b4876487b387978486748174
private theorem box10544_8_gram26_checked : box10544_8_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram26_run (by decide +kernel)

def box10544_8_gram24 : Tree 12 := .split 8 0x64988694649886946498869464988694 7 8 (105348060203204) box10544_8_gram25 box10544_8_gram26
private theorem box10544_8_gram24_checked : box10544_8_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram24_run box10544_8_gram24_left_eq box10544_8_gram24_right_eq box10544_8_gram25_checked box10544_8_gram26_checked

def box10544_8_gram22 : Tree 12 := .split 7 0x64988694b183ba876487b3878174 4 7 (-80620628984442) box10544_8_gram23 box10544_8_gram24
private theorem box10544_8_gram22_checked : box10544_8_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram22_run box10544_8_gram22_left_eq box10544_8_gram22_right_eq box10544_8_gram23_checked box10544_8_gram24_checked

def box10544_8_gram16 : Tree 12 := .split 0 0x0 7 8 (94091800116735) box10544_8_gram17 box10544_8_gram22
private theorem box10544_8_gram16_checked : box10544_8_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box10544_8_gram16_run box10544_8_gram16_left_eq box10544_8_gram16_right_eq box10544_8_gram17_checked box10544_8_gram22_checked

private def box10544_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram15_right.bind (run row10544Orientation.signs 23 0x4098907697847084807474838073704343914031431091848143439140314310918481434391403143b791848174))).map Grid.toRows)
private def box10544_8_gram27_run0 : Option (Grid 12) := box10544_8_gram27_run0Rows.map Grid.ofRows
private theorem box10544_8_gram27_run0_eq : (box10544_8_gram15_right.bind (run row10544Orientation.signs 23 0x4098907697847084807474838073704343914031431091848143439140314310918481434391403143b791848174)) = box10544_8_gram27_run0 := by decide +kernel

private theorem box10544_8_gram27_run : box10544_8_gram15_right.bind (run row10544Orientation.signs 23 0x4098907697847084807474838073704343914031431091848143439140314310918481434391403143b791848174) = box10544_8_gram27_run0 :=
  box10544_8_gram27_run0_eq

def box10544_8_gram27 : Tree 12 := .close 23 0x4098907697847084807474838073704343914031431091848143439140314310918481434391403143b791848174
private theorem box10544_8_gram27_checked : box10544_8_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram27_run (by decide +kernel)

def box10544_8_gram15 : Tree 12 := .split 1 0xb387 4 7 (-61157430788992) box10544_8_gram16 box10544_8_gram27
private theorem box10544_8_gram15_checked : box10544_8_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram15_run box10544_8_gram15_left_eq box10544_8_gram15_right_eq box10544_8_gram16_checked box10544_8_gram27_checked

def box10544_8_gram13 : Tree 12 := .split 0 0x0 7 8 (71579279943797) box10544_8_gram14 box10544_8_gram15
private theorem box10544_8_gram13_checked : box10544_8_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram13_run box10544_8_gram13_left_eq box10544_8_gram13_right_eq box10544_8_gram14_checked box10544_8_gram15_checked

def box10544_8_gram1 : Tree 12 := .split 12 0x814343104031431064984031431086b94031431040314310 4 7 (-100083827179892) box10544_8_gram2 box10544_8_gram13
private theorem box10544_8_gram1_checked : box10544_8_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_8_gram1_run box10544_8_gram1_left_eq box10544_8_gram1_right_eq box10544_8_gram2_checked box10544_8_gram13_checked

private def box10544_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram0_right.bind (run row10544Orientation.signs 8 0x40314310403143104031431040314310))).map Grid.toRows)
private def box10544_8_gram28_run0 : Option (Grid 12) := box10544_8_gram28_run0Rows.map Grid.ofRows
private theorem box10544_8_gram28_run0_eq : (box10544_8_gram0_right.bind (run row10544Orientation.signs 8 0x40314310403143104031431040314310)) = box10544_8_gram28_run0 := by decide +kernel

private theorem box10544_8_gram28_run : box10544_8_gram0_right.bind (run row10544Orientation.signs 8 0x40314310403143104031431040314310) = box10544_8_gram28_run0 :=
  box10544_8_gram28_run0_eq

private def box10544_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram28_run0 0 0 4 7 (-77651687330151) false).map Grid.toRows)
private def box10544_8_gram28_left : Option (Grid 12) := box10544_8_gram28_leftRows.map Grid.ofRows
private theorem box10544_8_gram28_left_eq : splitChild? row10544Orientation.signs box10544_8_gram28_run0 0 0 4 7 (-77651687330151) false = box10544_8_gram28_left := by decide +kernel

private def box10544_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram28_run0 0 0 4 7 (-77651687330151) true).map Grid.toRows)
private def box10544_8_gram28_right : Option (Grid 12) := box10544_8_gram28_rightRows.map Grid.ofRows
private theorem box10544_8_gram28_right_eq : splitChild? row10544Orientation.signs box10544_8_gram28_run0 0 0 4 7 (-77651687330151) true = box10544_8_gram28_right := by decide +kernel

private def box10544_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram28_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480))).map Grid.toRows)
private def box10544_8_gram29_run0 : Option (Grid 12) := box10544_8_gram29_run0Rows.map Grid.ofRows
private theorem box10544_8_gram29_run0_eq : (box10544_8_gram28_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480)) = box10544_8_gram29_run0 := by decide +kernel

private theorem box10544_8_gram29_run : box10544_8_gram28_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480) = box10544_8_gram29_run0 :=
  box10544_8_gram29_run0_eq

def box10544_8_gram29 : Tree 12 := .close 6 0x849686946498648786747480
private theorem box10544_8_gram29_checked : box10544_8_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram29_run (by decide +kernel)

private theorem box10544_8_gram30_run : box10544_8_gram28_right.bind (run row10544Orientation.signs 0 0x0) = box10544_8_gram28_right :=
  run_from_zero row10544Orientation.signs 0 box10544_8_gram28_right

private def box10544_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram28_right 0 0 7 8 (144408234254786) false).map Grid.toRows)
private def box10544_8_gram30_left : Option (Grid 12) := box10544_8_gram30_leftRows.map Grid.ofRows
private theorem box10544_8_gram30_left_eq : splitChild? row10544Orientation.signs box10544_8_gram28_right 0 0 7 8 (144408234254786) false = box10544_8_gram30_left := by decide +kernel

private def box10544_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram28_right 0 0 7 8 (144408234254786) true).map Grid.toRows)
private def box10544_8_gram30_right : Option (Grid 12) := box10544_8_gram30_rightRows.map Grid.ofRows
private theorem box10544_8_gram30_right_eq : splitChild? row10544Orientation.signs box10544_8_gram28_right 0 0 7 8 (144408234254786) true = box10544_8_gram30_right := by decide +kernel

private def box10544_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram30_left.bind (run row10544Orientation.signs 6 0xb94372a8649886a7b3877083))).map Grid.toRows)
private def box10544_8_gram31_run0 : Option (Grid 12) := box10544_8_gram31_run0Rows.map Grid.ofRows
private theorem box10544_8_gram31_run0_eq : (box10544_8_gram30_left.bind (run row10544Orientation.signs 6 0xb94372a8649886a7b3877083)) = box10544_8_gram31_run0 := by decide +kernel

private theorem box10544_8_gram31_run : box10544_8_gram30_left.bind (run row10544Orientation.signs 6 0xb94372a8649886a7b3877083) = box10544_8_gram31_run0 :=
  box10544_8_gram31_run0_eq

private def box10544_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram31_run0 0 0 4 7 (-49941360864122) false).map Grid.toRows)
private def box10544_8_gram31_left : Option (Grid 12) := box10544_8_gram31_leftRows.map Grid.ofRows
private theorem box10544_8_gram31_left_eq : splitChild? row10544Orientation.signs box10544_8_gram31_run0 0 0 4 7 (-49941360864122) false = box10544_8_gram31_left := by decide +kernel

private def box10544_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_8_gram31_run0 0 0 4 7 (-49941360864122) true).map Grid.toRows)
private def box10544_8_gram31_right : Option (Grid 12) := box10544_8_gram31_rightRows.map Grid.ofRows
private theorem box10544_8_gram31_right_eq : splitChild? row10544Orientation.signs box10544_8_gram31_run0 0 0 4 7 (-49941360864122) true = box10544_8_gram31_right := by decide +kernel

private def box10544_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram31_left.bind (run row10544Orientation.signs 26 0x40314380431040988073906270919271403143b972a88296b9868694608490629271649886946084718364986487978486748174))).map Grid.toRows)
private def box10544_8_gram32_run0 : Option (Grid 12) := box10544_8_gram32_run0Rows.map Grid.ofRows
private theorem box10544_8_gram32_run0_eq : (box10544_8_gram31_left.bind (run row10544Orientation.signs 26 0x40314380431040988073906270919271403143b972a88296b9868694608490629271649886946084718364986487978486748174)) = box10544_8_gram32_run0 := by decide +kernel

private theorem box10544_8_gram32_run : box10544_8_gram31_left.bind (run row10544Orientation.signs 26 0x40314380431040988073906270919271403143b972a88296b9868694608490629271649886946084718364986487978486748174) = box10544_8_gram32_run0 :=
  box10544_8_gram32_run0_eq

def box10544_8_gram32 : Tree 12 := .close 26 0x40314380431040988073906270919271403143b972a88296b9868694608490629271649886946084718364986487978486748174
private theorem box10544_8_gram32_checked : box10544_8_gram32.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box10544_8_gram32_run (by decide +kernel)

private def box10544_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram31_right.bind (run row10544Orientation.signs 25 0x7042729142919271217072a8918481747183827381437043703140313240431042108194917471838143403143b742a79784))).map Grid.toRows)
private def box10544_8_gram33_run0 : Option (Grid 12) := box10544_8_gram33_run0Rows.map Grid.ofRows
private theorem box10544_8_gram33_run0_eq : (box10544_8_gram31_right.bind (run row10544Orientation.signs 25 0x7042729142919271217072a8918481747183827381437043703140313240431042108194917471838143403143b742a79784)) = box10544_8_gram33_run0 := by decide +kernel

private theorem box10544_8_gram33_run : box10544_8_gram31_right.bind (run row10544Orientation.signs 25 0x7042729142919271217072a8918481747183827381437043703140313240431042108194917471838143403143b742a79784) = box10544_8_gram33_run0 :=
  box10544_8_gram33_run0_eq

def box10544_8_gram33 : Tree 12 := .close 25 0x7042729142919271217072a8918481747183827381437043703140313240431042108194917471838143403143b742a79784
private theorem box10544_8_gram33_checked : box10544_8_gram33.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram33_run (by decide +kernel)

def box10544_8_gram31 : Tree 12 := .split 6 0xb94372a8649886a7b3877083 4 7 (-49941360864122) box10544_8_gram32 box10544_8_gram33
private theorem box10544_8_gram31_checked : box10544_8_gram31.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box10544_8_gram31_run box10544_8_gram31_left_eq box10544_8_gram31_right_eq box10544_8_gram32_checked box10544_8_gram33_checked

private def box10544_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_8_gram30_right.bind (run row10544Orientation.signs 2 0xa062a687))).map Grid.toRows)
private def box10544_8_gram34_run0 : Option (Grid 12) := box10544_8_gram34_run0Rows.map Grid.ofRows
private theorem box10544_8_gram34_run0_eq : (box10544_8_gram30_right.bind (run row10544Orientation.signs 2 0xa062a687)) = box10544_8_gram34_run0 := by decide +kernel

private theorem box10544_8_gram34_run : box10544_8_gram30_right.bind (run row10544Orientation.signs 2 0xa062a687) = box10544_8_gram34_run0 :=
  box10544_8_gram34_run0_eq

def box10544_8_gram34 : Tree 12 := .close 2 0xa062a687
private theorem box10544_8_gram34_checked : box10544_8_gram34.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box10544_8_gram34_run (by decide +kernel)

def box10544_8_gram30 : Tree 12 := .split 0 0x0 7 8 (144408234254786) box10544_8_gram31 box10544_8_gram34
private theorem box10544_8_gram30_checked : box10544_8_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram30_run box10544_8_gram30_left_eq box10544_8_gram30_right_eq box10544_8_gram31_checked box10544_8_gram34_checked

def box10544_8_gram28 : Tree 12 := .split 8 0x40314310403143104031431040314310 4 7 (-77651687330151) box10544_8_gram29 box10544_8_gram30
private theorem box10544_8_gram28_checked : box10544_8_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_8_gram28_run box10544_8_gram28_left_eq box10544_8_gram28_right_eq box10544_8_gram29_checked box10544_8_gram30_checked

def box10544_8_gram0 : Tree 12 := .split 17 0x4031213043103210b2652130321021303210903140312130321082b6908365b24391 7 8 (116604320289673) box10544_8_gram1 box10544_8_gram28
private theorem box10544_8_gram0_checked : box10544_8_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_8_start = true :=
  Tree.checkToFrom_split_eq box10544_8_gram0_run box10544_8_gram0_left_eq box10544_8_gram0_right_eq box10544_8_gram1_checked box10544_8_gram28_checked

def box10544_8 : CoherenceTree 12 := .box box10544_8_gram0

theorem box10544_8_checked : box10544_8.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10544_8_gram0)
    box10544_8_start_eq box10544_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
