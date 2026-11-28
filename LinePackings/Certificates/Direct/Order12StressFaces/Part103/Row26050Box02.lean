module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26050_2_start : Option (Grid 12) := box26050_2_startRows.map Grid.ofRows
private theorem box26050_2_start_eq : (some (angleStart row26050Pattern row26050Cuts (204526754952379, 204896190859312))) = box26050_2_start := by decide +kernel

private def box26050_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_start.bind (run row26050Orientation.signs 25 0x8296928021308296928082969276327192809271827121303210a974327174302130321054a38493a8533271749043902130))).map Grid.toRows)
private def box26050_2_gram0_run0 : Option (Grid 12) := box26050_2_gram0_run0Rows.map Grid.ofRows
private theorem box26050_2_gram0_run0_eq : (box26050_2_start.bind (run row26050Orientation.signs 25 0x8296928021308296928082969276327192809271827121303210a974327174302130321054a38493a8533271749043902130)) = box26050_2_gram0_run0 := by decide +kernel

private theorem box26050_2_gram0_run : box26050_2_start.bind (run row26050Orientation.signs 25 0x8296928021308296928082969276327192809271827121303210a974327174302130321054a38493a8533271749043902130) = box26050_2_gram0_run0 :=
  box26050_2_gram0_run0_eq

private def box26050_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram0_run0 0 0 3 6 (-110324860391599) false).map Grid.toRows)
private def box26050_2_gram0_left : Option (Grid 12) := box26050_2_gram0_leftRows.map Grid.ofRows
private theorem box26050_2_gram0_left_eq : splitChild? row26050Orientation.signs box26050_2_gram0_run0 0 0 3 6 (-110324860391599) false = box26050_2_gram0_left := by decide +kernel

private def box26050_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram0_run0 0 0 3 6 (-110324860391599) true).map Grid.toRows)
private def box26050_2_gram0_right : Option (Grid 12) := box26050_2_gram0_rightRows.map Grid.ofRows
private theorem box26050_2_gram0_right_eq : splitChild? row26050Orientation.signs box26050_2_gram0_run0 0 0 3 6 (-110324860391599) true = box26050_2_gram0_right := by decide +kernel

private def box26050_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram0_left.bind (run row26050Orientation.signs 13 0x81b585939863b182637182619541953161979186619376836173))).map Grid.toRows)
private def box26050_2_gram1_run0 : Option (Grid 12) := box26050_2_gram1_run0Rows.map Grid.ofRows
private theorem box26050_2_gram1_run0_eq : (box26050_2_gram0_left.bind (run row26050Orientation.signs 13 0x81b585939863b182637182619541953161979186619376836173)) = box26050_2_gram1_run0 := by decide +kernel

private theorem box26050_2_gram1_run : box26050_2_gram0_left.bind (run row26050Orientation.signs 13 0x81b585939863b182637182619541953161979186619376836173) = box26050_2_gram1_run0 :=
  box26050_2_gram1_run0_eq

def box26050_2_gram1 : Tree 12 := .close 13 0x81b585939863b182637182619541953161979186619376836173
private theorem box26050_2_gram1_checked : box26050_2_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_2_gram1_run (by decide +kernel)

private def box26050_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram0_right.bind (run row26050Orientation.signs 22 0xb3723210b9a7ba32b471872121303210b1823271213032108296327192802130321082963271928021303210))).map Grid.toRows)
private def box26050_2_gram2_run0 : Option (Grid 12) := box26050_2_gram2_run0Rows.map Grid.ofRows
private theorem box26050_2_gram2_run0_eq : (box26050_2_gram0_right.bind (run row26050Orientation.signs 22 0xb3723210b9a7ba32b471872121303210b1823271213032108296327192802130321082963271928021303210)) = box26050_2_gram2_run0 := by decide +kernel

private theorem box26050_2_gram2_run : box26050_2_gram0_right.bind (run row26050Orientation.signs 22 0xb3723210b9a7ba32b471872121303210b1823271213032108296327192802130321082963271928021303210) = box26050_2_gram2_run0 :=
  box26050_2_gram2_run0_eq

private def box26050_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram2_run0 0 0 0 6 (74268466869548) false).map Grid.toRows)
private def box26050_2_gram2_left : Option (Grid 12) := box26050_2_gram2_leftRows.map Grid.ofRows
private theorem box26050_2_gram2_left_eq : splitChild? row26050Orientation.signs box26050_2_gram2_run0 0 0 0 6 (74268466869548) false = box26050_2_gram2_left := by decide +kernel

private def box26050_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram2_run0 0 0 0 6 (74268466869548) true).map Grid.toRows)
private def box26050_2_gram2_right : Option (Grid 12) := box26050_2_gram2_rightRows.map Grid.ofRows
private theorem box26050_2_gram2_right_eq : splitChild? row26050Orientation.signs box26050_2_gram2_run0 0 0 0 6 (74268466869548) true = box26050_2_gram2_right := by decide +kernel

private def box26050_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram2_left.bind (run row26050Orientation.signs 1 0x9860))).map Grid.toRows)
private def box26050_2_gram3_run0 : Option (Grid 12) := box26050_2_gram3_run0Rows.map Grid.ofRows
private theorem box26050_2_gram3_run0_eq : (box26050_2_gram2_left.bind (run row26050Orientation.signs 1 0x9860)) = box26050_2_gram3_run0 := by decide +kernel

private theorem box26050_2_gram3_run : box26050_2_gram2_left.bind (run row26050Orientation.signs 1 0x9860) = box26050_2_gram3_run0 :=
  box26050_2_gram3_run0_eq

def box26050_2_gram3 : Tree 12 := .close 1 0x9860
private theorem box26050_2_gram3_checked : box26050_2_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_2_gram3_run (by decide +kernel)

private def box26050_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram2_right.bind (run row26050Orientation.signs 10 0x8296928082969280829692808296928082969280))).map Grid.toRows)
private def box26050_2_gram4_run0 : Option (Grid 12) := box26050_2_gram4_run0Rows.map Grid.ofRows
private theorem box26050_2_gram4_run0_eq : (box26050_2_gram2_right.bind (run row26050Orientation.signs 10 0x8296928082969280829692808296928082969280)) = box26050_2_gram4_run0 := by decide +kernel

private theorem box26050_2_gram4_run : box26050_2_gram2_right.bind (run row26050Orientation.signs 10 0x8296928082969280829692808296928082969280) = box26050_2_gram4_run0 :=
  box26050_2_gram4_run0_eq

private def box26050_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram4_run0 0 0 3 6 (-63039195157743) false).map Grid.toRows)
private def box26050_2_gram4_left : Option (Grid 12) := box26050_2_gram4_leftRows.map Grid.ofRows
private theorem box26050_2_gram4_left_eq : splitChild? row26050Orientation.signs box26050_2_gram4_run0 0 0 3 6 (-63039195157743) false = box26050_2_gram4_left := by decide +kernel

private def box26050_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram4_run0 0 0 3 6 (-63039195157743) true).map Grid.toRows)
private def box26050_2_gram4_right : Option (Grid 12) := box26050_2_gram4_rightRows.map Grid.ofRows
private theorem box26050_2_gram4_right_eq : splitChild? row26050Orientation.signs box26050_2_gram4_run0 0 0 3 6 (-63039195157743) true = box26050_2_gram4_right := by decide +kernel

private def box26050_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram4_left.bind (run row26050Orientation.signs 32 0xa8b78296a1b5b185b983b182ba3285b1a281b451b3219280a8b78296a1b5b185b182b082ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1b3219280829692808296b185b1829280829692808296928082969280829692808296849092808296619398639280))).map Grid.toRows)
private def box26050_2_gram5_run0 : Option (Grid 12) := box26050_2_gram5_run0Rows.map Grid.ofRows
private theorem box26050_2_gram5_run0_eq : (box26050_2_gram4_left.bind (run row26050Orientation.signs 32 0xa8b78296a1b5b185b983b182ba3285b1a281b451b3219280a8b78296a1b5b185b182b082ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1b3219280829692808296b185b1829280829692808296928082969280829692808296849092808296619398639280)) = box26050_2_gram5_run0 := by decide +kernel

private def box26050_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram5_run0.bind (run row26050Orientation.signs 31 0xa8b78296a1b5b185b983b182ba3285b1a281b451b3219280a8b78296a1b5b185b182b082ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1a281))).map Grid.toRows)
private def box26050_2_gram5_run32 : Option (Grid 12) := box26050_2_gram5_run32Rows.map Grid.ofRows
private theorem box26050_2_gram5_run32_eq : (box26050_2_gram5_run0.bind (run row26050Orientation.signs 31 0xa8b78296a1b5b185b983b182ba3285b1a281b451b3219280a8b78296a1b5b185b182b082ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1a281)) = box26050_2_gram5_run32 := by decide +kernel

private theorem box26050_2_gram5_run : box26050_2_gram4_left.bind (run row26050Orientation.signs 63 0xa8b78296a1b5b185b983b182ba3285b1a281b451b3219280a8b78296a1b5b185b182b082ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1b3219280829692808296b185b1829280829692808296928082969280829692808296849092808296619398639280) = box26050_2_gram5_run32 :=
  run_from_eq row26050Orientation.signs 32 31 0xa8b78296a1b5b185b983b182ba3285b1a281b451b3219280a8b78296a1b5b185b182b082ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1b3219280829692808296b185b1829280829692808296928082969280829692808296849092808296619398639280 box26050_2_gram5_run0_eq (box26050_2_gram5_run32_eq)

private def box26050_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram5_run32 0 0 0 6 (103291587985127) false).map Grid.toRows)
private def box26050_2_gram5_left : Option (Grid 12) := box26050_2_gram5_leftRows.map Grid.ofRows
private theorem box26050_2_gram5_left_eq : splitChild? row26050Orientation.signs box26050_2_gram5_run32 0 0 0 6 (103291587985127) false = box26050_2_gram5_left := by decide +kernel

private def box26050_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_2_gram5_run32 0 0 0 6 (103291587985127) true).map Grid.toRows)
private def box26050_2_gram5_right : Option (Grid 12) := box26050_2_gram5_rightRows.map Grid.ofRows
private theorem box26050_2_gram5_right_eq : splitChild? row26050Orientation.signs box26050_2_gram5_run32 0 0 0 6 (103291587985127) true = box26050_2_gram5_right := by decide +kernel

private def box26050_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram5_left.bind (run row26050Orientation.signs 13 0x10b770969076b0847093978384517621b490849061809860b940))).map Grid.toRows)
private def box26050_2_gram6_run0 : Option (Grid 12) := box26050_2_gram6_run0Rows.map Grid.ofRows
private theorem box26050_2_gram6_run0_eq : (box26050_2_gram5_left.bind (run row26050Orientation.signs 13 0x10b770969076b0847093978384517621b490849061809860b940)) = box26050_2_gram6_run0 := by decide +kernel

private theorem box26050_2_gram6_run : box26050_2_gram5_left.bind (run row26050Orientation.signs 13 0x10b770969076b0847093978384517621b490849061809860b940) = box26050_2_gram6_run0 :=
  box26050_2_gram6_run0_eq

def box26050_2_gram6 : Tree 12 := .close 13 0x10b770969076b0847093978384517621b490849061809860b940
private theorem box26050_2_gram6_checked : box26050_2_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_2_gram6_run (by decide +kernel)

private def box26050_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram5_right.bind (run row26050Orientation.signs 32 0x21a7a1b5b1a4a172a281a871b451ba218721ba90b980b4805480a1802180a9409840a8b7b0978296b185a184b983b182b372a072ba3285b1a2815081408132718721b32184b08490b48092802180a8b7b0978296a1b5b185b983b182b08280627062ba3285b1a281b4518451b321b4909280b940))).map Grid.toRows)
private def box26050_2_gram7_run0 : Option (Grid 12) := box26050_2_gram7_run0Rows.map Grid.ofRows
private theorem box26050_2_gram7_run0_eq : (box26050_2_gram5_right.bind (run row26050Orientation.signs 32 0x21a7a1b5b1a4a172a281a871b451ba218721ba90b980b4805480a1802180a9409840a8b7b0978296b185a184b983b182b372a072ba3285b1a2815081408132718721b32184b08490b48092802180a8b7b0978296a1b5b185b983b182b08280627062ba3285b1a281b4518451b321b4909280b940)) = box26050_2_gram7_run0 := by decide +kernel

private def box26050_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram7_run0.bind (run row26050Orientation.signs 26 0x21a7a1b5b1a4a172a281a871b451ba218721ba90b980b4805480a1802180a9409840a8b7b0978296b185a184b983b182b372a072))).map Grid.toRows)
private def box26050_2_gram7_run32 : Option (Grid 12) := box26050_2_gram7_run32Rows.map Grid.ofRows
private theorem box26050_2_gram7_run32_eq : (box26050_2_gram7_run0.bind (run row26050Orientation.signs 26 0x21a7a1b5b1a4a172a281a871b451ba218721ba90b980b4805480a1802180a9409840a8b7b0978296b185a184b983b182b372a072)) = box26050_2_gram7_run32 := by decide +kernel

private theorem box26050_2_gram7_run : box26050_2_gram5_right.bind (run row26050Orientation.signs 58 0x21a7a1b5b1a4a172a281a871b451ba218721ba90b980b4805480a1802180a9409840a8b7b0978296b185a184b983b182b372a072ba3285b1a2815081408132718721b32184b08490b48092802180a8b7b0978296a1b5b185b983b182b08280627062ba3285b1a281b4518451b321b4909280b940) = box26050_2_gram7_run32 :=
  run_from_eq row26050Orientation.signs 32 26 0x21a7a1b5b1a4a172a281a871b451ba218721ba90b980b4805480a1802180a9409840a8b7b0978296b185a184b983b182b372a072ba3285b1a2815081408132718721b32184b08490b48092802180a8b7b0978296a1b5b185b983b182b08280627062ba3285b1a281b4518451b321b4909280b940 box26050_2_gram7_run0_eq (box26050_2_gram7_run32_eq)

def box26050_2_gram7 : Tree 12 := .close 58 0x21a7a1b5b1a4a172a281a871b451ba218721ba90b980b4805480a1802180a9409840a8b7b0978296b185a184b983b182b372a072ba3285b1a2815081408132718721b32184b08490b48092802180a8b7b0978296a1b5b185b983b182b08280627062ba3285b1a281b4518451b321b4909280b940
private theorem box26050_2_gram7_checked : box26050_2_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box26050_2_gram7_run (by decide +kernel)

def box26050_2_gram5 : Tree 12 := .split 63 0xa8b78296a1b5b185b983b182ba3285b1a281b451b3219280a8b78296a1b5b185b182b082ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1a281b3219280a8b78296a1b5b185b182ba3285b1b3219280829692808296b185b1829280829692808296928082969280829692808296849092808296619398639280 0 6 (103291587985127) box26050_2_gram6 box26050_2_gram7
private theorem box26050_2_gram5_checked : box26050_2_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_2_gram5_run box26050_2_gram5_left_eq box26050_2_gram5_right_eq box26050_2_gram6_checked box26050_2_gram7_checked

private def box26050_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_2_gram4_right.bind (run row26050Orientation.signs 26 0xb45154314390b48043809086b18580736073986387637063b182b082608240817621849061802180639882969286618398636082))).map Grid.toRows)
private def box26050_2_gram8_run0 : Option (Grid 12) := box26050_2_gram8_run0Rows.map Grid.ofRows
private theorem box26050_2_gram8_run0_eq : (box26050_2_gram4_right.bind (run row26050Orientation.signs 26 0xb45154314390b48043809086b18580736073986387637063b182b082608240817621849061802180639882969286618398636082)) = box26050_2_gram8_run0 := by decide +kernel

private theorem box26050_2_gram8_run : box26050_2_gram4_right.bind (run row26050Orientation.signs 26 0xb45154314390b48043809086b18580736073986387637063b182b082608240817621849061802180639882969286618398636082) = box26050_2_gram8_run0 :=
  box26050_2_gram8_run0_eq

def box26050_2_gram8 : Tree 12 := .close 26 0xb45154314390b48043809086b18580736073986387637063b182b082608240817621849061802180639882969286618398636082
private theorem box26050_2_gram8_checked : box26050_2_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_2_gram8_run (by decide +kernel)

def box26050_2_gram4 : Tree 12 := .split 10 0x8296928082969280829692808296928082969280 3 6 (-63039195157743) box26050_2_gram5 box26050_2_gram8
private theorem box26050_2_gram4_checked : box26050_2_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_2_gram4_run box26050_2_gram4_left_eq box26050_2_gram4_right_eq box26050_2_gram5_checked box26050_2_gram8_checked

def box26050_2_gram2 : Tree 12 := .split 22 0xb3723210b9a7ba32b471872121303210b1823271213032108296327192802130321082963271928021303210 0 6 (74268466869548) box26050_2_gram3 box26050_2_gram4
private theorem box26050_2_gram2_checked : box26050_2_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_2_gram2_run box26050_2_gram2_left_eq box26050_2_gram2_right_eq box26050_2_gram3_checked box26050_2_gram4_checked

def box26050_2_gram0 : Tree 12 := .split 25 0x8296928021308296928082969276327192809271827121303210a974327174302130321054a38493a8533271749043902130 3 6 (-110324860391599) box26050_2_gram1 box26050_2_gram2
private theorem box26050_2_gram0_checked : box26050_2_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_2_start = true :=
  Tree.checkToFrom_split_eq box26050_2_gram0_run box26050_2_gram0_left_eq box26050_2_gram0_right_eq box26050_2_gram1_checked box26050_2_gram2_checked

def box26050_2 : CoherenceTree 12 := .box box26050_2_gram0

theorem box26050_2_checked : box26050_2.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26050_2_gram0)
    box26050_2_start_eq box26050_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
