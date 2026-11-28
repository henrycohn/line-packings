module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box20822_7_start : Option (Grid 12) := box20822_7_startRows.map Grid.ofRows
private theorem box20822_7_start_eq : (some (angleStart row20822Pattern row20822Cuts (207482242207841, 207851678114774))) = box20822_7_start := by decide +kernel

private def box20822_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_start.bind (run row20822Orientation.signs 17 0x21532130321021532130321021534081849021303210b39721533260723021303210))).map Grid.toRows)
private def box20822_7_gram0_run0 : Option (Grid 12) := box20822_7_gram0_run0Rows.map Grid.ofRows
private theorem box20822_7_gram0_run0_eq : (box20822_7_start.bind (run row20822Orientation.signs 17 0x21532130321021532130321021534081849021303210b39721533260723021303210)) = box20822_7_gram0_run0 := by decide +kernel

private theorem box20822_7_gram0_run : box20822_7_start.bind (run row20822Orientation.signs 17 0x21532130321021532130321021534081849021303210b39721533260723021303210) = box20822_7_gram0_run0 :=
  box20822_7_gram0_run0_eq

private def box20822_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram0_run0 0 0 1 9 (168756346591040) false).map Grid.toRows)
private def box20822_7_gram0_left : Option (Grid 12) := box20822_7_gram0_leftRows.map Grid.ofRows
private theorem box20822_7_gram0_left_eq : splitChild? row20822Orientation.signs box20822_7_gram0_run0 0 0 1 9 (168756346591040) false = box20822_7_gram0_left := by decide +kernel

private def box20822_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram0_run0 0 0 1 9 (168756346591040) true).map Grid.toRows)
private def box20822_7_gram0_right : Option (Grid 12) := box20822_7_gram0_rightRows.map Grid.ofRows
private theorem box20822_7_gram0_right_eq : splitChild? row20822Orientation.signs box20822_7_gram0_run0 0 0 1 9 (168756346591040) true = box20822_7_gram0_right := by decide +kernel

private def box20822_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram0_left.bind (run row20822Orientation.signs 32 0x6021216021306120321061946094216360324081643184902130632032106194609421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210))).map Grid.toRows)
private def box20822_7_gram1_run0 : Option (Grid 12) := box20822_7_gram1_run0Rows.map Grid.ofRows
private theorem box20822_7_gram1_run0_eq : (box20822_7_gram0_left.bind (run row20822Orientation.signs 32 0x6021216021306120321061946094216360324081643184902130632032106194609421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210)) = box20822_7_gram1_run0 := by decide +kernel

private def box20822_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram1_run0.bind (run row20822Orientation.signs 13 0x6021216021306120321061946094216360324081643184902130))).map Grid.toRows)
private def box20822_7_gram1_run32 : Option (Grid 12) := box20822_7_gram1_run32Rows.map Grid.ofRows
private theorem box20822_7_gram1_run32_eq : (box20822_7_gram1_run0.bind (run row20822Orientation.signs 13 0x6021216021306120321061946094216360324081643184902130)) = box20822_7_gram1_run32 := by decide +kernel

private theorem box20822_7_gram1_run : box20822_7_gram0_left.bind (run row20822Orientation.signs 45 0x6021216021306120321061946094216360324081643184902130632032106194609421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210) = box20822_7_gram1_run32 :=
  run_from_eq row20822Orientation.signs 32 13 0x6021216021306120321061946094216360324081643184902130632032106194609421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210 box20822_7_gram1_run0_eq (box20822_7_gram1_run32_eq)

def box20822_7_gram1 : Tree 12 := .close 45 0x6021216021306120321061946094216360324081643184902130632032106194609421636132643121306120321061946094215360326481438140818490864021303210619464a3819321536152653260324391903121303210
private theorem box20822_7_gram1_checked : box20822_7_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_7_gram1_run (by decide +kernel)

private def box20822_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram0_right.bind (run row20822Orientation.signs 15 0x84902130321021536032408180318490213032108193b983903121303210))).map Grid.toRows)
private def box20822_7_gram2_run0 : Option (Grid 12) := box20822_7_gram2_run0Rows.map Grid.ofRows
private theorem box20822_7_gram2_run0_eq : (box20822_7_gram0_right.bind (run row20822Orientation.signs 15 0x84902130321021536032408180318490213032108193b983903121303210)) = box20822_7_gram2_run0 := by decide +kernel

private theorem box20822_7_gram2_run : box20822_7_gram0_right.bind (run row20822Orientation.signs 15 0x84902130321021536032408180318490213032108193b983903121303210) = box20822_7_gram2_run0 :=
  box20822_7_gram2_run0_eq

private def box20822_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram2_run0 0 0 1 7 (50140251992321) false).map Grid.toRows)
private def box20822_7_gram2_left : Option (Grid 12) := box20822_7_gram2_leftRows.map Grid.ofRows
private theorem box20822_7_gram2_left_eq : splitChild? row20822Orientation.signs box20822_7_gram2_run0 0 0 1 7 (50140251992321) false = box20822_7_gram2_left := by decide +kernel

private def box20822_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram2_run0 0 0 1 7 (50140251992321) true).map Grid.toRows)
private def box20822_7_gram2_right : Option (Grid 12) := box20822_7_gram2_rightRows.map Grid.ofRows
private theorem box20822_7_gram2_right_eq : splitChild? row20822Orientation.signs box20822_7_gram2_run0 0 0 1 7 (50140251992321) true = box20822_7_gram2_right := by decide +kernel

private def box20822_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram2_left.bind (run row20822Orientation.signs 31 0xa184a8b7ba71a871b197a184b983b398a8b7b983ba71b398b9838640b398b983b398649774814081a8718490b980b397b097a1749783b073807387317031))).map Grid.toRows)
private def box20822_7_gram3_run0 : Option (Grid 12) := box20822_7_gram3_run0Rows.map Grid.ofRows
private theorem box20822_7_gram3_run0_eq : (box20822_7_gram2_left.bind (run row20822Orientation.signs 31 0xa184a8b7ba71a871b197a184b983b398a8b7b983ba71b398b9838640b398b983b398649774814081a8718490b980b397b097a1749783b073807387317031)) = box20822_7_gram3_run0 := by decide +kernel

private theorem box20822_7_gram3_run : box20822_7_gram2_left.bind (run row20822Orientation.signs 31 0xa184a8b7ba71a871b197a184b983b398a8b7b983ba71b398b9838640b398b983b398649774814081a8718490b980b397b097a1749783b073807387317031) = box20822_7_gram3_run0 :=
  box20822_7_gram3_run0_eq

private def box20822_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram3_run0 0 0 1 9 (188304012352907) false).map Grid.toRows)
private def box20822_7_gram3_left : Option (Grid 12) := box20822_7_gram3_leftRows.map Grid.ofRows
private theorem box20822_7_gram3_left_eq : splitChild? row20822Orientation.signs box20822_7_gram3_run0 0 0 1 9 (188304012352907) false = box20822_7_gram3_left := by decide +kernel

private def box20822_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram3_run0 0 0 1 9 (188304012352907) true).map Grid.toRows)
private def box20822_7_gram3_right : Option (Grid 12) := box20822_7_gram3_rightRows.map Grid.ofRows
private theorem box20822_7_gram3_right_eq : splitChild? row20822Orientation.signs box20822_7_gram3_run0 0 0 1 9 (188304012352907) true = box20822_7_gram3_right := by decide +kernel

private def box20822_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram3_left.bind (run row20822Orientation.signs 32 0xa271a26172612130612032106197a296217661946094a184726376a16481a971a87184908640612061946094a184978364814081a87187318490723061206098a194619481937093a971a94192319031))).map Grid.toRows)
private def box20822_7_gram4_run0 : Option (Grid 12) := box20822_7_gram4_run0Rows.map Grid.ofRows
private theorem box20822_7_gram4_run0_eq : (box20822_7_gram3_left.bind (run row20822Orientation.signs 32 0xa271a26172612130612032106197a296217661946094a184726376a16481a971a87184908640612061946094a184978364814081a87187318490723061206098a194619481937093a971a94192319031)) = box20822_7_gram4_run0 := by decide +kernel

private def box20822_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram4_run0.bind (run row20822Orientation.signs 8 0xa271a26172612130612032106197a296))).map Grid.toRows)
private def box20822_7_gram4_run32 : Option (Grid 12) := box20822_7_gram4_run32Rows.map Grid.ofRows
private theorem box20822_7_gram4_run32_eq : (box20822_7_gram4_run0.bind (run row20822Orientation.signs 8 0xa271a26172612130612032106197a296)) = box20822_7_gram4_run32 := by decide +kernel

private theorem box20822_7_gram4_run : box20822_7_gram3_left.bind (run row20822Orientation.signs 40 0xa271a26172612130612032106197a296217661946094a184726376a16481a971a87184908640612061946094a184978364814081a87187318490723061206098a194619481937093a971a94192319031) = box20822_7_gram4_run32 :=
  run_from_eq row20822Orientation.signs 32 8 0xa271a26172612130612032106197a296217661946094a184726376a16481a971a87184908640612061946094a184978364814081a87187318490723061206098a194619481937093a971a94192319031 box20822_7_gram4_run0_eq (box20822_7_gram4_run32_eq)

def box20822_7_gram4 : Tree 12 := .close 40 0xa271a26172612130612032106197a296217661946094a184726376a16481a971a87184908640612061946094a184978364814081a87187318490723061206098a194619481937093a971a94192319031
private theorem box20822_7_gram4_checked : box20822_7_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box20822_7_gram4_run (by decide +kernel)

private def box20822_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram3_right.bind (run row20822Orientation.signs 32 0x72917261213032106197927621767263617276a13240619742969276a1847263617276a1a8716197a184726376a1a8716120609861a4a1846493768386434381a87184904210a1844081a87187318031849081938093439192319031))).map Grid.toRows)
private def box20822_7_gram5_run0 : Option (Grid 12) := box20822_7_gram5_run0Rows.map Grid.ofRows
private theorem box20822_7_gram5_run0_eq : (box20822_7_gram3_right.bind (run row20822Orientation.signs 32 0x72917261213032106197927621767263617276a13240619742969276a1847263617276a1a8716197a184726376a1a8716120609861a4a1846493768386434381a87184904210a1844081a87187318031849081938093439192319031)) = box20822_7_gram5_run0 := by decide +kernel

private def box20822_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram5_run0.bind (run row20822Orientation.signs 14 0x72917261213032106197927621767263617276a13240619742969276))).map Grid.toRows)
private def box20822_7_gram5_run32 : Option (Grid 12) := box20822_7_gram5_run32Rows.map Grid.ofRows
private theorem box20822_7_gram5_run32_eq : (box20822_7_gram5_run0.bind (run row20822Orientation.signs 14 0x72917261213032106197927621767263617276a13240619742969276)) = box20822_7_gram5_run32 := by decide +kernel

private theorem box20822_7_gram5_run : box20822_7_gram3_right.bind (run row20822Orientation.signs 46 0x72917261213032106197927621767263617276a13240619742969276a1847263617276a1a8716197a184726376a1a8716120609861a4a1846493768386434381a87184904210a1844081a87187318031849081938093439192319031) = box20822_7_gram5_run32 :=
  run_from_eq row20822Orientation.signs 32 14 0x72917261213032106197927621767263617276a13240619742969276a1847263617276a1a8716197a184726376a1a8716120609861a4a1846493768386434381a87184904210a1844081a87187318031849081938093439192319031 box20822_7_gram5_run0_eq (box20822_7_gram5_run32_eq)

def box20822_7_gram5 : Tree 12 := .close 46 0x72917261213032106197927621767263617276a13240619742969276a1847263617276a1a8716197a184726376a1a8716120609861a4a1846493768386434381a87184904210a1844081a87187318031849081938093439192319031
private theorem box20822_7_gram5_checked : box20822_7_gram5.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box20822_7_gram5_run (by decide +kernel)

def box20822_7_gram3 : Tree 12 := .split 31 0xa184a8b7ba71a871b197a184b983b398a8b7b983ba71b398b9838640b398b983b398649774814081a8718490b980b397b097a1749783b073807387317031 1 9 (188304012352907) box20822_7_gram4 box20822_7_gram5
private theorem box20822_7_gram3_checked : box20822_7_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box20822_7_gram3_run box20822_7_gram3_left_eq box20822_7_gram3_right_eq box20822_7_gram4_checked box20822_7_gram5_checked

private def box20822_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram2_right.bind (run row20822Orientation.signs 27 0xa184a871a8b7a184ba71a871a8b7b193ba71b398b980b097b193b980b398b097b980b097b98072306497b097a174b073748172517031))).map Grid.toRows)
private def box20822_7_gram6_run0 : Option (Grid 12) := box20822_7_gram6_run0Rows.map Grid.ofRows
private theorem box20822_7_gram6_run0_eq : (box20822_7_gram2_right.bind (run row20822Orientation.signs 27 0xa184a871a8b7a184ba71a871a8b7b193ba71b398b980b097b193b980b398b097b980b097b98072306497b097a174b073748172517031)) = box20822_7_gram6_run0 := by decide +kernel

private theorem box20822_7_gram6_run : box20822_7_gram2_right.bind (run row20822Orientation.signs 27 0xa184a871a8b7a184ba71a871a8b7b193ba71b398b980b097b193b980b398b097b980b097b98072306497b097a174b073748172517031) = box20822_7_gram6_run0 :=
  box20822_7_gram6_run0_eq

private def box20822_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram6_run0 0 0 1 9 (188304012352907) false).map Grid.toRows)
private def box20822_7_gram6_left : Option (Grid 12) := box20822_7_gram6_leftRows.map Grid.ofRows
private theorem box20822_7_gram6_left_eq : splitChild? row20822Orientation.signs box20822_7_gram6_run0 0 0 1 9 (188304012352907) false = box20822_7_gram6_left := by decide +kernel

private def box20822_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_7_gram6_run0 0 0 1 9 (188304012352907) true).map Grid.toRows)
private def box20822_7_gram6_right : Option (Grid 12) := box20822_7_gram6_rightRows.map Grid.ofRows
private theorem box20822_7_gram6_right_eq : splitChild? row20822Orientation.signs box20822_7_gram6_run0 0 0 1 9 (188304012352907) true = box20822_7_gram6_right := by decide +kernel

private def box20822_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram6_left.bind (run row20822Orientation.signs 32 0x312021a7a296a19472a1a971a271a941924042a6a296a1846481a971a871a271423184908640612042106194a18443814081a871873180318490a194819360434391a9719271a9419031))).map Grid.toRows)
private def box20822_7_gram7_run0 : Option (Grid 12) := box20822_7_gram7_run0Rows.map Grid.ofRows
private theorem box20822_7_gram7_run0_eq : (box20822_7_gram6_left.bind (run row20822Orientation.signs 32 0x312021a7a296a19472a1a971a271a941924042a6a296a1846481a971a871a271423184908640612042106194a18443814081a871873180318490a194819360434391a9719271a9419031)) = box20822_7_gram7_run0 := by decide +kernel

private def box20822_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram7_run0.bind (run row20822Orientation.signs 5 0x312021a7a296a19472a1))).map Grid.toRows)
private def box20822_7_gram7_run32 : Option (Grid 12) := box20822_7_gram7_run32Rows.map Grid.ofRows
private theorem box20822_7_gram7_run32_eq : (box20822_7_gram7_run0.bind (run row20822Orientation.signs 5 0x312021a7a296a19472a1)) = box20822_7_gram7_run32 := by decide +kernel

private theorem box20822_7_gram7_run : box20822_7_gram6_left.bind (run row20822Orientation.signs 37 0x312021a7a296a19472a1a971a271a941924042a6a296a1846481a971a871a271423184908640612042106194a18443814081a871873180318490a194819360434391a9719271a9419031) = box20822_7_gram7_run32 :=
  run_from_eq row20822Orientation.signs 32 5 0x312021a7a296a19472a1a971a271a941924042a6a296a1846481a971a871a271423184908640612042106194a18443814081a871873180318490a194819360434391a9719271a9419031 box20822_7_gram7_run0_eq (box20822_7_gram7_run32_eq)

def box20822_7_gram7 : Tree 12 := .close 37 0x312021a7a296a19472a1a971a271a941924042a6a296a1846481a971a871a271423184908640612042106194a18443814081a871873180318490a194819360434391a9719271a9419031
private theorem box20822_7_gram7_checked : box20822_7_gram7.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box20822_7_gram7_run (by decide +kernel)

private def box20822_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram6_right.bind (run row20822Orientation.signs 32 0x9021219092402130321021a792a642a6a296a1846432a971a871a2719271729092a642a6a896a296a18487b38643a971a871a271a9414231b398a18487b364934381a87192718490b9804210b398b397b097a18497834081a871873180318490b9808193b093809343919031))).map Grid.toRows)
private def box20822_7_gram8_run0 : Option (Grid 12) := box20822_7_gram8_run0Rows.map Grid.ofRows
private theorem box20822_7_gram8_run0_eq : (box20822_7_gram6_right.bind (run row20822Orientation.signs 32 0x9021219092402130321021a792a642a6a296a1846432a971a871a2719271729092a642a6a896a296a18487b38643a971a871a271a9414231b398a18487b364934381a87192718490b9804210b398b397b097a18497834081a871873180318490b9808193b093809343919031)) = box20822_7_gram8_run0 := by decide +kernel

private def box20822_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_7_gram8_run0.bind (run row20822Orientation.signs 22 0x9021219092402130321021a792a642a6a296a1846432a971a871a2719271729092a642a6a896a296a18487b3))).map Grid.toRows)
private def box20822_7_gram8_run32 : Option (Grid 12) := box20822_7_gram8_run32Rows.map Grid.ofRows
private theorem box20822_7_gram8_run32_eq : (box20822_7_gram8_run0.bind (run row20822Orientation.signs 22 0x9021219092402130321021a792a642a6a296a1846432a971a871a2719271729092a642a6a896a296a18487b3)) = box20822_7_gram8_run32 := by decide +kernel

private theorem box20822_7_gram8_run : box20822_7_gram6_right.bind (run row20822Orientation.signs 54 0x9021219092402130321021a792a642a6a296a1846432a971a871a2719271729092a642a6a896a296a18487b38643a971a871a271a9414231b398a18487b364934381a87192718490b9804210b398b397b097a18497834081a871873180318490b9808193b093809343919031) = box20822_7_gram8_run32 :=
  run_from_eq row20822Orientation.signs 32 22 0x9021219092402130321021a792a642a6a296a1846432a971a871a2719271729092a642a6a896a296a18487b38643a971a871a271a9414231b398a18487b364934381a87192718490b9804210b398b397b097a18497834081a871873180318490b9808193b093809343919031 box20822_7_gram8_run0_eq (box20822_7_gram8_run32_eq)

def box20822_7_gram8 : Tree 12 := .close 54 0x9021219092402130321021a792a642a6a296a1846432a971a871a2719271729092a642a6a896a296a18487b38643a971a871a271a9414231b398a18487b364934381a87192718490b9804210b398b397b097a18497834081a871873180318490b9808193b093809343919031
private theorem box20822_7_gram8_checked : box20822_7_gram8.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box20822_7_gram8_run (by decide +kernel)

def box20822_7_gram6 : Tree 12 := .split 27 0xa184a871a8b7a184ba71a871a8b7b193ba71b398b980b097b193b980b398b097b980b097b98072306497b097a174b073748172517031 1 9 (188304012352907) box20822_7_gram7 box20822_7_gram8
private theorem box20822_7_gram6_checked : box20822_7_gram6.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box20822_7_gram6_run box20822_7_gram6_left_eq box20822_7_gram6_right_eq box20822_7_gram7_checked box20822_7_gram8_checked

def box20822_7_gram2 : Tree 12 := .split 15 0x84902130321021536032408180318490213032108193b983903121303210 1 7 (50140251992321) box20822_7_gram3 box20822_7_gram6
private theorem box20822_7_gram2_checked : box20822_7_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_7_gram2_run box20822_7_gram2_left_eq box20822_7_gram2_right_eq box20822_7_gram3_checked box20822_7_gram6_checked

def box20822_7_gram0 : Tree 12 := .split 17 0x21532130321021532130321021534081849021303210b39721533260723021303210 1 9 (168756346591040) box20822_7_gram1 box20822_7_gram2
private theorem box20822_7_gram0_checked : box20822_7_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_7_start = true :=
  Tree.checkToFrom_split_eq box20822_7_gram0_run box20822_7_gram0_left_eq box20822_7_gram0_right_eq box20822_7_gram1_checked box20822_7_gram2_checked

def box20822_7 : CoherenceTree 12 := .box box20822_7_gram0

theorem box20822_7_checked : box20822_7.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box20822_7_gram0)
    box20822_7_start_eq box20822_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
