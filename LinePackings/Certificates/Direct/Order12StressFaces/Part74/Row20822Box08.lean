module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box20822_8_start : Option (Grid 12) := box20822_8_startRows.map Grid.ofRows
private theorem box20822_8_start_eq : (some (angleStart row20822Pattern row20822Cuts (207851678114774, 208221114021707))) = box20822_8_start := by decide +kernel

private def box20822_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_start.bind (run row20822Orientation.signs 20 0x2153213032102153213032102153213032102153213032102153b3974081ba713260723021303210))).map Grid.toRows)
private def box20822_8_gram0_run0 : Option (Grid 12) := box20822_8_gram0_run0Rows.map Grid.ofRows
private theorem box20822_8_gram0_run0_eq : (box20822_8_start.bind (run row20822Orientation.signs 20 0x2153213032102153213032102153213032102153213032102153b3974081ba713260723021303210)) = box20822_8_gram0_run0 := by decide +kernel

private theorem box20822_8_gram0_run : box20822_8_start.bind (run row20822Orientation.signs 20 0x2153213032102153213032102153213032102153213032102153b3974081ba713260723021303210) = box20822_8_gram0_run0 :=
  box20822_8_gram0_run0_eq

private def box20822_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram0_run0 0 0 1 9 (169142168454313) false).map Grid.toRows)
private def box20822_8_gram0_left : Option (Grid 12) := box20822_8_gram0_leftRows.map Grid.ofRows
private theorem box20822_8_gram0_left_eq : splitChild? row20822Orientation.signs box20822_8_gram0_run0 0 0 1 9 (169142168454313) false = box20822_8_gram0_left := by decide +kernel

private def box20822_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram0_run0 0 0 1 9 (169142168454313) true).map Grid.toRows)
private def box20822_8_gram0_right : Option (Grid 12) := box20822_8_gram0_rightRows.map Grid.ofRows
private theorem box20822_8_gram0_right_eq : splitChild? row20822Orientation.signs box20822_8_gram0_run0 0 0 1 9 (169142168454313) true = box20822_8_gram0_right := by decide +kernel

private def box20822_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram0_left.bind (run row20822Orientation.signs 32 0x63212130321061942163613264312130612032106194609421636431612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210))).map Grid.toRows)
private def box20822_8_gram1_run0 : Option (Grid 12) := box20822_8_gram1_run0Rows.map Grid.ofRows
private theorem box20822_8_gram1_run0_eq : (box20822_8_gram0_left.bind (run row20822Orientation.signs 32 0x63212130321061942163613264312130612032106194609421636431612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210)) = box20822_8_gram1_run0 := by decide +kernel

private def box20822_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram1_run0.bind (run row20822Orientation.signs 5 0x63212130321061942163))).map Grid.toRows)
private def box20822_8_gram1_run32 : Option (Grid 12) := box20822_8_gram1_run32Rows.map Grid.ofRows
private theorem box20822_8_gram1_run32_eq : (box20822_8_gram1_run0.bind (run row20822Orientation.signs 5 0x63212130321061942163)) = box20822_8_gram1_run32 := by decide +kernel

private theorem box20822_8_gram1_run : box20822_8_gram0_left.bind (run row20822Orientation.signs 37 0x63212130321061942163613264312130612032106194609421636431612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210) = box20822_8_gram1_run32 :=
  run_from_eq row20822Orientation.signs 32 5 0x63212130321061942163613264312130612032106194609421636431612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210 box20822_8_gram1_run0_eq (box20822_8_gram1_run32_eq)

def box20822_8_gram1 : Tree 12 := .close 37 0x63212130321061942163613264312130612032106194609421636431612032106194609421536481438140818490864021303210619464a3819321536152653260324391903121303210
private theorem box20822_8_gram1_checked : box20822_8_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_8_gram1_run (by decide +kernel)

private def box20822_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram0_right.bind (run row20822Orientation.signs 21 0x2130321021536152653260328490213032102153408180318490213032108193b9832153903121303210))).map Grid.toRows)
private def box20822_8_gram2_run0 : Option (Grid 12) := box20822_8_gram2_run0Rows.map Grid.ofRows
private theorem box20822_8_gram2_run0_eq : (box20822_8_gram0_right.bind (run row20822Orientation.signs 21 0x2130321021536152653260328490213032102153408180318490213032108193b9832153903121303210)) = box20822_8_gram2_run0 := by decide +kernel

private theorem box20822_8_gram2_run : box20822_8_gram0_right.bind (run row20822Orientation.signs 21 0x2130321021536152653260328490213032102153408180318490213032108193b9832153903121303210) = box20822_8_gram2_run0 :=
  box20822_8_gram2_run0_eq

private def box20822_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram2_run0 0 0 1 7 (51147778232861) false).map Grid.toRows)
private def box20822_8_gram2_left : Option (Grid 12) := box20822_8_gram2_leftRows.map Grid.ofRows
private theorem box20822_8_gram2_left_eq : splitChild? row20822Orientation.signs box20822_8_gram2_run0 0 0 1 7 (51147778232861) false = box20822_8_gram2_left := by decide +kernel

private def box20822_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram2_run0 0 0 1 7 (51147778232861) true).map Grid.toRows)
private def box20822_8_gram2_right : Option (Grid 12) := box20822_8_gram2_rightRows.map Grid.ofRows
private theorem box20822_8_gram2_right_eq : splitChild? row20822Orientation.signs box20822_8_gram2_run0 0 0 1 7 (51147778232861) true = box20822_8_gram2_right := by decide +kernel

private def box20822_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram2_left.bind (run row20822Orientation.signs 22 0xa87184908640b3986497a18474814081a8718490b980a8b7b397b097a1749783b07380737481725187317031))).map Grid.toRows)
private def box20822_8_gram3_run0 : Option (Grid 12) := box20822_8_gram3_run0Rows.map Grid.ofRows
private theorem box20822_8_gram3_run0_eq : (box20822_8_gram2_left.bind (run row20822Orientation.signs 22 0xa87184908640b3986497a18474814081a8718490b980a8b7b397b097a1749783b07380737481725187317031)) = box20822_8_gram3_run0 := by decide +kernel

private theorem box20822_8_gram3_run : box20822_8_gram2_left.bind (run row20822Orientation.signs 22 0xa87184908640b3986497a18474814081a8718490b980a8b7b397b097a1749783b07380737481725187317031) = box20822_8_gram3_run0 :=
  box20822_8_gram3_run0_eq

private def box20822_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram3_run0 0 0 1 9 (188681641238010) false).map Grid.toRows)
private def box20822_8_gram3_left : Option (Grid 12) := box20822_8_gram3_leftRows.map Grid.ofRows
private theorem box20822_8_gram3_left_eq : splitChild? row20822Orientation.signs box20822_8_gram3_run0 0 0 1 9 (188681641238010) false = box20822_8_gram3_left := by decide +kernel

private def box20822_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram3_run0 0 0 1 9 (188681641238010) true).map Grid.toRows)
private def box20822_8_gram3_right : Option (Grid 12) := box20822_8_gram3_rightRows.map Grid.ofRows
private theorem box20822_8_gram3_right_eq : splitChild? row20822Orientation.signs box20822_8_gram3_run0 0 0 1 9 (188681641238010) true = box20822_8_gram3_right := by decide +kernel

private def box20822_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram3_left.bind (run row20822Orientation.signs 32 0x719676956172653276a172a19571a2713240612075b9619742a6a29695766094a18476a14381a971a8719571a271954142318490b9806120421075b86497b09761946094a184978376837481648143814081a8718541873154318490b9808640723061206098b0976194a18481937093b983439192319031))).map Grid.toRows)
private def box20822_8_gram4_run0 : Option (Grid 12) := box20822_8_gram4_run0Rows.map Grid.ofRows
private theorem box20822_8_gram4_run0_eq : (box20822_8_gram3_left.bind (run row20822Orientation.signs 32 0x719676956172653276a172a19571a2713240612075b9619742a6a29695766094a18476a14381a971a8719571a271954142318490b9806120421075b86497b09761946094a184978376837481648143814081a8718541873154318490b9808640723061206098b0976194a18481937093b983439192319031)) = box20822_8_gram4_run0 := by decide +kernel

private def box20822_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram4_run0.bind (run row20822Orientation.signs 28 0x719676956172653276a172a19571a2713240612075b9619742a6a29695766094a18476a14381a971a8719571a271954142318490b9806120))).map Grid.toRows)
private def box20822_8_gram4_run32 : Option (Grid 12) := box20822_8_gram4_run32Rows.map Grid.ofRows
private theorem box20822_8_gram4_run32_eq : (box20822_8_gram4_run0.bind (run row20822Orientation.signs 28 0x719676956172653276a172a19571a2713240612075b9619742a6a29695766094a18476a14381a971a8719571a271954142318490b9806120)) = box20822_8_gram4_run32 := by decide +kernel

private theorem box20822_8_gram4_run : box20822_8_gram3_left.bind (run row20822Orientation.signs 60 0x719676956172653276a172a19571a2713240612075b9619742a6a29695766094a18476a14381a971a8719571a271954142318490b9806120421075b86497b09761946094a184978376837481648143814081a8718541873154318490b9808640723061206098b0976194a18481937093b983439192319031) = box20822_8_gram4_run32 :=
  run_from_eq row20822Orientation.signs 32 28 0x719676956172653276a172a19571a2713240612075b9619742a6a29695766094a18476a14381a971a8719571a271954142318490b9806120421075b86497b09761946094a184978376837481648143814081a8718541873154318490b9808640723061206098b0976194a18481937093b983439192319031 box20822_8_gram4_run0_eq (box20822_8_gram4_run32_eq)

def box20822_8_gram4 : Tree 12 := .close 60 0x719676956172653276a172a19571a2713240612075b9619742a6a29695766094a18476a14381a971a8719571a271954142318490b9806120421075b86497b09761946094a184978376837481648143814081a8718541873154318490b9808640723061206098b0976194a18481937093b983439192319031
private theorem box20822_8_gram4_checked : box20822_8_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box20822_8_gram4_run (by decide +kernel)

private def box20822_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram3_right.bind (run row20822Orientation.signs 32 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971a871a9416197a184726376a1a8716120609861a4a18476838643a8716497a18474814381a8718490a8b7a18497834081a8718731803184908193809343919031))).map Grid.toRows)
private def box20822_8_gram5_run0 : Option (Grid 12) := box20822_8_gram5_run0Rows.map Grid.ofRows
private theorem box20822_8_gram5_run0_eq : (box20822_8_gram3_right.bind (run row20822Orientation.signs 32 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971a871a9416197a184726376a1a8716120609861a4a18476838643a8716497a18474814381a8718490a8b7a18497834081a8718731803184908193809343919031)) = box20822_8_gram5_run0 := by decide +kernel

private def box20822_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram5_run0.bind (run row20822Orientation.signs 32 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971))).map Grid.toRows)
private def box20822_8_gram5_run32 : Option (Grid 12) := box20822_8_gram5_run32Rows.map Grid.ofRows
private theorem box20822_8_gram5_run32_eq : (box20822_8_gram5_run0.bind (run row20822Orientation.signs 32 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971)) = box20822_8_gram5_run32 := by decide +kernel

private def box20822_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram5_run32.bind (run row20822Orientation.signs 8 0x72a17291a2612190213032106197a276))).map Grid.toRows)
private def box20822_8_gram5_run64 : Option (Grid 12) := box20822_8_gram5_run64Rows.map Grid.ofRows
private theorem box20822_8_gram5_run64_eq : (box20822_8_gram5_run32.bind (run row20822Orientation.signs 8 0x72a17291a2612190213032106197a276)) = box20822_8_gram5_run64 := by decide +kernel

private theorem box20822_8_gram5_run : box20822_8_gram3_right.bind (run row20822Orientation.signs 72 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971a871a9416197a184726376a1a8716120609861a4a18476838643a8716497a18474814381a8718490a8b7a18497834081a8718731803184908193809343919031) = box20822_8_gram5_run64 :=
  run_from_eq row20822Orientation.signs 32 40 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971a871a9416197a184726376a1a8716120609861a4a18476838643a8716497a18474814381a8718490a8b7a18497834081a8718731803184908193809343919031 box20822_8_gram5_run0_eq (run_from_eq row20822Orientation.signs 32 8 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971 box20822_8_gram5_run32_eq (box20822_8_gram5_run64_eq))

def box20822_8_gram5 : Tree 12 := .close 72 0x72a17291a2612190213032106197a27692762176a1847263617276a1a87192717290213032106197a89692762176a1847263617286a176a1a971a8719271a9416197a896a1847263617286a176a1a971a871a9416197a184726376a1a8716120609861a4a18476838643a8716497a18474814381a8718490a8b7a18497834081a8718731803184908193809343919031
private theorem box20822_8_gram5_checked : box20822_8_gram5.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box20822_8_gram5_run (by decide +kernel)

def box20822_8_gram3 : Tree 12 := .split 22 0xa87184908640b3986497a18474814081a8718490b980a8b7b397b097a1749783b07380737481725187317031 1 9 (188681641238010) box20822_8_gram4 box20822_8_gram5
private theorem box20822_8_gram3_checked : box20822_8_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box20822_8_gram3_run box20822_8_gram3_left_eq box20822_8_gram3_right_eq box20822_8_gram4_checked box20822_8_gram5_checked

private def box20822_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram2_right.bind (run row20822Orientation.signs 19 0xa871a184a871a8b7ba71b193b980b398b097b980b097b9807230b097a174b073748172517031))).map Grid.toRows)
private def box20822_8_gram6_run0 : Option (Grid 12) := box20822_8_gram6_run0Rows.map Grid.ofRows
private theorem box20822_8_gram6_run0_eq : (box20822_8_gram2_right.bind (run row20822Orientation.signs 19 0xa871a184a871a8b7ba71b193b980b398b097b980b097b9807230b097a174b073748172517031)) = box20822_8_gram6_run0 := by decide +kernel

private theorem box20822_8_gram6_run : box20822_8_gram2_right.bind (run row20822Orientation.signs 19 0xa871a184a871a8b7ba71b193b980b398b097b980b097b9807230b097a174b073748172517031) = box20822_8_gram6_run0 :=
  box20822_8_gram6_run0_eq

private def box20822_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram6_run0 0 0 1 9 (188681641238010) false).map Grid.toRows)
private def box20822_8_gram6_left : Option (Grid 12) := box20822_8_gram6_leftRows.map Grid.ofRows
private theorem box20822_8_gram6_left_eq : splitChild? row20822Orientation.signs box20822_8_gram6_run0 0 0 1 9 (188681641238010) false = box20822_8_gram6_left := by decide +kernel

private def box20822_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_8_gram6_run0 0 0 1 9 (188681641238010) true).map Grid.toRows)
private def box20822_8_gram6_right : Option (Grid 12) := box20822_8_gram6_rightRows.map Grid.ofRows
private theorem box20822_8_gram6_right_eq : splitChild? row20822Orientation.signs box20822_8_gram6_run0 0 0 1 9 (188681641238010) true = box20822_8_gram6_right := by decide +kernel

private def box20822_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram6_left.bind (run row20822Orientation.signs 32 0x7196617276a172a121306120321021a6a29661946094a184643264814381a971a871a27184908640612042a6a29661946094a18464814081a971a871a27142318490864042106194a184648143814081a87187318031849086406194a18464a381938093439192719031))).map Grid.toRows)
private def box20822_8_gram7_run0 : Option (Grid 12) := box20822_8_gram7_run0Rows.map Grid.ofRows
private theorem box20822_8_gram7_run0_eq : (box20822_8_gram6_left.bind (run row20822Orientation.signs 32 0x7196617276a172a121306120321021a6a29661946094a184643264814381a971a871a27184908640612042a6a29661946094a18464814081a971a871a27142318490864042106194a184648143814081a87187318031849086406194a18464a381938093439192719031)) = box20822_8_gram7_run0 := by decide +kernel

private def box20822_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram7_run0.bind (run row20822Orientation.signs 21 0x7196617276a172a121306120321021a6a29661946094a184643264814381a971a871a271849086406120))).map Grid.toRows)
private def box20822_8_gram7_run32 : Option (Grid 12) := box20822_8_gram7_run32Rows.map Grid.ofRows
private theorem box20822_8_gram7_run32_eq : (box20822_8_gram7_run0.bind (run row20822Orientation.signs 21 0x7196617276a172a121306120321021a6a29661946094a184643264814381a971a871a271849086406120)) = box20822_8_gram7_run32 := by decide +kernel

private theorem box20822_8_gram7_run : box20822_8_gram6_left.bind (run row20822Orientation.signs 53 0x7196617276a172a121306120321021a6a29661946094a184643264814381a971a871a27184908640612042a6a29661946094a18464814081a971a871a27142318490864042106194a184648143814081a87187318031849086406194a18464a381938093439192719031) = box20822_8_gram7_run32 :=
  run_from_eq row20822Orientation.signs 32 21 0x7196617276a172a121306120321021a6a29661946094a184643264814381a971a871a27184908640612042a6a29661946094a18464814081a971a871a27142318490864042106194a184648143814081a87187318031849086406194a18464a381938093439192719031 box20822_8_gram7_run0_eq (box20822_8_gram7_run32_eq)

def box20822_8_gram7 : Tree 12 := .close 53 0x7196617276a172a121306120321021a6a29661946094a184643264814381a971a871a27184908640612042a6a29661946094a18464814081a971a871a27142318490864042106194a184648143814081a87187318031849086406194a18464a381938093439192719031
private theorem box20822_8_gram7_checked : box20822_8_gram7.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box20822_8_gram7_run (by decide +kernel)

private def box20822_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram6_right.bind (run row20822Orientation.signs 32 0x312021a7a296a184a971a8719271729092a6a896a184a971a871a271a896a184a971a871a941a18487b386434381a8718490b398b397a18464939783408187318490b9808193809343919031))).map Grid.toRows)
private def box20822_8_gram8_run0 : Option (Grid 12) := box20822_8_gram8_run0Rows.map Grid.ofRows
private theorem box20822_8_gram8_run0_eq : (box20822_8_gram6_right.bind (run row20822Orientation.signs 32 0x312021a7a296a184a971a8719271729092a6a896a184a971a871a271a896a184a971a871a941a18487b386434381a8718490b398b397a18464939783408187318490b9808193809343919031)) = box20822_8_gram8_run0 := by decide +kernel

private def box20822_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_8_gram8_run0.bind (run row20822Orientation.signs 6 0x312021a7a296a184a971a871))).map Grid.toRows)
private def box20822_8_gram8_run32 : Option (Grid 12) := box20822_8_gram8_run32Rows.map Grid.ofRows
private theorem box20822_8_gram8_run32_eq : (box20822_8_gram8_run0.bind (run row20822Orientation.signs 6 0x312021a7a296a184a971a871)) = box20822_8_gram8_run32 := by decide +kernel

private theorem box20822_8_gram8_run : box20822_8_gram6_right.bind (run row20822Orientation.signs 38 0x312021a7a296a184a971a8719271729092a6a896a184a971a871a271a896a184a971a871a941a18487b386434381a8718490b398b397a18464939783408187318490b9808193809343919031) = box20822_8_gram8_run32 :=
  run_from_eq row20822Orientation.signs 32 6 0x312021a7a296a184a971a8719271729092a6a896a184a971a871a271a896a184a971a871a941a18487b386434381a8718490b398b397a18464939783408187318490b9808193809343919031 box20822_8_gram8_run0_eq (box20822_8_gram8_run32_eq)

def box20822_8_gram8 : Tree 12 := .close 38 0x312021a7a296a184a971a8719271729092a6a896a184a971a871a271a896a184a971a871a941a18487b386434381a8718490b398b397a18464939783408187318490b9808193809343919031
private theorem box20822_8_gram8_checked : box20822_8_gram8.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box20822_8_gram8_run (by decide +kernel)

def box20822_8_gram6 : Tree 12 := .split 19 0xa871a184a871a8b7ba71b193b980b398b097b980b097b9807230b097a174b073748172517031 1 9 (188681641238010) box20822_8_gram7 box20822_8_gram8
private theorem box20822_8_gram6_checked : box20822_8_gram6.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box20822_8_gram6_run box20822_8_gram6_left_eq box20822_8_gram6_right_eq box20822_8_gram7_checked box20822_8_gram8_checked

def box20822_8_gram2 : Tree 12 := .split 21 0x2130321021536152653260328490213032102153408180318490213032108193b9832153903121303210 1 7 (51147778232861) box20822_8_gram3 box20822_8_gram6
private theorem box20822_8_gram2_checked : box20822_8_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_8_gram2_run box20822_8_gram2_left_eq box20822_8_gram2_right_eq box20822_8_gram3_checked box20822_8_gram6_checked

def box20822_8_gram0 : Tree 12 := .split 20 0x2153213032102153213032102153213032102153213032102153b3974081ba713260723021303210 1 9 (169142168454313) box20822_8_gram1 box20822_8_gram2
private theorem box20822_8_gram0_checked : box20822_8_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_8_start = true :=
  Tree.checkToFrom_split_eq box20822_8_gram0_run box20822_8_gram0_left_eq box20822_8_gram0_right_eq box20822_8_gram1_checked box20822_8_gram2_checked

def box20822_8 : CoherenceTree 12 := .box box20822_8_gram0

theorem box20822_8_checked : box20822_8.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box20822_8_gram0)
    box20822_8_start_eq box20822_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
