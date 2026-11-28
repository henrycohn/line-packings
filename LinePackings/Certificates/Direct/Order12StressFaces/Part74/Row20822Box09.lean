module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box20822_9_start : Option (Grid 12) := box20822_9_startRows.map Grid.ofRows
private theorem box20822_9_start_eq : (some (angleStart row20822Pattern row20822Cuts (208221114021707, 208590549928640))) = box20822_9_start := by decide +kernel

private def box20822_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_start.bind (run row20822Orientation.signs 14 0x21303210215321303210b397765321534081ba713260723021303210))).map Grid.toRows)
private def box20822_9_gram0_run0 : Option (Grid 12) := box20822_9_gram0_run0Rows.map Grid.ofRows
private theorem box20822_9_gram0_run0_eq : (box20822_9_start.bind (run row20822Orientation.signs 14 0x21303210215321303210b397765321534081ba713260723021303210)) = box20822_9_gram0_run0 := by decide +kernel

private theorem box20822_9_gram0_run : box20822_9_start.bind (run row20822Orientation.signs 14 0x21303210215321303210b397765321534081ba713260723021303210) = box20822_9_gram0_run0 :=
  box20822_9_gram0_run0_eq

private def box20822_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram0_run0 0 0 1 9 (169529791457216) false).map Grid.toRows)
private def box20822_9_gram0_left : Option (Grid 12) := box20822_9_gram0_leftRows.map Grid.ofRows
private theorem box20822_9_gram0_left_eq : splitChild? row20822Orientation.signs box20822_9_gram0_run0 0 0 1 9 (169529791457216) false = box20822_9_gram0_left := by decide +kernel

private def box20822_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram0_run0 0 0 1 9 (169529791457216) true).map Grid.toRows)
private def box20822_9_gram0_right : Option (Grid 12) := box20822_9_gram0_rightRows.map Grid.ofRows
private theorem box20822_9_gram0_right_eq : splitChild? row20822Orientation.signs box20822_9_gram0_run0 0 0 1 9 (169529791457216) true = box20822_9_gram0_right := by decide +kernel

private def box20822_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram0_left.bind (run row20822Orientation.signs 32 0x63212130321061942163613264312130612032106194609421636431213061203210619460942153603264814081849086402130612032106194609464a3215360324381408184902130321081932153903121303210))).map Grid.toRows)
private def box20822_9_gram1_run0 : Option (Grid 12) := box20822_9_gram1_run0Rows.map Grid.ofRows
private theorem box20822_9_gram1_run0_eq : (box20822_9_gram0_left.bind (run row20822Orientation.signs 32 0x63212130321061942163613264312130612032106194609421636431213061203210619460942153603264814081849086402130612032106194609464a3215360324381408184902130321081932153903121303210)) = box20822_9_gram1_run0 := by decide +kernel

private def box20822_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram1_run0.bind (run row20822Orientation.signs 11 0x63212130321061942163613264312130612032106194))).map Grid.toRows)
private def box20822_9_gram1_run32 : Option (Grid 12) := box20822_9_gram1_run32Rows.map Grid.ofRows
private theorem box20822_9_gram1_run32_eq : (box20822_9_gram1_run0.bind (run row20822Orientation.signs 11 0x63212130321061942163613264312130612032106194)) = box20822_9_gram1_run32 := by decide +kernel

private theorem box20822_9_gram1_run : box20822_9_gram0_left.bind (run row20822Orientation.signs 43 0x63212130321061942163613264312130612032106194609421636431213061203210619460942153603264814081849086402130612032106194609464a3215360324381408184902130321081932153903121303210) = box20822_9_gram1_run32 :=
  run_from_eq row20822Orientation.signs 32 11 0x63212130321061942163613264312130612032106194609421636431213061203210619460942153603264814081849086402130612032106194609464a3215360324381408184902130321081932153903121303210 box20822_9_gram1_run0_eq (box20822_9_gram1_run32_eq)

def box20822_9_gram1 : Tree 12 := .close 43 0x63212130321061942163613264312130612032106194609421636431213061203210619460942153603264814081849086402130612032106194609464a3215360324381408184902130321081932153903121303210
private theorem box20822_9_gram1_checked : box20822_9_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_9_gram1_run (by decide +kernel)

private def box20822_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram0_right.bind (run row20822Orientation.signs 21 0x21303210b983215360322130321021534081849021303210408180318490213032108193215390313210))).map Grid.toRows)
private def box20822_9_gram2_run0 : Option (Grid 12) := box20822_9_gram2_run0Rows.map Grid.ofRows
private theorem box20822_9_gram2_run0_eq : (box20822_9_gram0_right.bind (run row20822Orientation.signs 21 0x21303210b983215360322130321021534081849021303210408180318490213032108193215390313210)) = box20822_9_gram2_run0 := by decide +kernel

private theorem box20822_9_gram2_run : box20822_9_gram0_right.bind (run row20822Orientation.signs 21 0x21303210b983215360322130321021534081849021303210408180318490213032108193215390313210) = box20822_9_gram2_run0 :=
  box20822_9_gram2_run0_eq

private def box20822_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram2_run0 0 0 1 7 (52156982834565) false).map Grid.toRows)
private def box20822_9_gram2_left : Option (Grid 12) := box20822_9_gram2_leftRows.map Grid.ofRows
private theorem box20822_9_gram2_left_eq : splitChild? row20822Orientation.signs box20822_9_gram2_run0 0 0 1 7 (52156982834565) false = box20822_9_gram2_left := by decide +kernel

private def box20822_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram2_run0 0 0 1 7 (52156982834565) true).map Grid.toRows)
private def box20822_9_gram2_right : Option (Grid 12) := box20822_9_gram2_rightRows.map Grid.ofRows
private theorem box20822_9_gram2_right_eq : splitChild? row20822Orientation.signs box20822_9_gram2_run0 0 0 1 7 (52156982834565) true = box20822_9_gram2_right := by decide +kernel

private def box20822_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram2_left.bind (run row20822Orientation.signs 14 0xb39864977481a8718490a8b7a1749783b07380737481725187317031))).map Grid.toRows)
private def box20822_9_gram3_run0 : Option (Grid 12) := box20822_9_gram3_run0Rows.map Grid.ofRows
private theorem box20822_9_gram3_run0_eq : (box20822_9_gram2_left.bind (run row20822Orientation.signs 14 0xb39864977481a8718490a8b7a1749783b07380737481725187317031)) = box20822_9_gram3_run0 := by decide +kernel

private theorem box20822_9_gram3_run : box20822_9_gram2_left.bind (run row20822Orientation.signs 14 0xb39864977481a8718490a8b7a1749783b07380737481725187317031) = box20822_9_gram3_run0 :=
  box20822_9_gram3_run0_eq

private def box20822_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram3_run0 0 0 1 9 (189060170692928) false).map Grid.toRows)
private def box20822_9_gram3_left : Option (Grid 12) := box20822_9_gram3_leftRows.map Grid.ofRows
private theorem box20822_9_gram3_left_eq : splitChild? row20822Orientation.signs box20822_9_gram3_run0 0 0 1 9 (189060170692928) false = box20822_9_gram3_left := by decide +kernel

private def box20822_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram3_run0 0 0 1 9 (189060170692928) true).map Grid.toRows)
private def box20822_9_gram3_right : Option (Grid 12) := box20822_9_gram3_rightRows.map Grid.ofRows
private theorem box20822_9_gram3_right_eq : splitChild? row20822Orientation.signs box20822_9_gram3_run0 0 0 1 9 (189060170692928) true = box20822_9_gram3_right := by decide +kernel

private def box20822_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram3_left.bind (run row20822Orientation.signs 32 0x632121303210619721979276617276a172a1a2716120619792a6a2966094a184726376a1a971a871a27184906120649761946094a184978374814081a871873184907230a1848193709392319031))).map Grid.toRows)
private def box20822_9_gram4_run0 : Option (Grid 12) := box20822_9_gram4_run0Rows.map Grid.ofRows
private theorem box20822_9_gram4_run0_eq : (box20822_9_gram3_left.bind (run row20822Orientation.signs 32 0x632121303210619721979276617276a172a1a2716120619792a6a2966094a184726376a1a971a871a27184906120649761946094a184978374814081a871873184907230a1848193709392319031)) = box20822_9_gram4_run0 := by decide +kernel

private def box20822_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram4_run0.bind (run row20822Orientation.signs 7 0x6321213032106197219792766172))).map Grid.toRows)
private def box20822_9_gram4_run32 : Option (Grid 12) := box20822_9_gram4_run32Rows.map Grid.ofRows
private theorem box20822_9_gram4_run32_eq : (box20822_9_gram4_run0.bind (run row20822Orientation.signs 7 0x6321213032106197219792766172)) = box20822_9_gram4_run32 := by decide +kernel

private theorem box20822_9_gram4_run : box20822_9_gram3_left.bind (run row20822Orientation.signs 39 0x632121303210619721979276617276a172a1a2716120619792a6a2966094a184726376a1a971a871a27184906120649761946094a184978374814081a871873184907230a1848193709392319031) = box20822_9_gram4_run32 :=
  run_from_eq row20822Orientation.signs 32 7 0x632121303210619721979276617276a172a1a2716120619792a6a2966094a184726376a1a971a871a27184906120649761946094a184978374814081a871873184907230a1848193709392319031 box20822_9_gram4_run0_eq (box20822_9_gram4_run32_eq)

def box20822_9_gram4 : Tree 12 := .close 39 0x632121303210619721979276617276a172a1a2716120619792a6a2966094a184726376a1a971a871a27184906120649761946094a184978374814081a871873184907230a1848193709392319031
private theorem box20822_9_gram4_checked : box20822_9_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box20822_9_gram4_run (by decide +kernel)

private def box20822_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram3_right.bind (run row20822Orientation.signs 32 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8a8b7ba71b197a184a8719541854154318490b980421075b8a8b76197b097a18497834381408185418731543180318490b980b09781938093b983439192319031))).map Grid.toRows)
private def box20822_9_gram5_run0 : Option (Grid 12) := box20822_9_gram5_run0Rows.map Grid.ofRows
private theorem box20822_9_gram5_run0_eq : (box20822_9_gram3_right.bind (run row20822Orientation.signs 32 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8a8b7ba71b197a184a8719541854154318490b980421075b8a8b76197b097a18497834381408185418731543180318490b980b09781938093b983439192319031)) = box20822_9_gram5_run0 := by decide +kernel

private def box20822_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram5_run0.bind (run row20822Orientation.signs 32 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8))).map Grid.toRows)
private def box20822_9_gram5_run32 : Option (Grid 12) := box20822_9_gram5_run32Rows.map Grid.ofRows
private theorem box20822_9_gram5_run32_eq : (box20822_9_gram5_run0.bind (run row20822Orientation.signs 32 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8)) = box20822_9_gram5_run32 := by decide +kernel

private def box20822_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram5_run32.bind (run row20822Orientation.signs 28 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a192314231729021303210))).map Grid.toRows)
private def box20822_9_gram5_run64 : Option (Grid 12) := box20822_9_gram5_run64Rows.map Grid.ofRows
private theorem box20822_9_gram5_run64_eq : (box20822_9_gram5_run32.bind (run row20822Orientation.signs 28 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a192314231729021303210)) = box20822_9_gram5_run64 := by decide +kernel

private theorem box20822_9_gram5_run : box20822_9_gram3_right.bind (run row20822Orientation.signs 92 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8a8b7ba71b197a184a8719541854154318490b980421075b8a8b76197b097a18497834381408185418731543180318490b980b09781938093b983439192319031) = box20822_9_gram5_run64 :=
  run_from_eq row20822Orientation.signs 32 60 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8a8b7ba71b197a184a8719541854154318490b980421075b8a8b76197b097a18497834381408185418731543180318490b980b09781938093b983439192319031 box20822_9_gram5_run0_eq (run_from_eq row20822Orientation.signs 32 28 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8 box20822_9_gram5_run32_eq (box20822_9_gram5_run64_eq))

def box20822_9_gram5 : Tree 12 := .close 92 0x87b587939762753276a1927172618541542142902130321075b961974296957692762176a18472636172653276a19231423172902130321075b96197a89692762176a1847263617286a176a1a8716197a896a1847263617286a176a1a971a871a9416197a184726376a1a871a184a87161a4a184a87195b8a8b7ba71b197a184a8719541854154318490b980421075b8a8b76197b097a18497834381408185418731543180318490b980b09781938093b983439192319031
private theorem box20822_9_gram5_checked : box20822_9_gram5.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box20822_9_gram5_run (by decide +kernel)

def box20822_9_gram3 : Tree 12 := .split 14 0xb39864977481a8718490a8b7a1749783b07380737481725187317031 1 9 (189060170692928) box20822_9_gram4 box20822_9_gram5
private theorem box20822_9_gram3_checked : box20822_9_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box20822_9_gram3_run box20822_9_gram3_left_eq box20822_9_gram3_right_eq box20822_9_gram4_checked box20822_9_gram5_checked

private def box20822_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram2_right.bind (run row20822Orientation.signs 30 0xa871a184a871a8b7a184ba71a871a8b7a184b193ba71b980b398a8b7b097b193ba71b980b398b097b980b097b980b097b9807230a174b07372517031))).map Grid.toRows)
private def box20822_9_gram6_run0 : Option (Grid 12) := box20822_9_gram6_run0Rows.map Grid.ofRows
private theorem box20822_9_gram6_run0_eq : (box20822_9_gram2_right.bind (run row20822Orientation.signs 30 0xa871a184a871a8b7a184ba71a871a8b7a184b193ba71b980b398a8b7b097b193ba71b980b398b097b980b097b980b097b9807230a174b07372517031)) = box20822_9_gram6_run0 := by decide +kernel

private theorem box20822_9_gram6_run : box20822_9_gram2_right.bind (run row20822Orientation.signs 30 0xa871a184a871a8b7a184ba71a871a8b7a184b193ba71b980b398a8b7b097b193ba71b980b398b097b980b097b980b097b9807230a174b07372517031) = box20822_9_gram6_run0 :=
  box20822_9_gram6_run0_eq

private def box20822_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram6_run0 0 0 1 9 (189060170692928) false).map Grid.toRows)
private def box20822_9_gram6_left : Option (Grid 12) := box20822_9_gram6_leftRows.map Grid.ofRows
private theorem box20822_9_gram6_left_eq : splitChild? row20822Orientation.signs box20822_9_gram6_run0 0 0 1 9 (189060170692928) false = box20822_9_gram6_left := by decide +kernel

private def box20822_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_9_gram6_run0 0 0 1 9 (189060170692928) true).map Grid.toRows)
private def box20822_9_gram6_right : Option (Grid 12) := box20822_9_gram6_rightRows.map Grid.ofRows
private theorem box20822_9_gram6_right_eq : splitChild? row20822Orientation.signs box20822_9_gram6_run0 0 0 1 9 (189060170692928) true = box20822_9_gram6_right := by decide +kernel

private def box20822_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram6_left.bind (run row20822Orientation.signs 32 0x71966172763276a172a132402130321042a621a6a296a19461946172643276a172a1a971a271a9419240324042a6a2966194a184617276a164814381a971a871a27184908640612061946094a18464814081a8714231849086406120421061946094a18464a343814081a871873180318490a18481938093439192719031))).map Grid.toRows)
private def box20822_9_gram7_run0 : Option (Grid 12) := box20822_9_gram7_run0Rows.map Grid.ofRows
private theorem box20822_9_gram7_run0_eq : (box20822_9_gram6_left.bind (run row20822Orientation.signs 32 0x71966172763276a172a132402130321042a621a6a296a19461946172643276a172a1a971a271a9419240324042a6a2966194a184617276a164814381a971a871a27184908640612061946094a18464814081a8714231849086406120421061946094a18464a343814081a871873180318490a18481938093439192719031)) = box20822_9_gram7_run0 := by decide +kernel

private def box20822_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram7_run0.bind (run row20822Orientation.signs 31 0x71966172763276a172a132402130321042a621a6a296a19461946172643276a172a1a971a271a9419240324042a6a2966194a184617276a164814381a971))).map Grid.toRows)
private def box20822_9_gram7_run32 : Option (Grid 12) := box20822_9_gram7_run32Rows.map Grid.ofRows
private theorem box20822_9_gram7_run32_eq : (box20822_9_gram7_run0.bind (run row20822Orientation.signs 31 0x71966172763276a172a132402130321042a621a6a296a19461946172643276a172a1a971a271a9419240324042a6a2966194a184617276a164814381a971)) = box20822_9_gram7_run32 := by decide +kernel

private theorem box20822_9_gram7_run : box20822_9_gram6_left.bind (run row20822Orientation.signs 63 0x71966172763276a172a132402130321042a621a6a296a19461946172643276a172a1a971a271a9419240324042a6a2966194a184617276a164814381a971a871a27184908640612061946094a18464814081a8714231849086406120421061946094a18464a343814081a871873180318490a18481938093439192719031) = box20822_9_gram7_run32 :=
  run_from_eq row20822Orientation.signs 32 31 0x71966172763276a172a132402130321042a621a6a296a19461946172643276a172a1a971a271a9419240324042a6a2966194a184617276a164814381a971a871a27184908640612061946094a18464814081a8714231849086406120421061946094a18464a343814081a871873180318490a18481938093439192719031 box20822_9_gram7_run0_eq (box20822_9_gram7_run32_eq)

def box20822_9_gram7 : Tree 12 := .close 63 0x71966172763276a172a132402130321042a621a6a296a19461946172643276a172a1a971a271a9419240324042a6a2966194a184617276a164814381a971a871a27184908640612061946094a18464814081a8714231849086406120421061946094a18464a343814081a871873180318490a18481938093439192719031
private theorem box20822_9_gram7_checked : box20822_9_gram7.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box20822_9_gram7_run (by decide +kernel)

private def box20822_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram6_right.bind (run row20822Orientation.signs 32 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4a184a871957175b995b8a18487b3a8719541854154318490b980b3986098a8b7b397b097a1849783864343814081873180318490b9808193b093809343919031))).map Grid.toRows)
private def box20822_9_gram8_run0 : Option (Grid 12) := box20822_9_gram8_run0Rows.map Grid.ofRows
private theorem box20822_9_gram8_run0_eq : (box20822_9_gram6_right.bind (run row20822Orientation.signs 32 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4a184a871957175b995b8a18487b3a8719541854154318490b980b3986098a8b7b397b097a1849783864343814081873180318490b9808193b093809343919031)) = box20822_9_gram8_run0 := by decide +kernel

private def box20822_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram8_run0.bind (run row20822Orientation.signs 32 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4))).map Grid.toRows)
private def box20822_9_gram8_run32 : Option (Grid 12) := box20822_9_gram8_run32Rows.map Grid.ofRows
private theorem box20822_9_gram8_run32_eq : (box20822_9_gram8_run0.bind (run row20822Orientation.signs 32 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4)) = box20822_9_gram8_run32 := by decide +kernel

private def box20822_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_9_gram8_run32.bind (run row20822Orientation.signs 12 0x97629732763276a172a19241324142314290213032106197))).map Grid.toRows)
private def box20822_9_gram8_run64 : Option (Grid 12) := box20822_9_gram8_run64Rows.map Grid.ofRows
private theorem box20822_9_gram8_run64_eq : (box20822_9_gram8_run32.bind (run row20822Orientation.signs 12 0x97629732763276a172a19241324142314290213032106197)) = box20822_9_gram8_run64 := by decide +kernel

private theorem box20822_9_gram8_run : box20822_9_gram6_right.bind (run row20822Orientation.signs 76 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4a184a871957175b995b8a18487b3a8719541854154318490b980b3986098a8b7b397b097a1849783864343814081873180318490b9808193b093809343919031) = box20822_9_gram8_run64 :=
  run_from_eq row20822Orientation.signs 32 44 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4a184a871957175b995b8a18487b3a8719541854154318490b980b3986098a8b7b397b097a1849783864343814081873180318490b9808193b093809343919031 box20822_9_gram8_run0_eq (run_from_eq row20822Orientation.signs 32 12 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4 box20822_9_gram8_run32_eq (box20822_9_gram8_run64_eq))

def box20822_9_gram8 : Tree 12 := .close 76 0x97629732763276a172a19241324142314290213032106197219792a642a6a296a184617276a16481a971a871a2719271729021303210619792a6a8962175a194617276a1a971a2717251a94121306120321075b9217561a4a184a871957175b995b8a18487b3a8719541854154318490b980b3986098a8b7b397b097a1849783864343814081873180318490b9808193b093809343919031
private theorem box20822_9_gram8_checked : box20822_9_gram8.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box20822_9_gram8_run (by decide +kernel)

def box20822_9_gram6 : Tree 12 := .split 30 0xa871a184a871a8b7a184ba71a871a8b7a184b193ba71b980b398a8b7b097b193ba71b980b398b097b980b097b980b097b9807230a174b07372517031 1 9 (189060170692928) box20822_9_gram7 box20822_9_gram8
private theorem box20822_9_gram6_checked : box20822_9_gram6.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box20822_9_gram6_run box20822_9_gram6_left_eq box20822_9_gram6_right_eq box20822_9_gram7_checked box20822_9_gram8_checked

def box20822_9_gram2 : Tree 12 := .split 21 0x21303210b983215360322130321021534081849021303210408180318490213032108193215390313210 1 7 (52156982834565) box20822_9_gram3 box20822_9_gram6
private theorem box20822_9_gram2_checked : box20822_9_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_9_gram2_run box20822_9_gram2_left_eq box20822_9_gram2_right_eq box20822_9_gram3_checked box20822_9_gram6_checked

def box20822_9_gram0 : Tree 12 := .split 14 0x21303210215321303210b397765321534081ba713260723021303210 1 9 (169529791457216) box20822_9_gram1 box20822_9_gram2
private theorem box20822_9_gram0_checked : box20822_9_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_9_start = true :=
  Tree.checkToFrom_split_eq box20822_9_gram0_run box20822_9_gram0_left_eq box20822_9_gram0_right_eq box20822_9_gram1_checked box20822_9_gram2_checked

def box20822_9 : CoherenceTree 12 := .box box20822_9_gram0

theorem box20822_9_checked : box20822_9.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box20822_9_gram0)
    box20822_9_start_eq box20822_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
