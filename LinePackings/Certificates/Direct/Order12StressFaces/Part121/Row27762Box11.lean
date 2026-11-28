module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27762_11_start : Option (Grid 12) := box27762_11_startRows.map Grid.ofRows
private theorem box27762_11_start_eq : (some (angleStart row27762Pattern row27762Cuts (209329421742506, 209698857649439))) = box27762_11_start := by decide +kernel

private def box27762_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_start.bind (run row27762Orientation.signs 7 0x618787a187bab1a5526373826042))).map Grid.toRows)
private def box27762_11_gram0_run0 : Option (Grid 12) := box27762_11_gram0_run0Rows.map Grid.ofRows
private theorem box27762_11_gram0_run0_eq : (box27762_11_start.bind (run row27762Orientation.signs 7 0x618787a187bab1a5526373826042)) = box27762_11_gram0_run0 := by decide +kernel

private theorem box27762_11_gram0_run : box27762_11_start.bind (run row27762Orientation.signs 7 0x618787a187bab1a5526373826042) = box27762_11_gram0_run0 :=
  box27762_11_gram0_run0_eq

private def box27762_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram0_run0 0 0 5 7 (-126491482290291) false).map Grid.toRows)
private def box27762_11_gram0_left : Option (Grid 12) := box27762_11_gram0_leftRows.map Grid.ofRows
private theorem box27762_11_gram0_left_eq : splitChild? row27762Orientation.signs box27762_11_gram0_run0 0 0 5 7 (-126491482290291) false = box27762_11_gram0_left := by decide +kernel

private def box27762_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram0_run0 0 0 5 7 (-126491482290291) true).map Grid.toRows)
private def box27762_11_gram0_right : Option (Grid 12) := box27762_11_gram0_rightRows.map Grid.ofRows
private theorem box27762_11_gram0_right_eq : splitChild? row27762Orientation.signs box27762_11_gram0_run0 0 0 5 7 (-126491482290291) true = box27762_11_gram0_right := by decide +kernel

private def box27762_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram0_left.bind (run row27762Orientation.signs 14 0x51424251213052b7328732b5b39573659574756476b252b797b5b275))).map Grid.toRows)
private def box27762_11_gram1_run0 : Option (Grid 12) := box27762_11_gram1_run0Rows.map Grid.ofRows
private theorem box27762_11_gram1_run0_eq : (box27762_11_gram0_left.bind (run row27762Orientation.signs 14 0x51424251213052b7328732b5b39573659574756476b252b797b5b275)) = box27762_11_gram1_run0 := by decide +kernel

private theorem box27762_11_gram1_run : box27762_11_gram0_left.bind (run row27762Orientation.signs 14 0x51424251213052b7328732b5b39573659574756476b252b797b5b275) = box27762_11_gram1_run0 :=
  box27762_11_gram1_run0_eq

def box27762_11_gram1 : Tree 12 := .close 14 0x51424251213052b7328732b5b39573659574756476b252b797b5b275
private theorem box27762_11_gram1_checked : box27762_11_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box27762_11_gram1_run (by decide +kernel)

private def box27762_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram0_right.bind (run row27762Orientation.signs 2 0x70949754))).map Grid.toRows)
private def box27762_11_gram2_run0 : Option (Grid 12) := box27762_11_gram2_run0Rows.map Grid.ofRows
private theorem box27762_11_gram2_run0_eq : (box27762_11_gram0_right.bind (run row27762Orientation.signs 2 0x70949754)) = box27762_11_gram2_run0 := by decide +kernel

private theorem box27762_11_gram2_run : box27762_11_gram0_right.bind (run row27762Orientation.signs 2 0x70949754) = box27762_11_gram2_run0 :=
  box27762_11_gram2_run0_eq

private def box27762_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram2_run0 0 0 6 7 (94305158816232) false).map Grid.toRows)
private def box27762_11_gram2_left : Option (Grid 12) := box27762_11_gram2_leftRows.map Grid.ofRows
private theorem box27762_11_gram2_left_eq : splitChild? row27762Orientation.signs box27762_11_gram2_run0 0 0 6 7 (94305158816232) false = box27762_11_gram2_left := by decide +kernel

private def box27762_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram2_run0 0 0 6 7 (94305158816232) true).map Grid.toRows)
private def box27762_11_gram2_right : Option (Grid 12) := box27762_11_gram2_rightRows.map Grid.ofRows
private theorem box27762_11_gram2_right_eq : splitChild? row27762Orientation.signs box27762_11_gram2_run0 0 0 6 7 (94305158816232) true = box27762_11_gram2_right := by decide +kernel

private def box27762_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram2_left.bind (run row27762Orientation.signs 5 0x2130328080428476b276))).map Grid.toRows)
private def box27762_11_gram3_run0 : Option (Grid 12) := box27762_11_gram3_run0Rows.map Grid.ofRows
private theorem box27762_11_gram3_run0_eq : (box27762_11_gram2_left.bind (run row27762Orientation.signs 5 0x2130328080428476b276)) = box27762_11_gram3_run0 := by decide +kernel

private theorem box27762_11_gram3_run : box27762_11_gram2_left.bind (run row27762Orientation.signs 5 0x2130328080428476b276) = box27762_11_gram3_run0 :=
  box27762_11_gram3_run0_eq

private def box27762_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram3_run0 0 0 5 7 (-89331267825666) false).map Grid.toRows)
private def box27762_11_gram3_left : Option (Grid 12) := box27762_11_gram3_leftRows.map Grid.ofRows
private theorem box27762_11_gram3_left_eq : splitChild? row27762Orientation.signs box27762_11_gram3_run0 0 0 5 7 (-89331267825666) false = box27762_11_gram3_left := by decide +kernel

private def box27762_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram3_run0 0 0 5 7 (-89331267825666) true).map Grid.toRows)
private def box27762_11_gram3_right : Option (Grid 12) := box27762_11_gram3_rightRows.map Grid.ofRows
private theorem box27762_11_gram3_right_eq : splitChild? row27762Orientation.signs box27762_11_gram3_run0 0 0 5 7 (-89331267825666) true = box27762_11_gram3_right := by decide +kernel

private def box27762_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram3_left.bind (run row27762Orientation.signs 2 0xb1757154))).map Grid.toRows)
private def box27762_11_gram4_run0 : Option (Grid 12) := box27762_11_gram4_run0Rows.map Grid.ofRows
private theorem box27762_11_gram4_run0_eq : (box27762_11_gram3_left.bind (run row27762Orientation.signs 2 0xb1757154)) = box27762_11_gram4_run0 := by decide +kernel

private theorem box27762_11_gram4_run : box27762_11_gram3_left.bind (run row27762Orientation.signs 2 0xb1757154) = box27762_11_gram4_run0 :=
  box27762_11_gram4_run0_eq

private def box27762_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram4_run0 0 0 6 7 (62090765384917) false).map Grid.toRows)
private def box27762_11_gram4_left : Option (Grid 12) := box27762_11_gram4_leftRows.map Grid.ofRows
private theorem box27762_11_gram4_left_eq : splitChild? row27762Orientation.signs box27762_11_gram4_run0 0 0 6 7 (62090765384917) false = box27762_11_gram4_left := by decide +kernel

private def box27762_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_11_gram4_run0 0 0 6 7 (62090765384917) true).map Grid.toRows)
private def box27762_11_gram4_right : Option (Grid 12) := box27762_11_gram4_rightRows.map Grid.ofRows
private theorem box27762_11_gram4_right_eq : splitChild? row27762Orientation.signs box27762_11_gram4_run0 0 0 6 7 (62090765384917) true = box27762_11_gram4_right := by decide +kernel

private def box27762_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram4_left.bind (run row27762Orientation.signs 1 0xb762))).map Grid.toRows)
private def box27762_11_gram5_run0 : Option (Grid 12) := box27762_11_gram5_run0Rows.map Grid.ofRows
private theorem box27762_11_gram5_run0_eq : (box27762_11_gram4_left.bind (run row27762Orientation.signs 1 0xb762)) = box27762_11_gram5_run0 := by decide +kernel

private theorem box27762_11_gram5_run : box27762_11_gram4_left.bind (run row27762Orientation.signs 1 0xb762) = box27762_11_gram5_run0 :=
  box27762_11_gram5_run0_eq

def box27762_11_gram5 : Tree 12 := .close 1 0xb762
private theorem box27762_11_gram5_checked : box27762_11_gram5.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27762_11_gram5_run (by decide +kernel)

private def box27762_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram4_right.bind (run row27762Orientation.signs 18 0xb593b372b571732153212130321021b7b172b1622130321021b7b1626187b27652766175))).map Grid.toRows)
private def box27762_11_gram6_run0 : Option (Grid 12) := box27762_11_gram6_run0Rows.map Grid.ofRows
private theorem box27762_11_gram6_run0_eq : (box27762_11_gram4_right.bind (run row27762Orientation.signs 18 0xb593b372b571732153212130321021b7b172b1622130321021b7b1626187b27652766175)) = box27762_11_gram6_run0 := by decide +kernel

private theorem box27762_11_gram6_run : box27762_11_gram4_right.bind (run row27762Orientation.signs 18 0xb593b372b571732153212130321021b7b172b1622130321021b7b1626187b27652766175) = box27762_11_gram6_run0 :=
  box27762_11_gram6_run0_eq

def box27762_11_gram6 : Tree 12 := .close 18 0xb593b372b571732153212130321021b7b172b1622130321021b7b1626187b27652766175
private theorem box27762_11_gram6_checked : box27762_11_gram6.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27762_11_gram6_run (by decide +kernel)

def box27762_11_gram4 : Tree 12 := .split 2 0xb1757154 6 7 (62090765384917) box27762_11_gram5 box27762_11_gram6
private theorem box27762_11_gram4_checked : box27762_11_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27762_11_gram4_run box27762_11_gram4_left_eq box27762_11_gram4_right_eq box27762_11_gram5_checked box27762_11_gram6_checked

private def box27762_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram3_right.bind (run row27762Orientation.signs 26 0x9072974270429231429092402130321021b7b17591759253b16252a12130321021b7a1757094b16275a192b797b571a561759754))).map Grid.toRows)
private def box27762_11_gram7_run0 : Option (Grid 12) := box27762_11_gram7_run0Rows.map Grid.ofRows
private theorem box27762_11_gram7_run0_eq : (box27762_11_gram3_right.bind (run row27762Orientation.signs 26 0x9072974270429231429092402130321021b7b17591759253b16252a12130321021b7a1757094b16275a192b797b571a561759754)) = box27762_11_gram7_run0 := by decide +kernel

private theorem box27762_11_gram7_run : box27762_11_gram3_right.bind (run row27762Orientation.signs 26 0x9072974270429231429092402130321021b7b17591759253b16252a12130321021b7a1757094b16275a192b797b571a561759754) = box27762_11_gram7_run0 :=
  box27762_11_gram7_run0_eq

def box27762_11_gram7 : Tree 12 := .close 26 0x9072974270429231429092402130321021b7b17591759253b16252a12130321021b7a1757094b16275a192b797b571a561759754
private theorem box27762_11_gram7_checked : box27762_11_gram7.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box27762_11_gram7_run (by decide +kernel)

def box27762_11_gram3 : Tree 12 := .split 5 0x2130328080428476b276 5 7 (-89331267825666) box27762_11_gram4 box27762_11_gram7
private theorem box27762_11_gram3_checked : box27762_11_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27762_11_gram3_run box27762_11_gram3_left_eq box27762_11_gram3_right_eq box27762_11_gram4_checked box27762_11_gram7_checked

private def box27762_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram2_right.bind (run row27762Orientation.signs 32 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a165709460727681a67187614061618761a570949764a67187619640618761a56072a67187613280618761a5709497644382a671876196406187847661a5a67460727062))).map Grid.toRows)
private def box27762_11_gram8_run0 : Option (Grid 12) := box27762_11_gram8_run0Rows.map Grid.ofRows
private theorem box27762_11_gram8_run0_eq : (box27762_11_gram2_right.bind (run row27762Orientation.signs 32 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a165709460727681a67187614061618761a570949764a67187619640618761a56072a67187613280618761a5709497644382a671876196406187847661a5a67460727062)) = box27762_11_gram8_run0 := by decide +kernel

private def box27762_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram8_run0.bind (run row27762Orientation.signs 32 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a1657094))).map Grid.toRows)
private def box27762_11_gram8_run32 : Option (Grid 12) := box27762_11_gram8_run32Rows.map Grid.ofRows
private theorem box27762_11_gram8_run32_eq : (box27762_11_gram8_run0.bind (run row27762Orientation.signs 32 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a1657094)) = box27762_11_gram8_run32 := by decide +kernel

private def box27762_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_11_gram8_run32.bind (run row27762Orientation.signs 27 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a5))).map Grid.toRows)
private def box27762_11_gram8_run64 : Option (Grid 12) := box27762_11_gram8_run64Rows.map Grid.ofRows
private theorem box27762_11_gram8_run64_eq : (box27762_11_gram8_run32.bind (run row27762Orientation.signs 27 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a5)) = box27762_11_gram8_run64 := by decide +kernel

private theorem box27762_11_gram8_run : box27762_11_gram2_right.bind (run row27762Orientation.signs 91 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a165709460727681a67187614061618761a570949764a67187619640618761a56072a67187613280618761a5709497644382a671876196406187847661a5a67460727062) = box27762_11_gram8_run64 :=
  run_from_eq row27762Orientation.signs 32 59 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a165709460727681a67187614061618761a570949764a67187619640618761a56072a67187613280618761a5709497644382a671876196406187847661a5a67460727062 box27762_11_gram8_run0_eq (run_from_eq row27762Orientation.signs 32 27 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a1657094 box27762_11_gram8_run32_eq (box27762_11_gram8_run64_eq))

def box27762_11_gram8 : Tree 12 := .close 91 0x40b9b49797b69672b0729762924096b792b797b67094976492534061645196403240321096b792b7618797b6b2765276217664a561a59764607275a1a6817681a6718761406143909640213096b7618797b6a47661a5a165709497646072a6817681a671876140616451964096b7618761a5a165709460727681a67187614061618761a570949764a67187619640618761a56072a67187613280618761a5709497644382a671876196406187847661a5a67460727062
private theorem box27762_11_gram8_checked : box27762_11_gram8.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box27762_11_gram8_run (by decide +kernel)

def box27762_11_gram2 : Tree 12 := .split 2 0x70949754 6 7 (94305158816232) box27762_11_gram3 box27762_11_gram8
private theorem box27762_11_gram2_checked : box27762_11_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27762_11_gram2_run box27762_11_gram2_left_eq box27762_11_gram2_right_eq box27762_11_gram3_checked box27762_11_gram8_checked

def box27762_11_gram0 : Tree 12 := .split 7 0x618787a187bab1a5526373826042 5 7 (-126491482290291) box27762_11_gram1 box27762_11_gram2
private theorem box27762_11_gram0_checked : box27762_11_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_11_start = true :=
  Tree.checkToFrom_split_eq box27762_11_gram0_run box27762_11_gram0_left_eq box27762_11_gram0_right_eq box27762_11_gram1_checked box27762_11_gram2_checked

def box27762_11 : CoherenceTree 12 := .box box27762_11_gram0

theorem box27762_11_checked : box27762_11.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27762_11_gram0)
    box27762_11_start_eq box27762_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
