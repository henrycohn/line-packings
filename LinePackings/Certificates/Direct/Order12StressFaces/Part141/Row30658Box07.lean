module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30658_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30658Pattern row30658Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30658_7_start : Option (Grid 12) := box30658_7_startRows.map Grid.ofRows
private theorem box30658_7_start_eq : (some (angleStart row30658Pattern row30658Cuts (208959985835573, 209329421742506))) = box30658_7_start := by decide +kernel

private def box30658_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_start.bind (run row30658Orientation.signs 32 0xa2875287b2a6826552a68061a2875287b4758265b073a07340b2708270626052b061a06154b782b742b7b4a7528791b6b2a69786b386b276a276827681a5768573856385a1856185b475a475b175a175817576ba75ba53b853a898a682a6b986a9867586b4865486b386538686b581b586a5a96563a2))).map Grid.toRows)
private def box30658_7_gram0_run0 : Option (Grid 12) := box30658_7_gram0_run0Rows.map Grid.ofRows
private theorem box30658_7_gram0_run0_eq : (box30658_7_start.bind (run row30658Orientation.signs 32 0xa2875287b2a6826552a68061a2875287b4758265b073a07340b2708270626052b061a06154b782b742b7b4a7528791b6b2a69786b386b276a276827681a5768573856385a1856185b475a475b175a175817576ba75ba53b853a898a682a6b986a9867586b4865486b386538686b581b586a5a96563a2)) = box30658_7_gram0_run0 := by decide +kernel

private def box30658_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram0_run0.bind (run row30658Orientation.signs 27 0xa2875287b2a6826552a68061a2875287b4758265b073a07340b2708270626052b061a06154b782b742b7b4a7528791b6b2a69786b386))).map Grid.toRows)
private def box30658_7_gram0_run32 : Option (Grid 12) := box30658_7_gram0_run32Rows.map Grid.ofRows
private theorem box30658_7_gram0_run32_eq : (box30658_7_gram0_run0.bind (run row30658Orientation.signs 27 0xa2875287b2a6826552a68061a2875287b4758265b073a07340b2708270626052b061a06154b782b742b7b4a7528791b6b2a69786b386)) = box30658_7_gram0_run32 := by decide +kernel

private theorem box30658_7_gram0_run : box30658_7_start.bind (run row30658Orientation.signs 59 0xa2875287b2a6826552a68061a2875287b4758265b073a07340b2708270626052b061a06154b782b742b7b4a7528791b6b2a69786b386b276a276827681a5768573856385a1856185b475a475b175a175817576ba75ba53b853a898a682a6b986a9867586b4865486b386538686b581b586a5a96563a2) = box30658_7_gram0_run32 :=
  run_from_eq row30658Orientation.signs 32 27 0xa2875287b2a6826552a68061a2875287b4758265b073a07340b2708270626052b061a06154b782b742b7b4a7528791b6b2a69786b386b276a276827681a5768573856385a1856185b475a475b175a175817576ba75ba53b853a898a682a6b986a9867586b4865486b386538686b581b586a5a96563a2 box30658_7_gram0_run0_eq (box30658_7_gram0_run32_eq)

private def box30658_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram0_run32 0 0 0 4 (102073641636548) false).map Grid.toRows)
private def box30658_7_gram0_left : Option (Grid 12) := box30658_7_gram0_leftRows.map Grid.ofRows
private theorem box30658_7_gram0_left_eq : splitChild? row30658Orientation.signs box30658_7_gram0_run32 0 0 0 4 (102073641636548) false = box30658_7_gram0_left := by decide +kernel

private def box30658_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram0_run32 0 0 0 4 (102073641636548) true).map Grid.toRows)
private def box30658_7_gram0_right : Option (Grid 12) := box30658_7_gram0_rightRows.map Grid.ofRows
private theorem box30658_7_gram0_right_eq : splitChild? row30658Orientation.signs box30658_7_gram0_run32 0 0 0 4 (102073641636548) true = box30658_7_gram0_right := by decide +kernel

private def box30658_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram0_left.bind (run row30658Orientation.signs 17 0x60a2a082a061a287b2a682652165a287528752a6826560a2a061a287528752a68265))).map Grid.toRows)
private def box30658_7_gram1_run0 : Option (Grid 12) := box30658_7_gram1_run0Rows.map Grid.ofRows
private theorem box30658_7_gram1_run0_eq : (box30658_7_gram0_left.bind (run row30658Orientation.signs 17 0x60a2a082a061a287b2a682652165a287528752a6826560a2a061a287528752a68265)) = box30658_7_gram1_run0 := by decide +kernel

private theorem box30658_7_gram1_run : box30658_7_gram0_left.bind (run row30658Orientation.signs 17 0x60a2a082a061a287b2a682652165a287528752a6826560a2a061a287528752a68265) = box30658_7_gram1_run0 :=
  box30658_7_gram1_run0_eq

private def box30658_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram1_run0 0 0 0 9 (94810947051032) false).map Grid.toRows)
private def box30658_7_gram1_left : Option (Grid 12) := box30658_7_gram1_leftRows.map Grid.ofRows
private theorem box30658_7_gram1_left_eq : splitChild? row30658Orientation.signs box30658_7_gram1_run0 0 0 0 9 (94810947051032) false = box30658_7_gram1_left := by decide +kernel

private def box30658_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram1_run0 0 0 0 9 (94810947051032) true).map Grid.toRows)
private def box30658_7_gram1_right : Option (Grid 12) := box30658_7_gram1_rightRows.map Grid.ofRows
private theorem box30658_7_gram1_right_eq : splitChild? row30658Orientation.signs box30658_7_gram1_run0 0 0 0 9 (94810947051032) true = box30658_7_gram1_right := by decide +kernel

private def box30658_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram1_left.bind (run row30658Orientation.signs 5 0xa06160a2a06160a2a061))).map Grid.toRows)
private def box30658_7_gram2_run0 : Option (Grid 12) := box30658_7_gram2_run0Rows.map Grid.ofRows
private theorem box30658_7_gram2_run0_eq : (box30658_7_gram1_left.bind (run row30658Orientation.signs 5 0xa06160a2a06160a2a061)) = box30658_7_gram2_run0 := by decide +kernel

private theorem box30658_7_gram2_run : box30658_7_gram1_left.bind (run row30658Orientation.signs 5 0xa06160a2a06160a2a061) = box30658_7_gram2_run0 :=
  box30658_7_gram2_run0_eq

private def box30658_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram2_run0 0 0 0 10 (17611907877265) false).map Grid.toRows)
private def box30658_7_gram2_left : Option (Grid 12) := box30658_7_gram2_leftRows.map Grid.ofRows
private theorem box30658_7_gram2_left_eq : splitChild? row30658Orientation.signs box30658_7_gram2_run0 0 0 0 10 (17611907877265) false = box30658_7_gram2_left := by decide +kernel

private def box30658_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram2_run0 0 0 0 10 (17611907877265) true).map Grid.toRows)
private def box30658_7_gram2_right : Option (Grid 12) := box30658_7_gram2_rightRows.map Grid.ofRows
private theorem box30658_7_gram2_right_eq : splitChild? row30658Orientation.signs box30658_7_gram2_run0 0 0 0 10 (17611907877265) true = box30658_7_gram2_right := by decide +kernel

private def box30658_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram2_left.bind (run row30658Orientation.signs 21 0x9174975371b22130312032b791b6b9a621a6b98695867385b175a175317571949853975373b2538232a0))).map Grid.toRows)
private def box30658_7_gram3_run0 : Option (Grid 12) := box30658_7_gram3_run0Rows.map Grid.ofRows
private theorem box30658_7_gram3_run0_eq : (box30658_7_gram2_left.bind (run row30658Orientation.signs 21 0x9174975371b22130312032b791b6b9a621a6b98695867385b175a175317571949853975373b2538232a0)) = box30658_7_gram3_run0 := by decide +kernel

private theorem box30658_7_gram3_run : box30658_7_gram2_left.bind (run row30658Orientation.signs 21 0x9174975371b22130312032b791b6b9a621a6b98695867385b175a175317571949853975373b2538232a0) = box30658_7_gram3_run0 :=
  box30658_7_gram3_run0_eq

def box30658_7_gram3 : Tree 12 := .close 21 0x9174975371b22130312032b791b6b9a621a6b98695867385b175a175317571949853975373b2538232a0
private theorem box30658_7_gram3_checked : box30658_7_gram3.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30658_7_gram3_run (by decide +kernel)

private def box30658_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram2_right.bind (run row30658Orientation.signs 32 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a25481a061312063a932a9a4b7a98698769276a1856185b4758475b1758175975471b260a25481a06121a6a1856185b175817560a27162a06121b0a160b0a260a2))).map Grid.toRows)
private def box30658_7_gram4_run0 : Option (Grid 12) := box30658_7_gram4_run0Rows.map Grid.ofRows
private theorem box30658_7_gram4_run0_eq : (box30658_7_gram2_right.bind (run row30658Orientation.signs 32 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a25481a061312063a932a9a4b7a98698769276a1856185b4758475b1758175975471b260a25481a06121a6a1856185b175817560a27162a06121b0a160b0a260a2)) = box30658_7_gram4_run0 := by decide +kernel

private def box30658_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram4_run0.bind (run row30658Orientation.signs 32 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a2))).map Grid.toRows)
private def box30658_7_gram4_run32 : Option (Grid 12) := box30658_7_gram4_run32Rows.map Grid.ofRows
private theorem box30658_7_gram4_run32_eq : (box30658_7_gram4_run0.bind (run row30658Orientation.signs 32 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a2)) = box30658_7_gram4_run32 := by decide +kernel

private def box30658_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram4_run32.bind (run row30658Orientation.signs 32 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7))).map Grid.toRows)
private def box30658_7_gram4_run64 : Option (Grid 12) := box30658_7_gram4_run64Rows.map Grid.ofRows
private theorem box30658_7_gram4_run64_eq : (box30658_7_gram4_run32.bind (run row30658Orientation.signs 32 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7)) = box30658_7_gram4_run64 := by decide +kernel

private def box30658_7_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram4_run64.bind (run row30658Orientation.signs 12 0x917497537162213032a9a9869586a3867386538691863186))).map Grid.toRows)
private def box30658_7_gram4_run96 : Option (Grid 12) := box30658_7_gram4_run96Rows.map Grid.ofRows
private theorem box30658_7_gram4_run96_eq : (box30658_7_gram4_run64.bind (run row30658Orientation.signs 12 0x917497537162213032a9a9869586a3867386538691863186)) = box30658_7_gram4_run96 := by decide +kernel

private theorem box30658_7_gram4_run : box30658_7_gram2_right.bind (run row30658Orientation.signs 108 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a25481a061312063a932a9a4b7a98698769276a1856185b4758475b1758175975471b260a25481a06121a6a1856185b175817560a27162a06121b0a160b0a260a2) = box30658_7_gram4_run96 :=
  run_from_eq row30658Orientation.signs 32 76 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a25481a061312063a932a9a4b7a98698769276a1856185b4758475b1758175975471b260a25481a06121a6a1856185b175817560a27162a06121b0a160b0a260a2 box30658_7_gram4_run0_eq (run_from_eq row30658Orientation.signs 32 44 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a2 box30658_7_gram4_run32_eq (run_from_eq row30658Orientation.signs 32 12 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7 box30658_7_gram4_run64_eq (box30658_7_gram4_run96_eq)))

def box30658_7_gram4 : Tree 12 := .close 108 0x917497537162213032a9a9869586a38673865386918631869876927697856185817597549863716254812130631063a932a984a7a986a38631869876927661858175975460a25481a06171303120631063a932a9a4b784a7a986a3867386318698769276a1856185b4758175975471b260a270625481a0613120631063a932a9a4b784a7a986318698766185b475b1758175975471b260a25481a061312063a932a9a4b7a98698769276a1856185b4758475b1758175975471b260a25481a06121a6a1856185b175817560a27162a06121b0a160b0a260a2
private theorem box30658_7_gram4_checked : box30658_7_gram4.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30658_7_gram4_run (by decide +kernel)

def box30658_7_gram2 : Tree 12 := .split 5 0xa06160a2a06160a2a061 0 10 (17611907877265) box30658_7_gram3 box30658_7_gram4
private theorem box30658_7_gram2_checked : box30658_7_gram2.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30658_7_gram2_run box30658_7_gram2_left_eq box30658_7_gram2_right_eq box30658_7_gram3_checked box30658_7_gram4_checked

private def box30658_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram1_right.bind (run row30658Orientation.signs 8 0x21a66185817571b260a221b0b0a2a093))).map Grid.toRows)
private def box30658_7_gram5_run0 : Option (Grid 12) := box30658_7_gram5_run0Rows.map Grid.ofRows
private theorem box30658_7_gram5_run0_eq : (box30658_7_gram1_right.bind (run row30658Orientation.signs 8 0x21a66185817571b260a221b0b0a2a093)) = box30658_7_gram5_run0 := by decide +kernel

private theorem box30658_7_gram5_run : box30658_7_gram1_right.bind (run row30658Orientation.signs 8 0x21a66185817571b260a221b0b0a2a093) = box30658_7_gram5_run0 :=
  box30658_7_gram5_run0_eq

private def box30658_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram5_run0 0 0 7 9 (-115162966457190) false).map Grid.toRows)
private def box30658_7_gram5_left : Option (Grid 12) := box30658_7_gram5_leftRows.map Grid.ofRows
private theorem box30658_7_gram5_left_eq : splitChild? row30658Orientation.signs box30658_7_gram5_run0 0 0 7 9 (-115162966457190) false = box30658_7_gram5_left := by decide +kernel

private def box30658_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30658Orientation.signs box30658_7_gram5_run0 0 0 7 9 (-115162966457190) true).map Grid.toRows)
private def box30658_7_gram5_right : Option (Grid 12) := box30658_7_gram5_rightRows.map Grid.ofRows
private theorem box30658_7_gram5_right_eq : splitChild? row30658Orientation.signs box30658_7_gram5_run0 0 0 7 9 (-115162966457190) true = box30658_7_gram5_right := by decide +kernel

private def box30658_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram5_left.bind (run row30658Orientation.signs 11 0x974191307130312032b721b731868175617571947062))).map Grid.toRows)
private def box30658_7_gram6_run0 : Option (Grid 12) := box30658_7_gram6_run0Rows.map Grid.ofRows
private theorem box30658_7_gram6_run0_eq : (box30658_7_gram5_left.bind (run row30658Orientation.signs 11 0x974191307130312032b721b731868175617571947062)) = box30658_7_gram6_run0 := by decide +kernel

private theorem box30658_7_gram6_run : box30658_7_gram5_left.bind (run row30658Orientation.signs 11 0x974191307130312032b721b731868175617571947062) = box30658_7_gram6_run0 :=
  box30658_7_gram6_run0_eq

def box30658_7_gram6 : Tree 12 := .close 11 0x974191307130312032b721b731868175617571947062
private theorem box30658_7_gram6_checked : box30658_7_gram6.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30658_7_gram6_run (by decide +kernel)

private def box30658_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram5_right.bind (run row30658Orientation.signs 12 0x108661856085508480938163312063a932a9a98698769276))).map Grid.toRows)
private def box30658_7_gram7_run0 : Option (Grid 12) := box30658_7_gram7_run0Rows.map Grid.ofRows
private theorem box30658_7_gram7_run0_eq : (box30658_7_gram5_right.bind (run row30658Orientation.signs 12 0x108661856085508480938163312063a932a9a98698769276)) = box30658_7_gram7_run0 := by decide +kernel

private theorem box30658_7_gram7_run : box30658_7_gram5_right.bind (run row30658Orientation.signs 12 0x108661856085508480938163312063a932a9a98698769276) = box30658_7_gram7_run0 :=
  box30658_7_gram7_run0_eq

def box30658_7_gram7 : Tree 12 := .close 12 0x108661856085508480938163312063a932a9a98698769276
private theorem box30658_7_gram7_checked : box30658_7_gram7.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30658_7_gram7_run (by decide +kernel)

def box30658_7_gram5 : Tree 12 := .split 8 0x21a66185817571b260a221b0b0a2a093 7 9 (-115162966457190) box30658_7_gram6 box30658_7_gram7
private theorem box30658_7_gram5_checked : box30658_7_gram5.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30658_7_gram5_run box30658_7_gram5_left_eq box30658_7_gram5_right_eq box30658_7_gram6_checked box30658_7_gram7_checked

def box30658_7_gram1 : Tree 12 := .split 17 0x60a2a082a061a287b2a682652165a287528752a6826560a2a061a287528752a68265 0 9 (94810947051032) box30658_7_gram2 box30658_7_gram5
private theorem box30658_7_gram1_checked : box30658_7_gram1.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30658_7_gram1_run box30658_7_gram1_left_eq box30658_7_gram1_right_eq box30658_7_gram2_checked box30658_7_gram5_checked

private def box30658_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram0_right.bind (run row30658Orientation.signs 32 0x409340b1904191304310b0a6b17531757194a09360a2904191b6b9a6a986978673856185b1758175a09398539041716091b6b9a6a98695865386985363a260a2706232a0a3b832b743a7a28753868265a0b2b3a263a260a232a032b7a287b2a652a6826590a3a093a0b270b2b0419041))).map Grid.toRows)
private def box30658_7_gram8_run0 : Option (Grid 12) := box30658_7_gram8_run0Rows.map Grid.ofRows
private theorem box30658_7_gram8_run0_eq : (box30658_7_gram0_right.bind (run row30658Orientation.signs 32 0x409340b1904191304310b0a6b17531757194a09360a2904191b6b9a6a986978673856185b1758175a09398539041716091b6b9a6a98695865386985363a260a2706232a0a3b832b743a7a28753868265a0b2b3a263a260a232a032b7a287b2a652a6826590a3a093a0b270b2b0419041)) = box30658_7_gram8_run0 := by decide +kernel

private def box30658_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30658_7_gram8_run0.bind (run row30658Orientation.signs 24 0x409340b1904191304310b0a6b17531757194a09360a2904191b6b9a6a986978673856185b1758175a093985390417160))).map Grid.toRows)
private def box30658_7_gram8_run32 : Option (Grid 12) := box30658_7_gram8_run32Rows.map Grid.ofRows
private theorem box30658_7_gram8_run32_eq : (box30658_7_gram8_run0.bind (run row30658Orientation.signs 24 0x409340b1904191304310b0a6b17531757194a09360a2904191b6b9a6a986978673856185b1758175a093985390417160)) = box30658_7_gram8_run32 := by decide +kernel

private theorem box30658_7_gram8_run : box30658_7_gram0_right.bind (run row30658Orientation.signs 56 0x409340b1904191304310b0a6b17531757194a09360a2904191b6b9a6a986978673856185b1758175a09398539041716091b6b9a6a98695865386985363a260a2706232a0a3b832b743a7a28753868265a0b2b3a263a260a232a032b7a287b2a652a6826590a3a093a0b270b2b0419041) = box30658_7_gram8_run32 :=
  run_from_eq row30658Orientation.signs 32 24 0x409340b1904191304310b0a6b17531757194a09360a2904191b6b9a6a986978673856185b1758175a09398539041716091b6b9a6a98695865386985363a260a2706232a0a3b832b743a7a28753868265a0b2b3a263a260a232a032b7a287b2a652a6826590a3a093a0b270b2b0419041 box30658_7_gram8_run0_eq (box30658_7_gram8_run32_eq)

def box30658_7_gram8 : Tree 12 := .close 56 0x409340b1904191304310b0a6b17531757194a09360a2904191b6b9a6a986978673856185b1758175a09398539041716091b6b9a6a98695865386985363a260a2706232a0a3b832b743a7a28753868265a0b2b3a263a260a232a032b7a287b2a652a6826590a3a093a0b270b2b0419041
private theorem box30658_7_gram8_checked : box30658_7_gram8.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box30658_7_gram8_run (by decide +kernel)

def box30658_7_gram0 : Tree 12 := .split 59 0xa2875287b2a6826552a68061a2875287b4758265b073a07340b2708270626052b061a06154b782b742b7b4a7528791b6b2a69786b386b276a276827681a5768573856385a1856185b475a475b175a175817576ba75ba53b853a898a682a6b986a9867586b4865486b386538686b581b586a5a96563a2 0 4 (102073641636548) box30658_7_gram1 box30658_7_gram8
private theorem box30658_7_gram0_checked : box30658_7_gram0.checkToFrom row30658Orientation.signs (fun _ => false) box30658_7_start = true :=
  Tree.checkToFrom_split_eq box30658_7_gram0_run box30658_7_gram0_left_eq box30658_7_gram0_right_eq box30658_7_gram1_checked box30658_7_gram8_checked

def box30658_7 : CoherenceTree 12 := .box box30658_7_gram0

theorem box30658_7_checked : box30658_7.withAngles row30658Pattern row30658Orientation.signs row30658Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30658Pattern) (s := row30658Orientation.signs) (cuts := row30658Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30658_7_gram0)
    box30658_7_start_eq box30658_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
