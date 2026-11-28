module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13233_13_start : Option (Grid 12) := box13233_13_startRows.map Grid.ofRows
private theorem box13233_13_start_eq : (some (angleStart row13233Pattern row13233Cuts (208590549928640, 208959985835573))) = box13233_13_start := by decide +kernel

private def box13233_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_start.bind (run row13233Orientation.signs 4 0xa9b6917421303210))).map Grid.toRows)
private def box13233_13_gram0_run0 : Option (Grid 12) := box13233_13_gram0_run0Rows.map Grid.ofRows
private theorem box13233_13_gram0_run0_eq : (box13233_13_start.bind (run row13233Orientation.signs 4 0xa9b6917421303210)) = box13233_13_gram0_run0 := by decide +kernel

private theorem box13233_13_gram0_run : box13233_13_start.bind (run row13233Orientation.signs 4 0xa9b6917421303210) = box13233_13_gram0_run0 :=
  box13233_13_gram0_run0_eq

private def box13233_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram0_run0 0 0 4 8 (112337282663606) false).map Grid.toRows)
private def box13233_13_gram0_left : Option (Grid 12) := box13233_13_gram0_leftRows.map Grid.ofRows
private theorem box13233_13_gram0_left_eq : splitChild? row13233Orientation.signs box13233_13_gram0_run0 0 0 4 8 (112337282663606) false = box13233_13_gram0_left := by decide +kernel

private def box13233_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram0_run0 0 0 4 8 (112337282663606) true).map Grid.toRows)
private def box13233_13_gram0_right : Option (Grid 12) := box13233_13_gram0_rightRows.map Grid.ofRows
private theorem box13233_13_gram0_right_eq : splitChild? row13233Orientation.signs box13233_13_gram0_run0 0 0 4 8 (112337282663606) true = box13233_13_gram0_right := by decide +kernel

private theorem box13233_13_gram1_run : box13233_13_gram0_left.bind (run row13233Orientation.signs 0 0x0) = box13233_13_gram0_left :=
  run_from_zero row13233Orientation.signs 0 box13233_13_gram0_left

private def box13233_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram0_left 0 0 8 10 (-104777512056598) false).map Grid.toRows)
private def box13233_13_gram1_left : Option (Grid 12) := box13233_13_gram1_leftRows.map Grid.ofRows
private theorem box13233_13_gram1_left_eq : splitChild? row13233Orientation.signs box13233_13_gram0_left 0 0 8 10 (-104777512056598) false = box13233_13_gram1_left := by decide +kernel

private def box13233_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram0_left 0 0 8 10 (-104777512056598) true).map Grid.toRows)
private def box13233_13_gram1_right : Option (Grid 12) := box13233_13_gram1_rightRows.map Grid.ofRows
private theorem box13233_13_gram1_right_eq : splitChild? row13233Orientation.signs box13233_13_gram0_left 0 0 8 10 (-104777512056598) true = box13233_13_gram1_right := by decide +kernel

private def box13233_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_13_gram2_run0 : Option (Grid 12) := box13233_13_gram2_run0Rows.map Grid.ofRows
private theorem box13233_13_gram2_run0_eq : (box13233_13_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_13_gram2_run0 := by decide +kernel

private theorem box13233_13_gram2_run : box13233_13_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_13_gram2_run0 :=
  box13233_13_gram2_run0_eq

def box13233_13_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_13_gram2_checked : box13233_13_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram2_run (by decide +kernel)

private theorem box13233_13_gram3_run : box13233_13_gram1_right.bind (run row13233Orientation.signs 0 0x0) = box13233_13_gram1_right :=
  run_from_zero row13233Orientation.signs 0 box13233_13_gram1_right

private def box13233_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram1_right 0 0 4 8 (70009787382967) false).map Grid.toRows)
private def box13233_13_gram3_left : Option (Grid 12) := box13233_13_gram3_leftRows.map Grid.ofRows
private theorem box13233_13_gram3_left_eq : splitChild? row13233Orientation.signs box13233_13_gram1_right 0 0 4 8 (70009787382967) false = box13233_13_gram3_left := by decide +kernel

private def box13233_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram1_right 0 0 4 8 (70009787382967) true).map Grid.toRows)
private def box13233_13_gram3_right : Option (Grid 12) := box13233_13_gram3_rightRows.map Grid.ofRows
private theorem box13233_13_gram3_right_eq : splitChild? row13233Orientation.signs box13233_13_gram1_right 0 0 4 8 (70009787382967) true = box13233_13_gram3_right := by decide +kernel

private def box13233_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram3_left.bind (run row13233Orientation.signs 13 0x3041438774838473431043877483403143104031431040314387))).map Grid.toRows)
private def box13233_13_gram4_run0 : Option (Grid 12) := box13233_13_gram4_run0Rows.map Grid.ofRows
private theorem box13233_13_gram4_run0_eq : (box13233_13_gram3_left.bind (run row13233Orientation.signs 13 0x3041438774838473431043877483403143104031431040314387)) = box13233_13_gram4_run0 := by decide +kernel

private theorem box13233_13_gram4_run : box13233_13_gram3_left.bind (run row13233Orientation.signs 13 0x3041438774838473431043877483403143104031431040314387) = box13233_13_gram4_run0 :=
  box13233_13_gram4_run0_eq

def box13233_13_gram4 : Tree 12 := .close 13 0x3041438774838473431043877483403143104031431040314387
private theorem box13233_13_gram4_checked : box13233_13_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram4_run (by decide +kernel)

private def box13233_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387))).map Grid.toRows)
private def box13233_13_gram5_run0 : Option (Grid 12) := box13233_13_gram5_run0Rows.map Grid.ofRows
private theorem box13233_13_gram5_run0_eq : (box13233_13_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387)) = box13233_13_gram5_run0 := by decide +kernel

private theorem box13233_13_gram5_run : box13233_13_gram3_right.bind (run row13233Orientation.signs 3 0x904140314387) = box13233_13_gram5_run0 :=
  box13233_13_gram5_run0_eq

private def box13233_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram5_run0 0 0 8 10 (-66229902079463) false).map Grid.toRows)
private def box13233_13_gram5_left : Option (Grid 12) := box13233_13_gram5_leftRows.map Grid.ofRows
private theorem box13233_13_gram5_left_eq : splitChild? row13233Orientation.signs box13233_13_gram5_run0 0 0 8 10 (-66229902079463) false = box13233_13_gram5_left := by decide +kernel

private def box13233_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram5_run0 0 0 8 10 (-66229902079463) true).map Grid.toRows)
private def box13233_13_gram5_right : Option (Grid 12) := box13233_13_gram5_rightRows.map Grid.ofRows
private theorem box13233_13_gram5_right_eq : splitChild? row13233Orientation.signs box13233_13_gram5_run0 0 0 8 10 (-66229902079463) true = box13233_13_gram5_right := by decide +kernel

private def box13233_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram5_left.bind (run row13233Orientation.signs 8 0x43104031431040314310a38740314310))).map Grid.toRows)
private def box13233_13_gram6_run0 : Option (Grid 12) := box13233_13_gram6_run0Rows.map Grid.ofRows
private theorem box13233_13_gram6_run0_eq : (box13233_13_gram5_left.bind (run row13233Orientation.signs 8 0x43104031431040314310a38740314310)) = box13233_13_gram6_run0 := by decide +kernel

private theorem box13233_13_gram6_run : box13233_13_gram5_left.bind (run row13233Orientation.signs 8 0x43104031431040314310a38740314310) = box13233_13_gram6_run0 :=
  box13233_13_gram6_run0_eq

private def box13233_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram6_run0 0 0 4 8 (91173535023286) false).map Grid.toRows)
private def box13233_13_gram6_left : Option (Grid 12) := box13233_13_gram6_leftRows.map Grid.ofRows
private theorem box13233_13_gram6_left_eq : splitChild? row13233Orientation.signs box13233_13_gram6_run0 0 0 4 8 (91173535023286) false = box13233_13_gram6_left := by decide +kernel

private def box13233_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram6_run0 0 0 4 8 (91173535023286) true).map Grid.toRows)
private def box13233_13_gram6_right : Option (Grid 12) := box13233_13_gram6_rightRows.map Grid.ofRows
private theorem box13233_13_gram6_right_eq : splitChild? row13233Orientation.signs box13233_13_gram6_run0 0 0 4 8 (91173535023286) true = box13233_13_gram6_right := by decide +kernel

private def box13233_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram6_left.bind (run row13233Orientation.signs 6 0x8041403181a7438781a38143))).map Grid.toRows)
private def box13233_13_gram7_run0 : Option (Grid 12) := box13233_13_gram7_run0Rows.map Grid.ofRows
private theorem box13233_13_gram7_run0_eq : (box13233_13_gram6_left.bind (run row13233Orientation.signs 6 0x8041403181a7438781a38143)) = box13233_13_gram7_run0 := by decide +kernel

private theorem box13233_13_gram7_run : box13233_13_gram6_left.bind (run row13233Orientation.signs 6 0x8041403181a7438781a38143) = box13233_13_gram7_run0 :=
  box13233_13_gram7_run0_eq

def box13233_13_gram7 : Tree 12 := .close 6 0x8041403181a7438781a38143
private theorem box13233_13_gram7_checked : box13233_13_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram7_run (by decide +kernel)

private def box13233_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram6_right.bind (run row13233Orientation.signs 3 0xa18381a781a4))).map Grid.toRows)
private def box13233_13_gram8_run0 : Option (Grid 12) := box13233_13_gram8_run0Rows.map Grid.ofRows
private theorem box13233_13_gram8_run0_eq : (box13233_13_gram6_right.bind (run row13233Orientation.signs 3 0xa18381a781a4)) = box13233_13_gram8_run0 := by decide +kernel

private theorem box13233_13_gram8_run : box13233_13_gram6_right.bind (run row13233Orientation.signs 3 0xa18381a781a4) = box13233_13_gram8_run0 :=
  box13233_13_gram8_run0_eq

def box13233_13_gram8 : Tree 12 := .close 3 0xa18381a781a4
private theorem box13233_13_gram8_checked : box13233_13_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box13233_13_gram8_run (by decide +kernel)

def box13233_13_gram6 : Tree 12 := .split 8 0x43104031431040314310a38740314310 4 8 (91173535023286) box13233_13_gram7 box13233_13_gram8
private theorem box13233_13_gram6_checked : box13233_13_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box13233_13_gram6_run box13233_13_gram6_left_eq box13233_13_gram6_right_eq box13233_13_gram7_checked box13233_13_gram8_checked

private def box13233_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram5_right.bind (run row13233Orientation.signs 5 0x43104031431040314310))).map Grid.toRows)
private def box13233_13_gram9_run0 : Option (Grid 12) := box13233_13_gram9_run0Rows.map Grid.ofRows
private theorem box13233_13_gram9_run0_eq : (box13233_13_gram5_right.bind (run row13233Orientation.signs 5 0x43104031431040314310)) = box13233_13_gram9_run0 := by decide +kernel

private theorem box13233_13_gram9_run : box13233_13_gram5_right.bind (run row13233Orientation.signs 5 0x43104031431040314310) = box13233_13_gram9_run0 :=
  box13233_13_gram9_run0_eq

private def box13233_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram9_run0 0 0 4 8 (91173535023286) false).map Grid.toRows)
private def box13233_13_gram9_left : Option (Grid 12) := box13233_13_gram9_leftRows.map Grid.ofRows
private theorem box13233_13_gram9_left_eq : splitChild? row13233Orientation.signs box13233_13_gram9_run0 0 0 4 8 (91173535023286) false = box13233_13_gram9_left := by decide +kernel

private def box13233_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram9_run0 0 0 4 8 (91173535023286) true).map Grid.toRows)
private def box13233_13_gram9_right : Option (Grid 12) := box13233_13_gram9_rightRows.map Grid.ofRows
private theorem box13233_13_gram9_right_eq : splitChild? row13233Orientation.signs box13233_13_gram9_run0 0 0 4 8 (91173535023286) true = box13233_13_gram9_right := by decide +kernel

private def box13233_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram9_left.bind (run row13233Orientation.signs 32 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387b7a497849184a084908470849174a074748380738143704340314310438770847483804340314310438774834031431043877483403143104031b7a84387b8a4))).map Grid.toRows)
private def box13233_13_gram10_run0 : Option (Grid 12) := box13233_13_gram10_run0Rows.map Grid.ofRows
private theorem box13233_13_gram10_run0_eq : (box13233_13_gram9_left.bind (run row13233Orientation.signs 32 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387b7a497849184a084908470849174a074748380738143704340314310438770847483804340314310438774834031431043877483403143104031b7a84387b8a4)) = box13233_13_gram10_run0 := by decide +kernel

private def box13233_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram10_run0.bind (run row13233Orientation.signs 32 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387))).map Grid.toRows)
private def box13233_13_gram10_run32 : Option (Grid 12) := box13233_13_gram10_run32Rows.map Grid.ofRows
private theorem box13233_13_gram10_run32_eq : (box13233_13_gram10_run0.bind (run row13233Orientation.signs 32 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387)) = box13233_13_gram10_run32 := by decide +kernel

private def box13233_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram10_run32.bind (run row13233Orientation.signs 32 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310))).map Grid.toRows)
private def box13233_13_gram10_run64 : Option (Grid 12) := box13233_13_gram10_run64Rows.map Grid.ofRows
private theorem box13233_13_gram10_run64_eq : (box13233_13_gram10_run32.bind (run row13233Orientation.signs 32 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310)) = box13233_13_gram10_run64 := by decide +kernel

private def box13233_13_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram10_run64.bind (run row13233Orientation.signs 25 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a2307230))).map Grid.toRows)
private def box13233_13_gram10_run96 : Option (Grid 12) := box13233_13_gram10_run96Rows.map Grid.ofRows
private theorem box13233_13_gram10_run96_eq : (box13233_13_gram10_run64.bind (run row13233Orientation.signs 25 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a2307230)) = box13233_13_gram10_run96 := by decide +kernel

private theorem box13233_13_gram10_run : box13233_13_gram9_left.bind (run row13233Orientation.signs 121 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387b7a497849184a084908470849174a074748380738143704340314310438770847483804340314310438774834031431043877483403143104031b7a84387b8a4) = box13233_13_gram10_run96 :=
  run_from_eq row13233Orientation.signs 32 89 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387b7a497849184a084908470849174a074748380738143704340314310438770847483804340314310438774834031431043877483403143104031b7a84387b8a4 box13233_13_gram10_run0_eq (run_from_eq row13233Orientation.signs 32 57 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387 box13233_13_gram10_run32_eq (run_from_eq row13233Orientation.signs 32 25 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310 box13233_13_gram10_run64_eq (box13233_13_gram10_run96_eq)))

def box13233_13_gram10 : Tree 12 := .close 121 0x432142902130321042a942a821a7438792a642a690a6a2969084a974a174a0747483807370439271403172a08490a230723071302130431060b964a9a387438790a6a296a0b4b9a49784918490847084a974a874b074a074748380738243814370439271403172a032a0a260723071304310421060b9b0a7a387438790a6a0b4b9a4b7a4a394a98497849384918490847084a974a8749174b074a0747483807381437043a97140317130431060b9b0a74387b7a497849184a084908470849174a074748380738143704340314310438770847483804340314310438774834031431043877483403143104031b7a84387b8a4
private theorem box13233_13_gram10_checked : box13233_13_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram10_run (by decide +kernel)

private def box13233_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram9_right.bind (run row13233Orientation.signs 2 0xa04164a8))).map Grid.toRows)
private def box13233_13_gram11_run0 : Option (Grid 12) := box13233_13_gram11_run0Rows.map Grid.ofRows
private theorem box13233_13_gram11_run0_eq : (box13233_13_gram9_right.bind (run row13233Orientation.signs 2 0xa04164a8)) = box13233_13_gram11_run0 := by decide +kernel

private theorem box13233_13_gram11_run : box13233_13_gram9_right.bind (run row13233Orientation.signs 2 0xa04164a8) = box13233_13_gram11_run0 :=
  box13233_13_gram11_run0_eq

private def box13233_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram11_run0 0 0 8 10 (-46956097090896) false).map Grid.toRows)
private def box13233_13_gram11_left : Option (Grid 12) := box13233_13_gram11_leftRows.map Grid.ofRows
private theorem box13233_13_gram11_left_eq : splitChild? row13233Orientation.signs box13233_13_gram11_run0 0 0 8 10 (-46956097090896) false = box13233_13_gram11_left := by decide +kernel

private def box13233_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram11_run0 0 0 8 10 (-46956097090896) true).map Grid.toRows)
private def box13233_13_gram11_right : Option (Grid 12) := box13233_13_gram11_rightRows.map Grid.ofRows
private theorem box13233_13_gram11_right_eq : splitChild? row13233Orientation.signs box13233_13_gram11_run0 0 0 8 10 (-46956097090896) true = box13233_13_gram11_right := by decide +kernel

private def box13233_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram11_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_13_gram12_run0 : Option (Grid 12) := box13233_13_gram12_run0Rows.map Grid.ofRows
private theorem box13233_13_gram12_run0_eq : (box13233_13_gram11_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_13_gram12_run0 := by decide +kernel

private theorem box13233_13_gram12_run : box13233_13_gram11_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_13_gram12_run0 :=
  box13233_13_gram12_run0_eq

def box13233_13_gram12 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_13_gram12_checked : box13233_13_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram12_run (by decide +kernel)

private def box13233_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram11_right.bind (run row13233Orientation.signs 2 0x43a8a387))).map Grid.toRows)
private def box13233_13_gram13_run0 : Option (Grid 12) := box13233_13_gram13_run0Rows.map Grid.ofRows
private theorem box13233_13_gram13_run0_eq : (box13233_13_gram11_right.bind (run row13233Orientation.signs 2 0x43a8a387)) = box13233_13_gram13_run0 := by decide +kernel

private theorem box13233_13_gram13_run : box13233_13_gram11_right.bind (run row13233Orientation.signs 2 0x43a8a387) = box13233_13_gram13_run0 :=
  box13233_13_gram13_run0_eq

private def box13233_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram13_run0 0 0 4 8 (101755408843446) false).map Grid.toRows)
private def box13233_13_gram13_left : Option (Grid 12) := box13233_13_gram13_leftRows.map Grid.ofRows
private theorem box13233_13_gram13_left_eq : splitChild? row13233Orientation.signs box13233_13_gram13_run0 0 0 4 8 (101755408843446) false = box13233_13_gram13_left := by decide +kernel

private def box13233_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram13_run0 0 0 4 8 (101755408843446) true).map Grid.toRows)
private def box13233_13_gram13_right : Option (Grid 12) := box13233_13_gram13_rightRows.map Grid.ofRows
private theorem box13233_13_gram13_right_eq : splitChild? row13233Orientation.signs box13233_13_gram13_run0 0 0 4 8 (101755408843446) true = box13233_13_gram13_right := by decide +kernel

private def box13233_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram13_left.bind (run row13233Orientation.signs 32 0x43104098438790a6a0948094a0847483804340314310438790a6a094a0846084748380434031431090a6a08460844031431086b964b964a94387b9a4b8a48694a9844031))).map Grid.toRows)
private def box13233_13_gram14_run0 : Option (Grid 12) := box13233_13_gram14_run0Rows.map Grid.ofRows
private theorem box13233_13_gram14_run0_eq : (box13233_13_gram13_left.bind (run row13233Orientation.signs 32 0x43104098438790a6a0948094a0847483804340314310438790a6a094a0846084748380434031431090a6a08460844031431086b964b964a94387b9a4b8a48694a9844031)) = box13233_13_gram14_run0 := by decide +kernel

private def box13233_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram14_run0.bind (run row13233Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box13233_13_gram14_run32 : Option (Grid 12) := box13233_13_gram14_run32Rows.map Grid.ofRows
private theorem box13233_13_gram14_run32_eq : (box13233_13_gram14_run0.bind (run row13233Orientation.signs 2 0x43104098)) = box13233_13_gram14_run32 := by decide +kernel

private theorem box13233_13_gram14_run : box13233_13_gram13_left.bind (run row13233Orientation.signs 34 0x43104098438790a6a0948094a0847483804340314310438790a6a094a0846084748380434031431090a6a08460844031431086b964b964a94387b9a4b8a48694a9844031) = box13233_13_gram14_run32 :=
  run_from_eq row13233Orientation.signs 32 2 0x43104098438790a6a0948094a0847483804340314310438790a6a094a0846084748380434031431090a6a08460844031431086b964b964a94387b9a4b8a48694a9844031 box13233_13_gram14_run0_eq (box13233_13_gram14_run32_eq)

def box13233_13_gram14 : Tree 12 := .close 34 0x43104098438790a6a0948094a0847483804340314310438790a6a094a0846084748380434031431090a6a08460844031431086b964b964a94387b9a4b8a48694a9844031
private theorem box13233_13_gram14_checked : box13233_13_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram14_run (by decide +kernel)

private def box13233_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram13_right.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b5b28592a482a142312130321042a8b296a296429692a182a0213021a9a296918481a3814392a032a0431090a6a296a086a384a08490846084804392a1403121304310403132a0431064a8a29692869184a08481a381434031431086b943a892a6b9a4b8a48694a9844031))).map Grid.toRows)
private def box13233_13_gram15_run0 : Option (Grid 12) := box13233_13_gram15_run0Rows.map Grid.ofRows
private theorem box13233_13_gram15_run0_eq : (box13233_13_gram13_right.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b5b28592a482a142312130321042a8b296a296429692a182a0213021a9a296918481a3814392a032a0431090a6a296a086a384a08490846084804392a1403121304310403132a0431064a8a29692869184a08481a381434031431086b943a892a6b9a4b8a48694a9844031)) = box13233_13_gram15_run0 := by decide +kernel

private def box13233_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram15_run0.bind (run row13233Orientation.signs 25 0x42ba42a8a29682b5b28592a482a142312130321042a8b296a296429692a182a0213021a9a296918481a3814392a032a04310))).map Grid.toRows)
private def box13233_13_gram15_run32 : Option (Grid 12) := box13233_13_gram15_run32Rows.map Grid.ofRows
private theorem box13233_13_gram15_run32_eq : (box13233_13_gram15_run0.bind (run row13233Orientation.signs 25 0x42ba42a8a29682b5b28592a482a142312130321042a8b296a296429692a182a0213021a9a296918481a3814392a032a04310)) = box13233_13_gram15_run32 := by decide +kernel

private theorem box13233_13_gram15_run : box13233_13_gram13_right.bind (run row13233Orientation.signs 57 0x42ba42a8a29682b5b28592a482a142312130321042a8b296a296429692a182a0213021a9a296918481a3814392a032a0431090a6a296a086a384a08490846084804392a1403121304310403132a0431064a8a29692869184a08481a381434031431086b943a892a6b9a4b8a48694a9844031) = box13233_13_gram15_run32 :=
  run_from_eq row13233Orientation.signs 32 25 0x42ba42a8a29682b5b28592a482a142312130321042a8b296a296429692a182a0213021a9a296918481a3814392a032a0431090a6a296a086a384a08490846084804392a1403121304310403132a0431064a8a29692869184a08481a381434031431086b943a892a6b9a4b8a48694a9844031 box13233_13_gram15_run0_eq (box13233_13_gram15_run32_eq)

def box13233_13_gram15 : Tree 12 := .close 57 0x42ba42a8a29682b5b28592a482a142312130321042a8b296a296429692a182a0213021a9a296918481a3814392a032a0431090a6a296a086a384a08490846084804392a1403121304310403132a0431064a8a29692869184a08481a381434031431086b943a892a6b9a4b8a48694a9844031
private theorem box13233_13_gram15_checked : box13233_13_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box13233_13_gram15_run (by decide +kernel)

def box13233_13_gram13 : Tree 12 := .split 2 0x43a8a387 4 8 (101755408843446) box13233_13_gram14 box13233_13_gram15
private theorem box13233_13_gram13_checked : box13233_13_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram13_run box13233_13_gram13_left_eq box13233_13_gram13_right_eq box13233_13_gram14_checked box13233_13_gram15_checked

def box13233_13_gram11 : Tree 12 := .split 2 0xa04164a8 8 10 (-46956097090896) box13233_13_gram12 box13233_13_gram13
private theorem box13233_13_gram11_checked : box13233_13_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram11_run box13233_13_gram11_left_eq box13233_13_gram11_right_eq box13233_13_gram12_checked box13233_13_gram13_checked

def box13233_13_gram9 : Tree 12 := .split 5 0x43104031431040314310 4 8 (91173535023286) box13233_13_gram10 box13233_13_gram11
private theorem box13233_13_gram9_checked : box13233_13_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram9_run box13233_13_gram9_left_eq box13233_13_gram9_right_eq box13233_13_gram10_checked box13233_13_gram11_checked

def box13233_13_gram5 : Tree 12 := .split 3 0x904140314387 8 10 (-66229902079463) box13233_13_gram6 box13233_13_gram9
private theorem box13233_13_gram5_checked : box13233_13_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram5_run box13233_13_gram5_left_eq box13233_13_gram5_right_eq box13233_13_gram6_checked box13233_13_gram9_checked

def box13233_13_gram3 : Tree 12 := .split 0 0x0 4 8 (70009787382967) box13233_13_gram4 box13233_13_gram5
private theorem box13233_13_gram3_checked : box13233_13_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram3_run box13233_13_gram3_left_eq box13233_13_gram3_right_eq box13233_13_gram4_checked box13233_13_gram5_checked

def box13233_13_gram1 : Tree 12 := .split 0 0x0 8 10 (-104777512056598) box13233_13_gram2 box13233_13_gram3
private theorem box13233_13_gram1_checked : box13233_13_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_13_gram1_run box13233_13_gram1_left_eq box13233_13_gram1_right_eq box13233_13_gram2_checked box13233_13_gram3_checked

private def box13233_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram0_right.bind (run row13233Orientation.signs 2 0x548781a4))).map Grid.toRows)
private def box13233_13_gram16_run0 : Option (Grid 12) := box13233_13_gram16_run0Rows.map Grid.ofRows
private theorem box13233_13_gram16_run0_eq : (box13233_13_gram0_right.bind (run row13233Orientation.signs 2 0x548781a4)) = box13233_13_gram16_run0 := by decide +kernel

private theorem box13233_13_gram16_run : box13233_13_gram0_right.bind (run row13233Orientation.signs 2 0x548781a4) = box13233_13_gram16_run0 :=
  box13233_13_gram16_run0_eq

private def box13233_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram16_run0 0 0 8 10 (-85173255630851) false).map Grid.toRows)
private def box13233_13_gram16_left : Option (Grid 12) := box13233_13_gram16_leftRows.map Grid.ofRows
private theorem box13233_13_gram16_left_eq : splitChild? row13233Orientation.signs box13233_13_gram16_run0 0 0 8 10 (-85173255630851) false = box13233_13_gram16_left := by decide +kernel

private def box13233_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram16_run0 0 0 8 10 (-85173255630851) true).map Grid.toRows)
private def box13233_13_gram16_right : Option (Grid 12) := box13233_13_gram16_rightRows.map Grid.ofRows
private theorem box13233_13_gram16_right_eq : splitChild? row13233Orientation.signs box13233_13_gram16_run0 0 0 8 10 (-85173255630851) true = box13233_13_gram16_right := by decide +kernel

private def box13233_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram16_left.bind (run row13233Orientation.signs 1 0xba84))).map Grid.toRows)
private def box13233_13_gram17_run0 : Option (Grid 12) := box13233_13_gram17_run0Rows.map Grid.ofRows
private theorem box13233_13_gram17_run0_eq : (box13233_13_gram16_left.bind (run row13233Orientation.signs 1 0xba84)) = box13233_13_gram17_run0 := by decide +kernel

private theorem box13233_13_gram17_run : box13233_13_gram16_left.bind (run row13233Orientation.signs 1 0xba84) = box13233_13_gram17_run0 :=
  box13233_13_gram17_run0_eq

def box13233_13_gram17 : Tree 12 := .close 1 0xba84
private theorem box13233_13_gram17_checked : box13233_13_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram17_run (by decide +kernel)

private theorem box13233_13_gram18_run : box13233_13_gram16_right.bind (run row13233Orientation.signs 0 0x0) = box13233_13_gram16_right :=
  run_from_zero row13233Orientation.signs 0 box13233_13_gram16_right

private def box13233_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram16_right 0 0 8 10 (-56427773866590) false).map Grid.toRows)
private def box13233_13_gram18_left : Option (Grid 12) := box13233_13_gram18_leftRows.map Grid.ofRows
private theorem box13233_13_gram18_left_eq : splitChild? row13233Orientation.signs box13233_13_gram16_right 0 0 8 10 (-56427773866590) false = box13233_13_gram18_left := by decide +kernel

private def box13233_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram16_right 0 0 8 10 (-56427773866590) true).map Grid.toRows)
private def box13233_13_gram18_right : Option (Grid 12) := box13233_13_gram18_rightRows.map Grid.ofRows
private theorem box13233_13_gram18_right_eq : splitChild? row13233Orientation.signs box13233_13_gram16_right 0 0 8 10 (-56427773866590) true = box13233_13_gram18_right := by decide +kernel

private def box13233_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_13_gram19_run0 : Option (Grid 12) := box13233_13_gram19_run0Rows.map Grid.ofRows
private theorem box13233_13_gram19_run0_eq : (box13233_13_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_13_gram19_run0 := by decide +kernel

private theorem box13233_13_gram19_run : box13233_13_gram18_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_13_gram19_run0 :=
  box13233_13_gram19_run0_eq

def box13233_13_gram19 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_13_gram19_checked : box13233_13_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram19_run (by decide +kernel)

private def box13233_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram18_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_13_gram20_run0 : Option (Grid 12) := box13233_13_gram20_run0Rows.map Grid.ofRows
private theorem box13233_13_gram20_run0_eq : (box13233_13_gram18_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_13_gram20_run0 := by decide +kernel

private theorem box13233_13_gram20_run : box13233_13_gram18_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_13_gram20_run0 :=
  box13233_13_gram20_run0_eq

private def box13233_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram20_run0 0 0 4 8 (134623421056961) false).map Grid.toRows)
private def box13233_13_gram20_left : Option (Grid 12) := box13233_13_gram20_leftRows.map Grid.ofRows
private theorem box13233_13_gram20_left_eq : splitChild? row13233Orientation.signs box13233_13_gram20_run0 0 0 4 8 (134623421056961) false = box13233_13_gram20_left := by decide +kernel

private def box13233_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram20_run0 0 0 4 8 (134623421056961) true).map Grid.toRows)
private def box13233_13_gram20_right : Option (Grid 12) := box13233_13_gram20_rightRows.map Grid.ofRows
private theorem box13233_13_gram20_right_eq : splitChild? row13233Orientation.signs box13233_13_gram20_run0 0 0 4 8 (134623421056961) true = box13233_13_gram20_right := by decide +kernel

private theorem box13233_13_gram21_run : box13233_13_gram20_left.bind (run row13233Orientation.signs 0 0x0) = box13233_13_gram20_left :=
  run_from_zero row13233Orientation.signs 0 box13233_13_gram20_left

private def box13233_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram20_left 0 0 8 10 (-42055032984459) false).map Grid.toRows)
private def box13233_13_gram21_left : Option (Grid 12) := box13233_13_gram21_leftRows.map Grid.ofRows
private theorem box13233_13_gram21_left_eq : splitChild? row13233Orientation.signs box13233_13_gram20_left 0 0 8 10 (-42055032984459) false = box13233_13_gram21_left := by decide +kernel

private def box13233_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram20_left 0 0 8 10 (-42055032984459) true).map Grid.toRows)
private def box13233_13_gram21_right : Option (Grid 12) := box13233_13_gram21_rightRows.map Grid.ofRows
private theorem box13233_13_gram21_right_eq : splitChild? row13233Orientation.signs box13233_13_gram20_left 0 0 8 10 (-42055032984459) true = box13233_13_gram21_right := by decide +kernel

private def box13233_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram21_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_13_gram22_run0 : Option (Grid 12) := box13233_13_gram22_run0Rows.map Grid.ofRows
private theorem box13233_13_gram22_run0_eq : (box13233_13_gram21_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_13_gram22_run0 := by decide +kernel

private theorem box13233_13_gram22_run : box13233_13_gram21_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_13_gram22_run0 :=
  box13233_13_gram22_run0_eq

def box13233_13_gram22 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_13_gram22_checked : box13233_13_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram22_run (by decide +kernel)

private def box13233_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram21_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_13_gram23_run0 : Option (Grid 12) := box13233_13_gram23_run0Rows.map Grid.ofRows
private theorem box13233_13_gram23_run0_eq : (box13233_13_gram21_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_13_gram23_run0 := by decide +kernel

private theorem box13233_13_gram23_run : box13233_13_gram21_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_13_gram23_run0 :=
  box13233_13_gram23_run0_eq

private def box13233_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram23_run0 0 0 4 8 (123480351860283) false).map Grid.toRows)
private def box13233_13_gram23_left : Option (Grid 12) := box13233_13_gram23_leftRows.map Grid.ofRows
private theorem box13233_13_gram23_left_eq : splitChild? row13233Orientation.signs box13233_13_gram23_run0 0 0 4 8 (123480351860283) false = box13233_13_gram23_left := by decide +kernel

private def box13233_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_13_gram23_run0 0 0 4 8 (123480351860283) true).map Grid.toRows)
private def box13233_13_gram23_right : Option (Grid 12) := box13233_13_gram23_rightRows.map Grid.ofRows
private theorem box13233_13_gram23_right_eq : splitChild? row13233Orientation.signs box13233_13_gram23_run0 0 0 4 8 (123480351860283) true = box13233_13_gram23_right := by decide +kernel

private def box13233_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram23_left.bind (run row13233Orientation.signs 32 0xa9429261423121306120321021a842a6a29682b592a46184423121306120321021a964a842a8b296a29642969286918482a381a3814332a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a6b9a4b8a4a984))).map Grid.toRows)
private def box13233_13_gram24_run0 : Option (Grid 12) := box13233_13_gram24_run0Rows.map Grid.ofRows
private theorem box13233_13_gram24_run0_eq : (box13233_13_gram23_left.bind (run row13233Orientation.signs 32 0xa9429261423121306120321021a842a6a29682b592a46184423121306120321021a964a842a8b296a29642969286918482a381a3814332a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a6b9a4b8a4a984)) = box13233_13_gram24_run0 := by decide +kernel

private def box13233_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram24_run0.bind (run row13233Orientation.signs 13 0xa9429261423121306120321021a842a6a29682b592a461844231))).map Grid.toRows)
private def box13233_13_gram24_run32 : Option (Grid 12) := box13233_13_gram24_run32Rows.map Grid.ofRows
private theorem box13233_13_gram24_run32_eq : (box13233_13_gram24_run0.bind (run row13233Orientation.signs 13 0xa9429261423121306120321021a842a6a29682b592a461844231)) = box13233_13_gram24_run32 := by decide +kernel

private theorem box13233_13_gram24_run : box13233_13_gram23_left.bind (run row13233Orientation.signs 45 0xa9429261423121306120321021a842a6a29682b592a46184423121306120321021a964a842a8b296a29642969286918482a381a3814332a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a6b9a4b8a4a984) = box13233_13_gram24_run32 :=
  run_from_eq row13233Orientation.signs 32 13 0xa9429261423121306120321021a842a6a29682b592a46184423121306120321021a964a842a8b296a29642969286918482a381a3814332a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a6b9a4b8a4a984 box13233_13_gram24_run0_eq (box13233_13_gram24_run32_eq)

def box13233_13_gram24 : Tree 12 := .close 45 0xa9429261423121306120321021a842a6a29682b592a46184423121306120321021a964a842a8b296a29642969286918482a381a3814332a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a6b9a4b8a4a984
private theorem box13233_13_gram24_checked : box13233_13_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box13233_13_gram24_run (by decide +kernel)

private def box13233_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram23_right.bind (run row13233Orientation.signs 32 0x93219130213093103210219772859384908480a37183906282a172a1923132a021304310321021a9a29682969286a0869384a184918481a38143a031403182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a643857285b9a4b8a491a481a4a9847584))).map Grid.toRows)
private def box13233_13_gram25_run0 : Option (Grid 12) := box13233_13_gram25_run0Rows.map Grid.ofRows
private theorem box13233_13_gram25_run0_eq : (box13233_13_gram23_right.bind (run row13233Orientation.signs 32 0x93219130213093103210219772859384908480a37183906282a172a1923132a021304310321021a9a29682969286a0869384a184918481a38143a031403182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a643857285b9a4b8a491a481a4a9847584)) = box13233_13_gram25_run0 := by decide +kernel

private def box13233_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram25_run0.bind (run row13233Orientation.signs 22 0x93219130213093103210219772859384908480a37183906282a172a1923132a021304310321021a9a2968296))).map Grid.toRows)
private def box13233_13_gram25_run32 : Option (Grid 12) := box13233_13_gram25_run32Rows.map Grid.ofRows
private theorem box13233_13_gram25_run32_eq : (box13233_13_gram25_run0.bind (run row13233Orientation.signs 22 0x93219130213093103210219772859384908480a37183906282a172a1923132a021304310321021a9a2968296)) = box13233_13_gram25_run32 := by decide +kernel

private theorem box13233_13_gram25_run : box13233_13_gram23_right.bind (run row13233Orientation.signs 54 0x93219130213093103210219772859384908480a37183906282a172a1923132a021304310321021a9a29682969286a0869384a184918481a38143a031403182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a643857285b9a4b8a491a481a4a9847584) = box13233_13_gram25_run32 :=
  run_from_eq row13233Orientation.signs 32 22 0x93219130213093103210219772859384908480a37183906282a172a1923132a021304310321021a9a29682969286a0869384a184918481a38143a031403182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a643857285b9a4b8a491a481a4a9847584 box13233_13_gram25_run0_eq (box13233_13_gram25_run32_eq)

def box13233_13_gram25 : Tree 12 := .close 54 0x93219130213093103210219772859384908480a37183906282a172a1923132a021304310321021a9a29682969286a0869384a184918481a38143a031403182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a643857285b9a4b8a491a481a4a9847584
private theorem box13233_13_gram25_checked : box13233_13_gram25.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box13233_13_gram25_run (by decide +kernel)

def box13233_13_gram23 : Tree 12 := .split 1 0xa387 4 8 (123480351860283) box13233_13_gram24 box13233_13_gram25
private theorem box13233_13_gram23_checked : box13233_13_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram23_run box13233_13_gram23_left_eq box13233_13_gram23_right_eq box13233_13_gram24_checked box13233_13_gram25_checked

def box13233_13_gram21 : Tree 12 := .split 0 0x0 8 10 (-42055032984459) box13233_13_gram22 box13233_13_gram23
private theorem box13233_13_gram21_checked : box13233_13_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box13233_13_gram21_run box13233_13_gram21_left_eq box13233_13_gram21_right_eq box13233_13_gram22_checked box13233_13_gram23_checked

private def box13233_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram20_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b49184a854a354825471839543814342502130431054ba63b963b8b3a54385a5b4b8a4938453845084a3545043b341403132a0431054ba4385a285a5b4a0314031431054ba4385a5b4a0414031431054ba4385a5b463949384403164a842a8b1a7548743874385b784a5847584a084))).map Grid.toRows)
private def box13233_13_gram26_run0 : Option (Grid 12) := box13233_13_gram26_run0Rows.map Grid.ofRows
private theorem box13233_13_gram26_run0_eq : (box13233_13_gram20_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b49184a854a354825471839543814342502130431054ba63b963b8b3a54385a5b4b8a4938453845084a3545043b341403132a0431054ba4385a285a5b4a0314031431054ba4385a5b4a0414031431054ba4385a5b463949384403164a842a8b1a7548743874385b784a5847584a084)) = box13233_13_gram26_run0 := by decide +kernel

private def box13233_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_13_gram26_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b49184a854a354825471839543814342502130431054ba63b963b8b3a54385a5b4b8a4938453845084a3545043b341))).map Grid.toRows)
private def box13233_13_gram26_run32 : Option (Grid 12) := box13233_13_gram26_run32Rows.map Grid.ofRows
private theorem box13233_13_gram26_run32_eq : (box13233_13_gram26_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b49184a854a354825471839543814342502130431054ba63b963b8b3a54385a5b4b8a4938453845084a3545043b341)) = box13233_13_gram26_run32 := by decide +kernel

private theorem box13233_13_gram26_run : box13233_13_gram20_right.bind (run row13233Orientation.signs 64 0x3210219792a632a6a985a28592857285a5b49184a854a354825471839543814342502130431054ba63b963b8b3a54385a5b4b8a4938453845084a3545043b341403132a0431054ba4385a285a5b4a0314031431054ba4385a5b4a0414031431054ba4385a5b463949384403164a842a8b1a7548743874385b784a5847584a084) = box13233_13_gram26_run32 :=
  run_from_eq row13233Orientation.signs 32 32 0x3210219792a632a6a985a28592857285a5b49184a854a354825471839543814342502130431054ba63b963b8b3a54385a5b4b8a4938453845084a3545043b341403132a0431054ba4385a285a5b4a0314031431054ba4385a5b4a0414031431054ba4385a5b463949384403164a842a8b1a7548743874385b784a5847584a084 box13233_13_gram26_run0_eq (box13233_13_gram26_run32_eq)

def box13233_13_gram26 : Tree 12 := .close 64 0x3210219792a632a6a985a28592857285a5b49184a854a354825471839543814342502130431054ba63b963b8b3a54385a5b4b8a4938453845084a3545043b341403132a0431054ba4385a285a5b4a0314031431054ba4385a5b4a0414031431054ba4385a5b463949384403164a842a8b1a7548743874385b784a5847584a084
private theorem box13233_13_gram26_checked : box13233_13_gram26.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box13233_13_gram26_run (by decide +kernel)

def box13233_13_gram20 : Tree 12 := .split 2 0x84baa387 4 8 (134623421056961) box13233_13_gram21 box13233_13_gram26
private theorem box13233_13_gram20_checked : box13233_13_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram20_run box13233_13_gram20_left_eq box13233_13_gram20_right_eq box13233_13_gram21_checked box13233_13_gram26_checked

def box13233_13_gram18 : Tree 12 := .split 0 0x0 8 10 (-56427773866590) box13233_13_gram19 box13233_13_gram20
private theorem box13233_13_gram18_checked : box13233_13_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram18_run box13233_13_gram18_left_eq box13233_13_gram18_right_eq box13233_13_gram19_checked box13233_13_gram20_checked

def box13233_13_gram16 : Tree 12 := .split 2 0x548781a4 8 10 (-85173255630851) box13233_13_gram17 box13233_13_gram18
private theorem box13233_13_gram16_checked : box13233_13_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_13_gram16_run box13233_13_gram16_left_eq box13233_13_gram16_right_eq box13233_13_gram17_checked box13233_13_gram18_checked

def box13233_13_gram0 : Tree 12 := .split 4 0xa9b6917421303210 4 8 (112337282663606) box13233_13_gram1 box13233_13_gram16
private theorem box13233_13_gram0_checked : box13233_13_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_13_start = true :=
  Tree.checkToFrom_split_eq box13233_13_gram0_run box13233_13_gram0_left_eq box13233_13_gram0_right_eq box13233_13_gram1_checked box13233_13_gram16_checked

def box13233_13 : CoherenceTree 12 := .box box13233_13_gram0

theorem box13233_13_checked : box13233_13.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13233_13_gram0)
    box13233_13_start_eq box13233_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
