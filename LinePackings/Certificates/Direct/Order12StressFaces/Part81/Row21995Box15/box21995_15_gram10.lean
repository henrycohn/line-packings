module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram9_left.bind (run row21995Orientation.signs 8 0x21303210a8b27032b251213032102150))).map Grid.toRows)
private def box21995_15_gram10_run0 : Option (Grid 12) := box21995_15_gram10_run0Rows.map Grid.ofRows
private theorem box21995_15_gram10_run0_eq : (box21995_15_gram9_left.bind (run row21995Orientation.signs 8 0x21303210a8b27032b251213032102150)) = box21995_15_gram10_run0 := by decide +kernel

private theorem box21995_15_gram10_run : box21995_15_gram9_left.bind (run row21995Orientation.signs 8 0x21303210a8b27032b251213032102150) = box21995_15_gram10_run0 :=
  box21995_15_gram10_run0_eq

private def box21995_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram10_run0 0 0 1 11 (61926785565965) false).map Grid.toRows)
private def box21995_15_gram10_left : Option (Grid 12) := box21995_15_gram10_leftRows.map Grid.ofRows
private theorem box21995_15_gram10_left_eq : splitChild? row21995Orientation.signs box21995_15_gram10_run0 0 0 1 11 (61926785565965) false = box21995_15_gram10_left := by decide +kernel

private def box21995_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram10_run0 0 0 1 11 (61926785565965) true).map Grid.toRows)
private def box21995_15_gram10_right : Option (Grid 12) := box21995_15_gram10_rightRows.map Grid.ofRows
private theorem box21995_15_gram10_right_eq : splitChild? row21995Orientation.signs box21995_15_gram10_run0 0 0 1 11 (61926785565965) true = box21995_15_gram10_right := by decide +kernel

private def box21995_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram10_left.bind (run row21995Orientation.signs 1 0xb321))).map Grid.toRows)
private def box21995_15_gram11_run0 : Option (Grid 12) := box21995_15_gram11_run0Rows.map Grid.ofRows
private theorem box21995_15_gram11_run0_eq : (box21995_15_gram10_left.bind (run row21995Orientation.signs 1 0xb321)) = box21995_15_gram11_run0 := by decide +kernel

private theorem box21995_15_gram11_run : box21995_15_gram10_left.bind (run row21995Orientation.signs 1 0xb321) = box21995_15_gram11_run0 :=
  box21995_15_gram11_run0_eq

private def box21995_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram11_run0 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box21995_15_gram11_left : Option (Grid 12) := box21995_15_gram11_leftRows.map Grid.ofRows
private theorem box21995_15_gram11_left_eq : splitChild? row21995Orientation.signs box21995_15_gram11_run0 0 0 0 5 (172095489164438) false = box21995_15_gram11_left := by decide +kernel

private def box21995_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram11_run0 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box21995_15_gram11_right : Option (Grid 12) := box21995_15_gram11_rightRows.map Grid.ofRows
private theorem box21995_15_gram11_right_eq : splitChild? row21995Orientation.signs box21995_15_gram11_run0 0 0 0 5 (172095489164438) true = box21995_15_gram11_right := by decide +kernel

private def box21995_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram11_left.bind (run row21995Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box21995_15_gram12_run0 : Option (Grid 12) := box21995_15_gram12_run0Rows.map Grid.ofRows
private theorem box21995_15_gram12_run0_eq : (box21995_15_gram11_left.bind (run row21995Orientation.signs 7 0x3251532032512130532032102150)) = box21995_15_gram12_run0 := by decide +kernel

private theorem box21995_15_gram12_run : box21995_15_gram11_left.bind (run row21995Orientation.signs 7 0x3251532032512130532032102150) = box21995_15_gram12_run0 :=
  box21995_15_gram12_run0_eq

def box21995_15_gram12 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box21995_15_gram12_checked : box21995_15_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram12_run (by decide +kernel)

private def box21995_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram11_right.bind (run row21995Orientation.signs 32 0xa3b8a1b8a1b5b2a343a2b352a532a8b181baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25142312130321081baa3b8a1b8a1b5b2a3a3b243a2b352a532a8b12130321081baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25121303210a3b8a1b8a1b5b352a532213032108053a3b2b351b25121505310))).map Grid.toRows)
private def box21995_15_gram13_run0 : Option (Grid 12) := box21995_15_gram13_run0Rows.map Grid.ofRows
private theorem box21995_15_gram13_run0_eq : (box21995_15_gram11_right.bind (run row21995Orientation.signs 32 0xa3b8a1b8a1b5b2a343a2b352a532a8b181baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25142312130321081baa3b8a1b8a1b5b2a3a3b243a2b352a532a8b12130321081baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25121303210a3b8a1b8a1b5b352a532213032108053a3b2b351b25121505310)) = box21995_15_gram13_run0 := by decide +kernel

private def box21995_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram13_run0.bind (run row21995Orientation.signs 30 0xa3b8a1b8a1b5b2a343a2b352a532a8b181baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25142312130321081baa3b8a1b8a1b5b2a3a3b243a2))).map Grid.toRows)
private def box21995_15_gram13_run32 : Option (Grid 12) := box21995_15_gram13_run32Rows.map Grid.ofRows
private theorem box21995_15_gram13_run32_eq : (box21995_15_gram13_run0.bind (run row21995Orientation.signs 30 0xa3b8a1b8a1b5b2a343a2b352a532a8b181baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25142312130321081baa3b8a1b8a1b5b2a3a3b243a2)) = box21995_15_gram13_run32 := by decide +kernel

private theorem box21995_15_gram13_run : box21995_15_gram11_right.bind (run row21995Orientation.signs 62 0xa3b8a1b8a1b5b2a343a2b352a532a8b181baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25142312130321081baa3b8a1b8a1b5b2a3a3b243a2b352a532a8b12130321081baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25121303210a3b8a1b8a1b5b352a532213032108053a3b2b351b25121505310) = box21995_15_gram13_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xa3b8a1b8a1b5b2a343a2b352a532a8b181baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25142312130321081baa3b8a1b8a1b5b2a3a3b243a2b352a532a8b12130321081baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25121303210a3b8a1b8a1b5b352a532213032108053a3b2b351b25121505310 box21995_15_gram13_run0_eq (box21995_15_gram13_run32_eq)

private def box21995_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram13_run32 0 0 1 11 (56585049963904) false).map Grid.toRows)
private def box21995_15_gram13_left : Option (Grid 12) := box21995_15_gram13_leftRows.map Grid.ofRows
private theorem box21995_15_gram13_left_eq : splitChild? row21995Orientation.signs box21995_15_gram13_run32 0 0 1 11 (56585049963904) false = box21995_15_gram13_left := by decide +kernel

private def box21995_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram13_run32 0 0 1 11 (56585049963904) true).map Grid.toRows)
private def box21995_15_gram13_right : Option (Grid 12) := box21995_15_gram13_rightRows.map Grid.ofRows
private theorem box21995_15_gram13_right_eq : splitChild? row21995Orientation.signs box21995_15_gram13_run32 0 0 1 11 (56585049963904) true = box21995_15_gram13_right := by decide +kernel

private def box21995_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram13_left.bind (run row21995Orientation.signs 24 0xa241429692a3a132a2b1943191b0a3b8a1b590a3a3b2a0b243a2b352a532a132a8b1a2b142b1a0b1b351b251b0514231))).map Grid.toRows)
private def box21995_15_gram14_run0 : Option (Grid 12) := box21995_15_gram14_run0Rows.map Grid.ofRows
private theorem box21995_15_gram14_run0_eq : (box21995_15_gram13_left.bind (run row21995Orientation.signs 24 0xa241429692a3a132a2b1943191b0a3b8a1b590a3a3b2a0b243a2b352a532a132a8b1a2b142b1a0b1b351b251b0514231)) = box21995_15_gram14_run0 := by decide +kernel

private theorem box21995_15_gram14_run : box21995_15_gram13_left.bind (run row21995Orientation.signs 24 0xa241429692a3a132a2b1943191b0a3b8a1b590a3a3b2a0b243a2b352a532a132a8b1a2b142b1a0b1b351b251b0514231) = box21995_15_gram14_run0 :=
  box21995_15_gram14_run0_eq

def box21995_15_gram14 : Tree 12 := .close 24 0xa241429692a3a132a2b1943191b0a3b8a1b590a3a3b2a0b243a2b352a532a132a8b1a2b142b1a0b1b351b251b0514231
private theorem box21995_15_gram14_checked : box21995_15_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram14_run (by decide +kernel)

private def box21995_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram13_right.bind (run row21995Orientation.signs 32 0xa432a24142314321429692a343a2a342943142314321429692a343a2a342435194b091b0b4a0429654b1a2b1a0b140b1b4a1423194b0b4a0b4909460a3b8a1b592a3908343a2a532a132a2b1a0b140b1b4a1a051b310a3b8a1b898b3a3b2b351b251b051))).map Grid.toRows)
private def box21995_15_gram15_run0 : Option (Grid 12) := box21995_15_gram15_run0Rows.map Grid.ofRows
private theorem box21995_15_gram15_run0_eq : (box21995_15_gram13_right.bind (run row21995Orientation.signs 32 0xa432a24142314321429692a343a2a342943142314321429692a343a2a342435194b091b0b4a0429654b1a2b1a0b140b1b4a1423194b0b4a0b4909460a3b8a1b592a3908343a2a532a132a2b1a0b140b1b4a1a051b310a3b8a1b898b3a3b2b351b251b051)) = box21995_15_gram15_run0 := by decide +kernel

private def box21995_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram15_run0.bind (run row21995Orientation.signs 18 0xa432a24142314321429692a343a2a342943142314321429692a343a2a342435194b091b0))).map Grid.toRows)
private def box21995_15_gram15_run32 : Option (Grid 12) := box21995_15_gram15_run32Rows.map Grid.ofRows
private theorem box21995_15_gram15_run32_eq : (box21995_15_gram15_run0.bind (run row21995Orientation.signs 18 0xa432a24142314321429692a343a2a342943142314321429692a343a2a342435194b091b0)) = box21995_15_gram15_run32 := by decide +kernel

private theorem box21995_15_gram15_run : box21995_15_gram13_right.bind (run row21995Orientation.signs 50 0xa432a24142314321429692a343a2a342943142314321429692a343a2a342435194b091b0b4a0429654b1a2b1a0b140b1b4a1423194b0b4a0b4909460a3b8a1b592a3908343a2a532a132a2b1a0b140b1b4a1a051b310a3b8a1b898b3a3b2b351b251b051) = box21995_15_gram15_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xa432a24142314321429692a343a2a342943142314321429692a343a2a342435194b091b0b4a0429654b1a2b1a0b140b1b4a1423194b0b4a0b4909460a3b8a1b592a3908343a2a532a132a2b1a0b140b1b4a1a051b310a3b8a1b898b3a3b2b351b251b051 box21995_15_gram15_run0_eq (box21995_15_gram15_run32_eq)

def box21995_15_gram15 : Tree 12 := .close 50 0xa432a24142314321429692a343a2a342943142314321429692a343a2a342435194b091b0b4a0429654b1a2b1a0b140b1b4a1423194b0b4a0b4909460a3b8a1b592a3908343a2a532a132a2b1a0b140b1b4a1a051b310a3b8a1b898b3a3b2b351b251b051
private theorem box21995_15_gram15_checked : box21995_15_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram15_run (by decide +kernel)

def box21995_15_gram13 : Tree 12 := .split 62 0xa3b8a1b8a1b5b2a343a2b352a532a8b181baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25142312130321081baa3b8a1b8a1b5b2a3a3b243a2b352a532a8b12130321081baa3b8a1b8a1b5b2a3a3b2b352a532a8b1a2b142b1b25121303210a3b8a1b8a1b5b352a532213032108053a3b2b351b25121505310 1 11 (56585049963904) box21995_15_gram14 box21995_15_gram15
private theorem box21995_15_gram13_checked : box21995_15_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram13_run box21995_15_gram13_left_eq box21995_15_gram13_right_eq box21995_15_gram14_checked box21995_15_gram15_checked

def box21995_15_gram11 : Tree 12 := .split 1 0xb321 0 5 (172095489164438) box21995_15_gram12 box21995_15_gram13
private theorem box21995_15_gram11_checked : box21995_15_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram11_run box21995_15_gram11_left_eq box21995_15_gram11_right_eq box21995_15_gram12_checked box21995_15_gram13_checked

private theorem box21995_15_gram16_run : box21995_15_gram10_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram10_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram10_right

private def box21995_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram10_right 0 0 0 5 (172095489164438) false).map Grid.toRows)
private def box21995_15_gram16_left : Option (Grid 12) := box21995_15_gram16_leftRows.map Grid.ofRows
private theorem box21995_15_gram16_left_eq : splitChild? row21995Orientation.signs box21995_15_gram10_right 0 0 0 5 (172095489164438) false = box21995_15_gram16_left := by decide +kernel

private def box21995_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram10_right 0 0 0 5 (172095489164438) true).map Grid.toRows)
private def box21995_15_gram16_right : Option (Grid 12) := box21995_15_gram16_rightRows.map Grid.ofRows
private theorem box21995_15_gram16_right_eq : splitChild? row21995Orientation.signs box21995_15_gram10_right 0 0 0 5 (172095489164438) true = box21995_15_gram16_right := by decide +kernel

private def box21995_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram16_left.bind (run row21995Orientation.signs 7 0x3251532032512130532032102150))).map Grid.toRows)
private def box21995_15_gram17_run0 : Option (Grid 12) := box21995_15_gram17_run0Rows.map Grid.ofRows
private theorem box21995_15_gram17_run0_eq : (box21995_15_gram16_left.bind (run row21995Orientation.signs 7 0x3251532032512130532032102150)) = box21995_15_gram17_run0 := by decide +kernel

private theorem box21995_15_gram17_run : box21995_15_gram16_left.bind (run row21995Orientation.signs 7 0x3251532032512130532032102150) = box21995_15_gram17_run0 :=
  box21995_15_gram17_run0_eq

def box21995_15_gram17 : Tree 12 := .close 7 0x3251532032512130532032102150
private theorem box21995_15_gram17_checked : box21995_15_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram17_run (by decide +kernel)

private def box21995_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram16_right.bind (run row21995Orientation.signs 32 0x542181328271423121303210825343a28132a2b142b18271b251213071203210a1b8a1b58253a5322130321021303210a3b88053a3b2b351b251b32121505310))).map Grid.toRows)
private def box21995_15_gram18_run0 : Option (Grid 12) := box21995_15_gram18_run0Rows.map Grid.ofRows
private theorem box21995_15_gram18_run0_eq : (box21995_15_gram16_right.bind (run row21995Orientation.signs 32 0x542181328271423121303210825343a28132a2b142b18271b251213071203210a1b8a1b58253a5322130321021303210a3b88053a3b2b351b251b32121505310)) = box21995_15_gram18_run0 := by decide +kernel

private theorem box21995_15_gram18_run : box21995_15_gram16_right.bind (run row21995Orientation.signs 32 0x542181328271423121303210825343a28132a2b142b18271b251213071203210a1b8a1b58253a5322130321021303210a3b88053a3b2b351b251b32121505310) = box21995_15_gram18_run0 :=
  box21995_15_gram18_run0_eq

private def box21995_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram18_run0 0 0 1 11 (67268521168026) false).map Grid.toRows)
private def box21995_15_gram18_left : Option (Grid 12) := box21995_15_gram18_leftRows.map Grid.ofRows
private theorem box21995_15_gram18_left_eq : splitChild? row21995Orientation.signs box21995_15_gram18_run0 0 0 1 11 (67268521168026) false = box21995_15_gram18_left := by decide +kernel

private def box21995_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram18_run0 0 0 1 11 (67268521168026) true).map Grid.toRows)
private def box21995_15_gram18_right : Option (Grid 12) := box21995_15_gram18_rightRows.map Grid.ofRows
private theorem box21995_15_gram18_right_eq : splitChild? row21995Orientation.signs box21995_15_gram18_run0 0 0 1 11 (67268521168026) true = box21995_15_gram18_right := by decide +kernel

private def box21995_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram18_left.bind (run row21995Orientation.signs 32 0x43a254b142b1a0b1b4604051543143a254b142b1b460405154b1b46040515431423143a254b1a2b142b1b690b46090834351405154314231b690a3b8a1b598b3908343a2a53254b1a2b1b4a14350b310a3b8a1b8a1b598b3a3b2a0b2a532a8b154b142b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram19_run0 : Option (Grid 12) := box21995_15_gram19_run0Rows.map Grid.ofRows
private theorem box21995_15_gram19_run0_eq : (box21995_15_gram18_left.bind (run row21995Orientation.signs 32 0x43a254b142b1a0b1b4604051543143a254b142b1b460405154b1b46040515431423143a254b1a2b142b1b690b46090834351405154314231b690a3b8a1b598b3908343a2a53254b1a2b1b4a14350b310a3b8a1b8a1b598b3a3b2a0b2a532a8b154b142b1b351b251b051)) = box21995_15_gram19_run0 := by decide +kernel

private def box21995_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram19_run0.bind (run row21995Orientation.signs 21 0x43a254b142b1a0b1b4604051543143a254b142b1b460405154b1b46040515431423143a254b1a2b142b1))).map Grid.toRows)
private def box21995_15_gram19_run32 : Option (Grid 12) := box21995_15_gram19_run32Rows.map Grid.ofRows
private theorem box21995_15_gram19_run32_eq : (box21995_15_gram19_run0.bind (run row21995Orientation.signs 21 0x43a254b142b1a0b1b4604051543143a254b142b1b460405154b1b46040515431423143a254b1a2b142b1)) = box21995_15_gram19_run32 := by decide +kernel

private theorem box21995_15_gram19_run : box21995_15_gram18_left.bind (run row21995Orientation.signs 53 0x43a254b142b1a0b1b4604051543143a254b142b1b460405154b1b46040515431423143a254b1a2b142b1b690b46090834351405154314231b690a3b8a1b598b3908343a2a53254b1a2b1b4a14350b310a3b8a1b8a1b598b3a3b2a0b2a532a8b154b142b1b351b251b051) = box21995_15_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x43a254b142b1a0b1b4604051543143a254b142b1b460405154b1b46040515431423143a254b1a2b142b1b690b46090834351405154314231b690a3b8a1b598b3908343a2a53254b1a2b1b4a14350b310a3b8a1b8a1b598b3a3b2a0b2a532a8b154b142b1b351b251b051 box21995_15_gram19_run0_eq (box21995_15_gram19_run32_eq)

private def box21995_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram19_run32 0 0 0 5 (174781444056224) false).map Grid.toRows)
private def box21995_15_gram19_left : Option (Grid 12) := box21995_15_gram19_leftRows.map Grid.ofRows
private theorem box21995_15_gram19_left_eq : splitChild? row21995Orientation.signs box21995_15_gram19_run32 0 0 0 5 (174781444056224) false = box21995_15_gram19_left := by decide +kernel

private def box21995_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram19_run32 0 0 0 5 (174781444056224) true).map Grid.toRows)
private def box21995_15_gram19_right : Option (Grid 12) := box21995_15_gram19_rightRows.map Grid.ofRows
private theorem box21995_15_gram19_right_eq : splitChild? row21995Orientation.signs box21995_15_gram19_run32 0 0 0 5 (174781444056224) true = box21995_15_gram19_right := by decide +kernel

private def box21995_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram19_left.bind (run row21995Orientation.signs 32 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321a6b094b0b4a0b690b4909460b64021303210a3b8a1b8a1b598b39083805343a2a042a5328132a2b142b1a0b18271b351b251b051405154314231b4a021505310))).map Grid.toRows)
private def box21995_15_gram20_run0 : Option (Grid 12) := box21995_15_gram20_run0Rows.map Grid.ofRows
private theorem box21995_15_gram20_run0_eq : (box21995_15_gram19_left.bind (run row21995Orientation.signs 32 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321a6b094b0b4a0b690b4909460b64021303210a3b8a1b8a1b598b39083805343a2a042a5328132a2b142b1a0b18271b351b251b051405154314231b4a021505310)) = box21995_15_gram20_run0 := by decide +kernel

private def box21995_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram20_run0.bind (run row21995Orientation.signs 32 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321))).map Grid.toRows)
private def box21995_15_gram20_run32 : Option (Grid 12) := box21995_15_gram20_run32Rows.map Grid.ofRows
private theorem box21995_15_gram20_run32_eq : (box21995_15_gram20_run0.bind (run row21995Orientation.signs 32 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321)) = box21995_15_gram20_run32 := by decide +kernel

private def box21995_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram20_run32.bind (run row21995Orientation.signs 4 0x4321213032104296))).map Grid.toRows)
private def box21995_15_gram20_run64 : Option (Grid 12) := box21995_15_gram20_run64Rows.map Grid.ofRows
private theorem box21995_15_gram20_run64_eq : (box21995_15_gram20_run32.bind (run row21995Orientation.signs 4 0x4321213032104296)) = box21995_15_gram20_run64 := by decide +kernel

private theorem box21995_15_gram20_run : box21995_15_gram19_left.bind (run row21995Orientation.signs 68 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321a6b094b0b4a0b690b4909460b64021303210a3b8a1b8a1b598b39083805343a2a042a5328132a2b142b1a0b18271b351b251b051405154314231b4a021505310) = box21995_15_gram20_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321a6b094b0b4a0b690b4909460b64021303210a3b8a1b8a1b598b39083805343a2a042a5328132a2b142b1a0b18271b351b251b051405154314231b4a021505310 box21995_15_gram20_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321 box21995_15_gram20_run32_eq (box21995_15_gram20_run64_eq))

def box21995_15_gram20 : Tree 12 := .close 68 0x432121303210429692a3a24343a2a342a2b1b25142314321a9b094b0b4a021303210a3b84296a16492a392839083825361b243a2a042a132a2b142b1a0b1b251405154314231b321a6b094b0b4a0b690b4909460b64021303210a3b8a1b8a1b598b39083805343a2a042a5328132a2b142b1a0b18271b351b251b051405154314231b4a021505310
private theorem box21995_15_gram20_checked : box21995_15_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram20_run (by decide +kernel)

private def box21995_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram19_right.bind (run row21995Orientation.signs 32 0x4321429694a392a3a24343a2a342a2b1b25142314321a9b0213032104296a16492a3928390838253a6b094b061b0b4a0b69021303210a3b898b39083805343a242b1a0b1b351b0514051543121505310))).map Grid.toRows)
private def box21995_15_gram21_run0 : Option (Grid 12) := box21995_15_gram21_run0Rows.map Grid.ofRows
private theorem box21995_15_gram21_run0_eq : (box21995_15_gram19_right.bind (run row21995Orientation.signs 32 0x4321429694a392a3a24343a2a342a2b1b25142314321a9b0213032104296a16492a3928390838253a6b094b061b0b4a0b69021303210a3b898b39083805343a242b1a0b1b351b0514051543121505310)) = box21995_15_gram21_run0 := by decide +kernel

private def box21995_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram21_run0.bind (run row21995Orientation.signs 8 0x4321429694a392a3a24343a2a342a2b1))).map Grid.toRows)
private def box21995_15_gram21_run32 : Option (Grid 12) := box21995_15_gram21_run32Rows.map Grid.ofRows
private theorem box21995_15_gram21_run32_eq : (box21995_15_gram21_run0.bind (run row21995Orientation.signs 8 0x4321429694a392a3a24343a2a342a2b1)) = box21995_15_gram21_run32 := by decide +kernel

private theorem box21995_15_gram21_run : box21995_15_gram19_right.bind (run row21995Orientation.signs 40 0x4321429694a392a3a24343a2a342a2b1b25142314321a9b0213032104296a16492a3928390838253a6b094b061b0b4a0b69021303210a3b898b39083805343a242b1a0b1b351b0514051543121505310) = box21995_15_gram21_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x4321429694a392a3a24343a2a342a2b1b25142314321a9b0213032104296a16492a3928390838253a6b094b061b0b4a0b69021303210a3b898b39083805343a242b1a0b1b351b0514051543121505310 box21995_15_gram21_run0_eq (box21995_15_gram21_run32_eq)

def box21995_15_gram21 : Tree 12 := .close 40 0x4321429694a392a3a24343a2a342a2b1b25142314321a9b0213032104296a16492a3928390838253a6b094b061b0b4a0b69021303210a3b898b39083805343a242b1a0b1b351b0514051543121505310
private theorem box21995_15_gram21_checked : box21995_15_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram21_run (by decide +kernel)

def box21995_15_gram19 : Tree 12 := .split 53 0x43a254b142b1a0b1b4604051543143a254b142b1b460405154b1b46040515431423143a254b1a2b142b1b690b46090834351405154314231b690a3b8a1b598b3908343a2a53254b1a2b1b4a14350b310a3b8a1b8a1b598b3a3b2a0b2a532a8b154b142b1b351b251b051 0 5 (174781444056224) box21995_15_gram20 box21995_15_gram21
private theorem box21995_15_gram19_checked : box21995_15_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram19_run box21995_15_gram19_left_eq box21995_15_gram19_right_eq box21995_15_gram20_checked box21995_15_gram21_checked

private def box21995_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram18_right.bind (run row21995Orientation.signs 32 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1a2b142b140b1423191b0b4a0b690b460a1b5908343a2a532a2b1a0b14051b690a3b8a1b598b39083a3b2b310a1b898b3a0b2a532a8b154b142b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram22_run0 : Option (Grid 12) := box21995_15_gram22_run0Rows.map Grid.ofRows
private theorem box21995_15_gram22_run0_eq : (box21995_15_gram18_right.bind (run row21995Orientation.signs 32 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1a2b142b140b1423191b0b4a0b690b460a1b5908343a2a532a2b1a0b14051b690a3b8a1b598b39083a3b2b310a1b898b3a0b2a532a8b154b142b1b351b251b051)) = box21995_15_gram22_run0 := by decide +kernel

private def box21995_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram22_run0.bind (run row21995Orientation.signs 32 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1))).map Grid.toRows)
private def box21995_15_gram22_run32 : Option (Grid 12) := box21995_15_gram22_run32Rows.map Grid.ofRows
private theorem box21995_15_gram22_run32_eq : (box21995_15_gram22_run0.bind (run row21995Orientation.signs 32 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1)) = box21995_15_gram22_run32 := by decide +kernel

private def box21995_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram22_run32.bind (run row21995Orientation.signs 19 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b460))).map Grid.toRows)
private def box21995_15_gram22_run64 : Option (Grid 12) := box21995_15_gram22_run64Rows.map Grid.ofRows
private theorem box21995_15_gram22_run64_eq : (box21995_15_gram22_run32.bind (run row21995Orientation.signs 19 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b460)) = box21995_15_gram22_run64 := by decide +kernel

private theorem box21995_15_gram22_run : box21995_15_gram18_right.bind (run row21995Orientation.signs 83 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1a2b142b140b1423191b0b4a0b690b460a1b5908343a2a532a2b1a0b14051b690a3b8a1b598b39083a3b2b310a1b898b3a0b2a532a8b154b142b1b351b251b051) = box21995_15_gram22_run64 :=
  run_from_eq row21995Orientation.signs 32 51 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1a2b142b140b1423191b0b4a0b690b460a1b5908343a2a532a2b1a0b14051b690a3b8a1b598b39083a3b2b310a1b898b3a0b2a532a8b154b142b1b351b251b051 box21995_15_gram22_run0_eq (run_from_eq row21995Orientation.signs 32 19 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1 box21995_15_gram22_run32_eq (box21995_15_gram22_run64_eq))

private def box21995_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram22_run64 0 0 0 5 (174781444056224) false).map Grid.toRows)
private def box21995_15_gram22_left : Option (Grid 12) := box21995_15_gram22_leftRows.map Grid.ofRows
private theorem box21995_15_gram22_left_eq : splitChild? row21995Orientation.signs box21995_15_gram22_run64 0 0 0 5 (174781444056224) false = box21995_15_gram22_left := by decide +kernel

private def box21995_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram22_run64 0 0 0 5 (174781444056224) true).map Grid.toRows)
private def box21995_15_gram22_right : Option (Grid 12) := box21995_15_gram22_rightRows.map Grid.ofRows
private theorem box21995_15_gram22_right_eq : splitChild? row21995Orientation.signs box21995_15_gram22_run64 0 0 0 5 (174781444056224) true = box21995_15_gram22_right := by decide +kernel

private def box21995_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram22_left.bind (run row21995Orientation.signs 32 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b251405154314231b321a6b094b0b4a0b69021303210a3b8a1b8a16498b390838253805361b2a0b243a2813254b1a2b182b142b1a0b1b3514351b251b051b46021505310))).map Grid.toRows)
private def box21995_15_gram23_run0 : Option (Grid 12) := box21995_15_gram23_run0Rows.map Grid.ofRows
private theorem box21995_15_gram23_run0_eq : (box21995_15_gram22_left.bind (run row21995Orientation.signs 32 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b251405154314231b321a6b094b0b4a0b69021303210a3b8a1b8a16498b390838253805361b2a0b243a2813254b1a2b182b142b1a0b1b3514351b251b051b46021505310)) = box21995_15_gram23_run0 := by decide +kernel

private def box21995_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram23_run0.bind (run row21995Orientation.signs 32 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b2514051))).map Grid.toRows)
private def box21995_15_gram23_run32 : Option (Grid 12) := box21995_15_gram23_run32Rows.map Grid.ofRows
private theorem box21995_15_gram23_run32_eq : (box21995_15_gram23_run0.bind (run row21995Orientation.signs 32 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b2514051)) = box21995_15_gram23_run32 := by decide +kernel

private def box21995_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram23_run32.bind (run row21995Orientation.signs 32 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083))).map Grid.toRows)
private def box21995_15_gram23_run64 : Option (Grid 12) := box21995_15_gram23_run64Rows.map Grid.ofRows
private theorem box21995_15_gram23_run64_eq : (box21995_15_gram23_run32.bind (run row21995Orientation.signs 32 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083)) = box21995_15_gram23_run64 := by decide +kernel

private def box21995_15_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram23_run64.bind (run row21995Orientation.signs 11 0xb621b6402130321061a461b2b642a132a6b1a2b140b1))).map Grid.toRows)
private def box21995_15_gram23_run96 : Option (Grid 12) := box21995_15_gram23_run96Rows.map Grid.ofRows
private theorem box21995_15_gram23_run96_eq : (box21995_15_gram23_run64.bind (run row21995Orientation.signs 11 0xb621b6402130321061a461b2b642a132a6b1a2b140b1)) = box21995_15_gram23_run96 := by decide +kernel

private theorem box21995_15_gram23_run : box21995_15_gram22_left.bind (run row21995Orientation.signs 107 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b251405154314231b321a6b094b0b4a0b69021303210a3b8a1b8a16498b390838253805361b2a0b243a2813254b1a2b182b142b1a0b1b3514351b251b051b46021505310) = box21995_15_gram23_run96 :=
  run_from_eq row21995Orientation.signs 32 75 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b251405154314231b321a6b094b0b4a0b69021303210a3b8a1b8a16498b390838253805361b2a0b243a2813254b1a2b182b142b1a0b1b3514351b251b051b46021505310 box21995_15_gram23_run0_eq (run_from_eq row21995Orientation.signs 32 43 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b2514051 box21995_15_gram23_run32_eq (run_from_eq row21995Orientation.signs 32 11 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083 box21995_15_gram23_run64_eq (box21995_15_gram23_run96_eq)))

def box21995_15_gram23 : Tree 12 := .close 107 0xb621b6402130321061a461b2b642a132a6b1a2b140b1b4a1b2514231b690b4909460a1b8429661a4a16492a3928390838253805361b260b243a2a132a6b194b0b4a0b69021305320321081baa3b861a4a16498b39083805361b260b2a2b142b1a0b140b1b4a1b2514231b321a6b0b690b4909460213053203210a1b8a16498b3908361b243a28132a8b1a2b182b142b1a0b1b251405154314231b321a6b094b0b4a0b69021303210a3b8a1b8a16498b390838253805361b2a0b243a2813254b1a2b182b142b1a0b1b3514351b251b051b46021505310
private theorem box21995_15_gram23_checked : box21995_15_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram23_run (by decide +kernel)

private def box21995_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram22_right.bind (run row21995Orientation.signs 32 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b140b18271b251a6b094b0b4a0b690b4909460213071203210a3b8a1b8a16498b390838253805361b2813282b1a0b1b351b251b0514051543194b0b4a021505310))).map Grid.toRows)
private def box21995_15_gram24_run0 : Option (Grid 12) := box21995_15_gram24_run0Rows.map Grid.ofRows
private theorem box21995_15_gram24_run0_eq : (box21995_15_gram22_right.bind (run row21995Orientation.signs 32 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b140b18271b251a6b094b0b4a0b690b4909460213071203210a3b8a1b8a16498b390838253805361b2813282b1a0b1b351b251b0514051543194b0b4a021505310)) = box21995_15_gram24_run0 := by decide +kernel

private def box21995_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram24_run0.bind (run row21995Orientation.signs 32 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b1))).map Grid.toRows)
private def box21995_15_gram24_run32 : Option (Grid 12) := box21995_15_gram24_run32Rows.map Grid.ofRows
private theorem box21995_15_gram24_run32_eq : (box21995_15_gram24_run0.bind (run row21995Orientation.signs 32 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b1)) = box21995_15_gram24_run32 := by decide +kernel

private def box21995_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram24_run32.bind (run row21995Orientation.signs 32 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b0))).map Grid.toRows)
private def box21995_15_gram24_run64 : Option (Grid 12) := box21995_15_gram24_run64Rows.map Grid.ofRows
private theorem box21995_15_gram24_run64_eq : (box21995_15_gram24_run32.bind (run row21995Orientation.signs 32 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b0)) = box21995_15_gram24_run64 := by decide +kernel

private def box21995_15_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram24_run64.bind (run row21995Orientation.signs 20 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690))).map Grid.toRows)
private def box21995_15_gram24_run96 : Option (Grid 12) := box21995_15_gram24_run96Rows.map Grid.ofRows
private theorem box21995_15_gram24_run96_eq : (box21995_15_gram24_run64.bind (run row21995Orientation.signs 20 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690)) = box21995_15_gram24_run96 := by decide +kernel

private theorem box21995_15_gram24_run : box21995_15_gram22_right.bind (run row21995Orientation.signs 116 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b140b18271b251a6b094b0b4a0b690b4909460213071203210a3b8a1b8a16498b390838253805361b2813282b1a0b1b351b251b0514051543194b0b4a021505310) = box21995_15_gram24_run96 :=
  run_from_eq row21995Orientation.signs 32 84 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b140b18271b251a6b094b0b4a0b690b4909460213071203210a3b8a1b8a16498b390838253805361b2813282b1a0b1b351b251b0514051543194b0b4a021505310 box21995_15_gram24_run0_eq (run_from_eq row21995Orientation.signs 32 52 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b1 box21995_15_gram24_run32_eq (run_from_eq row21995Orientation.signs 32 20 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b0 box21995_15_gram24_run64_eq (box21995_15_gram24_run96_eq)))

def box21995_15_gram24 : Tree 12 := .close 116 0x321032b9219661b4b264926492a391a3a24361b2b642a342a2b142b1b481b2514321a9b094b0b690b49094602130321084baa1b84296a1b481b4a0b49283825384b1a0b160b140b1b48194b0b49094602130321084ba81baa1b861a4a164813240b1b4818271a6b094b0b4a0b490946021307120321084baa1b88253813284b1a0b140b1827194b091b061b0b4a0b690b4909460213071203210a1b8a1649083825361b28132a0b140b18271b251a6b094b0b4a0b690b4909460213071203210a3b8a1b8a16498b390838253805361b2813282b1a0b1b351b251b0514051543194b0b4a021505310
private theorem box21995_15_gram24_checked : box21995_15_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram24_run (by decide +kernel)

def box21995_15_gram22 : Tree 12 := .split 83 0x43a254b142b140514231b46043a254b142b140514231b4a0b46043a254b142b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b14051b4a0b46054b140515431a6b0b46043a254b142b1a0b18491405154314231b4609460a1b584a243a2a53254b1a2b142b140b1423191b0b4a0b690b460a1b5908343a2a532a2b1a0b14051b690a3b8a1b598b39083a3b2b310a1b898b3a0b2a532a8b154b142b1b351b251b051 0 5 (174781444056224) box21995_15_gram23 box21995_15_gram24
private theorem box21995_15_gram22_checked : box21995_15_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram22_run box21995_15_gram22_left_eq box21995_15_gram22_right_eq box21995_15_gram23_checked box21995_15_gram24_checked

def box21995_15_gram18 : Tree 12 := .split 32 0x542181328271423121303210825343a28132a2b142b18271b251213071203210a1b8a1b58253a5322130321021303210a3b88053a3b2b351b251b32121505310 1 11 (67268521168026) box21995_15_gram19 box21995_15_gram22
private theorem box21995_15_gram18_checked : box21995_15_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram18_run box21995_15_gram18_left_eq box21995_15_gram18_right_eq box21995_15_gram19_checked box21995_15_gram22_checked

def box21995_15_gram16 : Tree 12 := .split 0 0x0 0 5 (172095489164438) box21995_15_gram17 box21995_15_gram18
private theorem box21995_15_gram16_checked : box21995_15_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram16_run box21995_15_gram16_left_eq box21995_15_gram16_right_eq box21995_15_gram17_checked box21995_15_gram18_checked

def box21995_15_gram10 : Tree 12 := .split 8 0x21303210a8b27032b251213032102150 1 11 (61926785565965) box21995_15_gram11 box21995_15_gram16
theorem box21995_15_gram10_checked : box21995_15_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram10_run box21995_15_gram10_left_eq box21995_15_gram10_right_eq box21995_15_gram11_checked box21995_15_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
