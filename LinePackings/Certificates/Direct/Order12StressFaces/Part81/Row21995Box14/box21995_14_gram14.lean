module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram13_left.bind (run row21995Orientation.signs 4 0xb310a1b8a8b2b251))).map Grid.toRows)
private def box21995_14_gram14_run0 : Option (Grid 12) := box21995_14_gram14_run0Rows.map Grid.ofRows
private theorem box21995_14_gram14_run0_eq : (box21995_14_gram13_left.bind (run row21995Orientation.signs 4 0xb310a1b8a8b2b251)) = box21995_14_gram14_run0 := by decide +kernel

private theorem box21995_14_gram14_run : box21995_14_gram13_left.bind (run row21995Orientation.signs 4 0xb310a1b8a8b2b251) = box21995_14_gram14_run0 :=
  box21995_14_gram14_run0_eq

private def box21995_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram14_run0 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box21995_14_gram14_left : Option (Grid 12) := box21995_14_gram14_leftRows.map Grid.ofRows
private theorem box21995_14_gram14_left_eq : splitChild? row21995Orientation.signs box21995_14_gram14_run0 0 0 0 5 (177104068401801) false = box21995_14_gram14_left := by decide +kernel

private def box21995_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram14_run0 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box21995_14_gram14_right : Option (Grid 12) := box21995_14_gram14_rightRows.map Grid.ofRows
private theorem box21995_14_gram14_right_eq : splitChild? row21995Orientation.signs box21995_14_gram14_run0 0 0 0 5 (177104068401801) true = box21995_14_gram14_right := by decide +kernel

private def box21995_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram14_left.bind (run row21995Orientation.signs 17 0x3210a1b5a3b2b352a532a2b121303210a3b2b352b251213032102130321021505310))).map Grid.toRows)
private def box21995_14_gram15_run0 : Option (Grid 12) := box21995_14_gram15_run0Rows.map Grid.ofRows
private theorem box21995_14_gram15_run0_eq : (box21995_14_gram14_left.bind (run row21995Orientation.signs 17 0x3210a1b5a3b2b352a532a2b121303210a3b2b352b251213032102130321021505310)) = box21995_14_gram15_run0 := by decide +kernel

private theorem box21995_14_gram15_run : box21995_14_gram14_left.bind (run row21995Orientation.signs 17 0x3210a1b5a3b2b352a532a2b121303210a3b2b352b251213032102130321021505310) = box21995_14_gram15_run0 :=
  box21995_14_gram15_run0_eq

private def box21995_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram15_run0 0 0 1 11 (55810187914986) false).map Grid.toRows)
private def box21995_14_gram15_left : Option (Grid 12) := box21995_14_gram15_leftRows.map Grid.ofRows
private theorem box21995_14_gram15_left_eq : splitChild? row21995Orientation.signs box21995_14_gram15_run0 0 0 1 11 (55810187914986) false = box21995_14_gram15_left := by decide +kernel

private def box21995_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram15_run0 0 0 1 11 (55810187914986) true).map Grid.toRows)
private def box21995_14_gram15_right : Option (Grid 12) := box21995_14_gram15_rightRows.map Grid.ofRows
private theorem box21995_14_gram15_right_eq : splitChild? row21995Orientation.signs box21995_14_gram15_run0 0 0 1 11 (55810187914986) true = box21995_14_gram15_right := by decide +kernel

private def box21995_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram15_left.bind (run row21995Orientation.signs 32 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3a3b263a243a2a532a8b1a5b1a2b142b140b1b4a194b0b4a0b690b4909460a640b31081baa3b8a1b8a1b5a3b2a532a8b1a2b1a0b140b1b4a1b351b251b051a051))).map Grid.toRows)
private def box21995_14_gram16_run0 : Option (Grid 12) := box21995_14_gram16_run0Rows.map Grid.ofRows
private theorem box21995_14_gram16_run0_eq : (box21995_14_gram15_left.bind (run row21995Orientation.signs 32 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3a3b263a243a2a532a8b1a5b1a2b142b140b1b4a194b0b4a0b690b4909460a640b31081baa3b8a1b8a1b5a3b2a532a8b1a2b1a0b140b1b4a1b351b251b051a051)) = box21995_14_gram16_run0 := by decide +kernel

private def box21995_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram16_run0.bind (run row21995Orientation.signs 32 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3))).map Grid.toRows)
private def box21995_14_gram16_run32 : Option (Grid 12) := box21995_14_gram16_run32Rows.map Grid.ofRows
private theorem box21995_14_gram16_run32_eq : (box21995_14_gram16_run0.bind (run row21995Orientation.signs 32 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3)) = box21995_14_gram16_run32 := by decide +kernel

private def box21995_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram16_run32.bind (run row21995Orientation.signs 9 0x219661a4926492a3914343a24362a342a632))).map Grid.toRows)
private def box21995_14_gram16_run64 : Option (Grid 12) := box21995_14_gram16_run64Rows.map Grid.ofRows
private theorem box21995_14_gram16_run64_eq : (box21995_14_gram16_run32.bind (run row21995Orientation.signs 9 0x219661a4926492a3914343a24362a342a632)) = box21995_14_gram16_run64 := by decide +kernel

private theorem box21995_14_gram16_run : box21995_14_gram15_left.bind (run row21995Orientation.signs 73 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3a3b263a243a2a532a8b1a5b1a2b142b140b1b4a194b0b4a0b690b4909460a640b31081baa3b8a1b8a1b5a3b2a532a8b1a2b1a0b140b1b4a1b351b251b051a051) = box21995_14_gram16_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3a3b263a243a2a532a8b1a5b1a2b142b140b1b4a194b0b4a0b690b4909460a640b31081baa3b8a1b8a1b5a3b2a532a8b1a2b1a0b140b1b4a1b351b251b051a051 box21995_14_gram16_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3 box21995_14_gram16_run32_eq (box21995_14_gram16_run64_eq))

def box21995_14_gram16 : Tree 12 := .close 73 0x219661a4926492a3914343a24362a342a6324231432194b0946063b9a3b8a1b84296a2b592a3908343a2a8b198b1a5b140b1b4a14231803194b091b061b0b460b64081baa3b8a1b84296a2b5a1b598b392a3a3b263a243a2a532a8b1a5b1a2b142b140b1b4a194b0b4a0b690b4909460a640b31081baa3b8a1b8a1b5a3b2a532a8b1a2b1a0b140b1b4a1b351b251b051a051
private theorem box21995_14_gram16_checked : box21995_14_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram16_run (by decide +kernel)

private def box21995_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram15_right.bind (run row21995Orientation.signs 32 0x4296405154b1b4a0b460405154b194b0b4a0b460405154b1b4a0b46092a3a0514051a3b8a5b154b1b4a0b460a1b5a532a0514051b690b310a1b8a3b2a8b1a5b154b1a2b1b4a1b351b251b051))).map Grid.toRows)
private def box21995_14_gram17_run0 : Option (Grid 12) := box21995_14_gram17_run0Rows.map Grid.ofRows
private theorem box21995_14_gram17_run0_eq : (box21995_14_gram15_right.bind (run row21995Orientation.signs 32 0x4296405154b1b4a0b460405154b194b0b4a0b460405154b1b4a0b46092a3a0514051a3b8a5b154b1b4a0b460a1b5a532a0514051b690b310a1b8a3b2a8b1a5b154b1a2b1b4a1b351b251b051)) = box21995_14_gram17_run0 := by decide +kernel

private def box21995_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram17_run0.bind (run row21995Orientation.signs 6 0x4296405154b1b4a0b4604051))).map Grid.toRows)
private def box21995_14_gram17_run32 : Option (Grid 12) := box21995_14_gram17_run32Rows.map Grid.ofRows
private theorem box21995_14_gram17_run32_eq : (box21995_14_gram17_run0.bind (run row21995Orientation.signs 6 0x4296405154b1b4a0b4604051)) = box21995_14_gram17_run32 := by decide +kernel

private theorem box21995_14_gram17_run : box21995_14_gram15_right.bind (run row21995Orientation.signs 38 0x4296405154b1b4a0b460405154b194b0b4a0b460405154b1b4a0b46092a3a0514051a3b8a5b154b1b4a0b460a1b5a532a0514051b690b310a1b8a3b2a8b1a5b154b1a2b1b4a1b351b251b051) = box21995_14_gram17_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x4296405154b1b4a0b460405154b194b0b4a0b460405154b1b4a0b46092a3a0514051a3b8a5b154b1b4a0b460a1b5a532a0514051b690b310a1b8a3b2a8b1a5b154b1a2b1b4a1b351b251b051 box21995_14_gram17_run0_eq (box21995_14_gram17_run32_eq)

private def box21995_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram17_run32 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram17_left : Option (Grid 12) := box21995_14_gram17_leftRows.map Grid.ofRows
private theorem box21995_14_gram17_left_eq : splitChild? row21995Orientation.signs box21995_14_gram17_run32 0 0 0 5 (171733176178350) false = box21995_14_gram17_left := by decide +kernel

private def box21995_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram17_run32 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram17_right : Option (Grid 12) := box21995_14_gram17_rightRows.map Grid.ofRows
private theorem box21995_14_gram17_right_eq : splitChild? row21995Orientation.signs box21995_14_gram17_run32 0 0 0 5 (171733176178350) true = box21995_14_gram17_right := by decide +kernel

private def box21995_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram17_left.bind (run row21995Orientation.signs 28 0xa4323251a2414231432121305320a3b8429692a3a3b243a2b352a132a2b1b351b251325194b0b4a0213053203210a3b8b351b05121505310))).map Grid.toRows)
private def box21995_14_gram18_run0 : Option (Grid 12) := box21995_14_gram18_run0Rows.map Grid.ofRows
private theorem box21995_14_gram18_run0_eq : (box21995_14_gram17_left.bind (run row21995Orientation.signs 28 0xa4323251a2414231432121305320a3b8429692a3a3b243a2b352a132a2b1b351b251325194b0b4a0213053203210a3b8b351b05121505310)) = box21995_14_gram18_run0 := by decide +kernel

private theorem box21995_14_gram18_run : box21995_14_gram17_left.bind (run row21995Orientation.signs 28 0xa4323251a2414231432121305320a3b8429692a3a3b243a2b352a132a2b1b351b251325194b0b4a0213053203210a3b8b351b05121505310) = box21995_14_gram18_run0 :=
  box21995_14_gram18_run0_eq

def box21995_14_gram18 : Tree 12 := .close 28 0xa4323251a2414231432121305320a3b8429692a3a3b243a2b352a132a2b1b351b251325194b0b4a0213053203210a3b8b351b05121505310
private theorem box21995_14_gram18_checked : box21995_14_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram18_run (by decide +kernel)

private def box21995_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram17_right.bind (run row21995Orientation.signs 32 0x926492a342a3a24343a24362a34263424231432194b0b4a094602130321063b9a3b8429692a39083a3b243a2a2b140b1b251423194b0b4a0b460b6402130b3103210a3b84296a1b598b392a38053a3b243a2a532a2b1a0b140b1b351b251b05194b0b4a0b46021505310))).map Grid.toRows)
private def box21995_14_gram19_run0 : Option (Grid 12) := box21995_14_gram19_run0Rows.map Grid.ofRows
private theorem box21995_14_gram19_run0_eq : (box21995_14_gram17_right.bind (run row21995Orientation.signs 32 0x926492a342a3a24343a24362a34263424231432194b0b4a094602130321063b9a3b8429692a39083a3b243a2a2b140b1b251423194b0b4a0b460b6402130b3103210a3b84296a1b598b392a38053a3b243a2a532a2b1a0b140b1b351b251b05194b0b4a0b46021505310)) = box21995_14_gram19_run0 := by decide +kernel

private def box21995_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram19_run0.bind (run row21995Orientation.signs 21 0x926492a342a3a24343a24362a34263424231432194b0b4a094602130321063b9a3b8429692a39083a3b2))).map Grid.toRows)
private def box21995_14_gram19_run32 : Option (Grid 12) := box21995_14_gram19_run32Rows.map Grid.ofRows
private theorem box21995_14_gram19_run32_eq : (box21995_14_gram19_run0.bind (run row21995Orientation.signs 21 0x926492a342a3a24343a24362a34263424231432194b0b4a094602130321063b9a3b8429692a39083a3b2)) = box21995_14_gram19_run32 := by decide +kernel

private theorem box21995_14_gram19_run : box21995_14_gram17_right.bind (run row21995Orientation.signs 53 0x926492a342a3a24343a24362a34263424231432194b0b4a094602130321063b9a3b8429692a39083a3b243a2a2b140b1b251423194b0b4a0b460b6402130b3103210a3b84296a1b598b392a38053a3b243a2a532a2b1a0b140b1b351b251b05194b0b4a0b46021505310) = box21995_14_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x926492a342a3a24343a24362a34263424231432194b0b4a094602130321063b9a3b8429692a39083a3b243a2a2b140b1b251423194b0b4a0b460b6402130b3103210a3b84296a1b598b392a38053a3b243a2a532a2b1a0b140b1b351b251b05194b0b4a0b46021505310 box21995_14_gram19_run0_eq (box21995_14_gram19_run32_eq)

def box21995_14_gram19 : Tree 12 := .close 53 0x926492a342a3a24343a24362a34263424231432194b0b4a094602130321063b9a3b8429692a39083a3b243a2a2b140b1b251423194b0b4a0b460b6402130b3103210a3b84296a1b598b392a38053a3b243a2a532a2b1a0b140b1b351b251b05194b0b4a0b46021505310
private theorem box21995_14_gram19_checked : box21995_14_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram19_run (by decide +kernel)

def box21995_14_gram17 : Tree 12 := .split 38 0x4296405154b1b4a0b460405154b194b0b4a0b460405154b1b4a0b46092a3a0514051a3b8a5b154b1b4a0b460a1b5a532a0514051b690b310a1b8a3b2a8b1a5b154b1a2b1b4a1b351b251b051 0 5 (171733176178350) box21995_14_gram18 box21995_14_gram19
private theorem box21995_14_gram17_checked : box21995_14_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram17_run box21995_14_gram17_left_eq box21995_14_gram17_right_eq box21995_14_gram18_checked box21995_14_gram19_checked

def box21995_14_gram15 : Tree 12 := .split 17 0x3210a1b5a3b2b352a532a2b121303210a3b2b352b251213032102130321021505310 1 11 (55810187914986) box21995_14_gram16 box21995_14_gram17
private theorem box21995_14_gram15_checked : box21995_14_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram15_run box21995_14_gram15_left_eq box21995_14_gram15_right_eq box21995_14_gram16_checked box21995_14_gram17_checked

private def box21995_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram14_right.bind (run row21995Orientation.signs 19 0x3210a1b5a3b2a532b25121303210a2b5b2a3a3b2a5b121303210a3b88053b351b25121505310))).map Grid.toRows)
private def box21995_14_gram20_run0 : Option (Grid 12) := box21995_14_gram20_run0Rows.map Grid.ofRows
private theorem box21995_14_gram20_run0_eq : (box21995_14_gram14_right.bind (run row21995Orientation.signs 19 0x3210a1b5a3b2a532b25121303210a2b5b2a3a3b2a5b121303210a3b88053b351b25121505310)) = box21995_14_gram20_run0 := by decide +kernel

private theorem box21995_14_gram20_run : box21995_14_gram14_right.bind (run row21995Orientation.signs 19 0x3210a1b5a3b2a532b25121303210a2b5b2a3a3b2a5b121303210a3b88053b351b25121505310) = box21995_14_gram20_run0 :=
  box21995_14_gram20_run0_eq

private def box21995_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram20_run0 0 0 1 11 (55810187914986) false).map Grid.toRows)
private def box21995_14_gram20_left : Option (Grid 12) := box21995_14_gram20_leftRows.map Grid.ofRows
private theorem box21995_14_gram20_left_eq : splitChild? row21995Orientation.signs box21995_14_gram20_run0 0 0 1 11 (55810187914986) false = box21995_14_gram20_left := by decide +kernel

private def box21995_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram20_run0 0 0 1 11 (55810187914986) true).map Grid.toRows)
private def box21995_14_gram20_right : Option (Grid 12) := box21995_14_gram20_rightRows.map Grid.ofRows
private theorem box21995_14_gram20_right_eq : splitChild? row21995Orientation.signs box21995_14_gram20_run0 0 0 1 11 (55810187914986) true = box21995_14_gram20_right := by decide +kernel

private def box21995_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram20_left.bind (run row21995Orientation.signs 32 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1b4a1a051b460b64081baa3b8a1b8a2b5a1b598b3a3b2a532a8b1a5b140b1b4a191b0b690b31081baa1b8a2b5a1b5b2a3a3b2a532a8b1a5b1a2b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram21_run0 : Option (Grid 12) := box21995_14_gram21_run0Rows.map Grid.ofRows
private theorem box21995_14_gram21_run0_eq : (box21995_14_gram20_left.bind (run row21995Orientation.signs 32 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1b4a1a051b460b64081baa3b8a1b8a2b5a1b598b3a3b2a532a8b1a5b140b1b4a191b0b690b31081baa1b8a2b5a1b5b2a3a3b2a532a8b1a5b1a2b1b351b251b051)) = box21995_14_gram21_run0 := by decide +kernel

private def box21995_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram21_run0.bind (run row21995Orientation.signs 32 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1))).map Grid.toRows)
private def box21995_14_gram21_run32 : Option (Grid 12) := box21995_14_gram21_run32Rows.map Grid.ofRows
private theorem box21995_14_gram21_run32_eq : (box21995_14_gram21_run0.bind (run row21995Orientation.signs 32 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1)) = box21995_14_gram21_run32 := by decide +kernel

private def box21995_14_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram21_run32.bind (run row21995Orientation.signs 5 0xa362a64161b0321063b9))).map Grid.toRows)
private def box21995_14_gram21_run64 : Option (Grid 12) := box21995_14_gram21_run64Rows.map Grid.ofRows
private theorem box21995_14_gram21_run64_eq : (box21995_14_gram21_run32.bind (run row21995Orientation.signs 5 0xa362a64161b0321063b9)) = box21995_14_gram21_run64 := by decide +kernel

private theorem box21995_14_gram21_run : box21995_14_gram20_left.bind (run row21995Orientation.signs 69 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1b4a1a051b460b64081baa3b8a1b8a2b5a1b598b3a3b2a532a8b1a5b140b1b4a191b0b690b31081baa1b8a2b5a1b5b2a3a3b2a532a8b1a5b1a2b1b351b251b051) = box21995_14_gram21_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1b4a1a051b460b64081baa3b8a1b8a2b5a1b598b3a3b2a532a8b1a5b140b1b4a191b0b690b31081baa1b8a2b5a1b5b2a3a3b2a532a8b1a5b1a2b1b351b251b051 box21995_14_gram21_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1 box21995_14_gram21_run32_eq (box21995_14_gram21_run64_eq))

def box21995_14_gram21 : Tree 12 := .close 69 0xa362a64161b0321063b9a3b8a1b8b39621b561a4a164b2a3b69363a2a632a8b161b0b690b640a6402130321081ba63b9a3b8a1b8a2b5a1b521b5b2a39083a532a8b198b1a5b1a0b140b1b4a1a051b460b64081baa3b8a1b8a2b5a1b598b3a3b2a532a8b1a5b140b1b4a191b0b690b31081baa1b8a2b5a1b5b2a3a3b2a532a8b1a5b1a2b1b351b251b051
private theorem box21995_14_gram21_checked : box21995_14_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram21_run (by decide +kernel)

private def box21995_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram20_right.bind (run row21995Orientation.signs 32 0x63b9a3b840b1b4a0b460b64040b1b4a0b46040b161b0b4a0b690b460908398b140b191b0b4a0b46040b1b4a098b3a0b140b1b4a0b690b310a1b8a8b1a0b140b1b4a1b051a051))).map Grid.toRows)
private def box21995_14_gram22_run0 : Option (Grid 12) := box21995_14_gram22_run0Rows.map Grid.ofRows
private theorem box21995_14_gram22_run0_eq : (box21995_14_gram20_right.bind (run row21995Orientation.signs 32 0x63b9a3b840b1b4a0b460b64040b1b4a0b46040b161b0b4a0b690b460908398b140b191b0b4a0b46040b1b4a098b3a0b140b1b4a0b690b310a1b8a8b1a0b140b1b4a1b051a051)) = box21995_14_gram22_run0 := by decide +kernel

private def box21995_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram22_run0.bind (run row21995Orientation.signs 3 0x63b9a3b840b1))).map Grid.toRows)
private def box21995_14_gram22_run32 : Option (Grid 12) := box21995_14_gram22_run32Rows.map Grid.ofRows
private theorem box21995_14_gram22_run32_eq : (box21995_14_gram22_run0.bind (run row21995Orientation.signs 3 0x63b9a3b840b1)) = box21995_14_gram22_run32 := by decide +kernel

private theorem box21995_14_gram22_run : box21995_14_gram20_right.bind (run row21995Orientation.signs 35 0x63b9a3b840b1b4a0b460b64040b1b4a0b46040b161b0b4a0b690b460908398b140b191b0b4a0b46040b1b4a098b3a0b140b1b4a0b690b310a1b8a8b1a0b140b1b4a1b051a051) = box21995_14_gram22_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0x63b9a3b840b1b4a0b460b64040b1b4a0b46040b161b0b4a0b690b460908398b140b191b0b4a0b46040b1b4a098b3a0b140b1b4a0b690b310a1b8a8b1a0b140b1b4a1b051a051 box21995_14_gram22_run0_eq (box21995_14_gram22_run32_eq)

private def box21995_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram22_run32 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram22_left : Option (Grid 12) := box21995_14_gram22_leftRows.map Grid.ofRows
private theorem box21995_14_gram22_left_eq : splitChild? row21995Orientation.signs box21995_14_gram22_run32 0 0 0 5 (182474960625252) false = box21995_14_gram22_left := by decide +kernel

private def box21995_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram22_run32 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram22_right : Option (Grid 12) := box21995_14_gram22_rightRows.map Grid.ofRows
private theorem box21995_14_gram22_right_eq : splitChild? row21995Orientation.signs box21995_14_gram22_run32 0 0 0 5 (182474960625252) true = box21995_14_gram22_right := by decide +kernel

private def box21995_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram22_left.bind (run row21995Orientation.signs 28 0xa62161a4a164a263a632a2b161b0b690a640321063b9a3b8a16490838053a632a2b1a0b140b1b351b251b051b4a0b46032502150b6405310))).map Grid.toRows)
private def box21995_14_gram23_run0 : Option (Grid 12) := box21995_14_gram23_run0Rows.map Grid.ofRows
private theorem box21995_14_gram23_run0_eq : (box21995_14_gram22_left.bind (run row21995Orientation.signs 28 0xa62161a4a164a263a632a2b161b0b690a640321063b9a3b8a16490838053a632a2b1a0b140b1b351b251b051b4a0b46032502150b6405310)) = box21995_14_gram23_run0 := by decide +kernel

private theorem box21995_14_gram23_run : box21995_14_gram22_left.bind (run row21995Orientation.signs 28 0xa62161a4a164a263a632a2b161b0b690a640321063b9a3b8a16490838053a632a2b1a0b140b1b351b251b051b4a0b46032502150b6405310) = box21995_14_gram23_run0 :=
  box21995_14_gram23_run0_eq

def box21995_14_gram23 : Tree 12 := .close 28 0xa62161a4a164a263a632a2b161b0b690a640321063b9a3b8a16490838053a632a2b1a0b140b1b351b251b051b4a0b46032502150b6405310
private theorem box21995_14_gram23_checked : box21995_14_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram23_run (by decide +kernel)

private def box21995_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram22_right.bind (run row21995Orientation.signs 20 0x632161b063b961a4b69363a2a632a2b1b640a640321063b9a3b840b1b351b251b0512150b6405310))).map Grid.toRows)
private def box21995_14_gram24_run0 : Option (Grid 12) := box21995_14_gram24_run0Rows.map Grid.ofRows
private theorem box21995_14_gram24_run0_eq : (box21995_14_gram22_right.bind (run row21995Orientation.signs 20 0x632161b063b961a4b69363a2a632a2b1b640a640321063b9a3b840b1b351b251b0512150b6405310)) = box21995_14_gram24_run0 := by decide +kernel

private theorem box21995_14_gram24_run : box21995_14_gram22_right.bind (run row21995Orientation.signs 20 0x632161b063b961a4b69363a2a632a2b1b640a640321063b9a3b840b1b351b251b0512150b6405310) = box21995_14_gram24_run0 :=
  box21995_14_gram24_run0_eq

def box21995_14_gram24 : Tree 12 := .close 20 0x632161b063b961a4b69363a2a632a2b1b640a640321063b9a3b840b1b351b251b0512150b6405310
private theorem box21995_14_gram24_checked : box21995_14_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram24_run (by decide +kernel)

def box21995_14_gram22 : Tree 12 := .split 35 0x63b9a3b840b1b4a0b460b64040b1b4a0b46040b161b0b4a0b690b460908398b140b191b0b4a0b46040b1b4a098b3a0b140b1b4a0b690b310a1b8a8b1a0b140b1b4a1b051a051 0 5 (182474960625252) box21995_14_gram23 box21995_14_gram24
private theorem box21995_14_gram22_checked : box21995_14_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram22_run box21995_14_gram22_left_eq box21995_14_gram22_right_eq box21995_14_gram23_checked box21995_14_gram24_checked

def box21995_14_gram20 : Tree 12 := .split 19 0x3210a1b5a3b2a532b25121303210a2b5b2a3a3b2a5b121303210a3b88053b351b25121505310 1 11 (55810187914986) box21995_14_gram21 box21995_14_gram22
private theorem box21995_14_gram20_checked : box21995_14_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram20_run box21995_14_gram20_left_eq box21995_14_gram20_right_eq box21995_14_gram21_checked box21995_14_gram22_checked

def box21995_14_gram14 : Tree 12 := .split 4 0xb310a1b8a8b2b251 0 5 (177104068401801) box21995_14_gram15 box21995_14_gram20
theorem box21995_14_gram14_checked : box21995_14_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram14_run box21995_14_gram14_left_eq box21995_14_gram14_right_eq box21995_14_gram15_checked box21995_14_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
