module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram13_left.bind (run row21995Orientation.signs 13 0xa1b8a8b1a1b5a532a2b1b460b310a1b8a8b2a3b2b251b051b310))).map Grid.toRows)
private def box21995_13_gram14_run0 : Option (Grid 12) := box21995_13_gram14_run0Rows.map Grid.ofRows
private theorem box21995_13_gram14_run0_eq : (box21995_13_gram13_left.bind (run row21995Orientation.signs 13 0xa1b8a8b1a1b5a532a2b1b460b310a1b8a8b2a3b2b251b051b310)) = box21995_13_gram14_run0 := by decide +kernel

private theorem box21995_13_gram14_run : box21995_13_gram13_left.bind (run row21995Orientation.signs 13 0xa1b8a8b1a1b5a532a2b1b460b310a1b8a8b2a3b2b251b051b310) = box21995_13_gram14_run0 :=
  box21995_13_gram14_run0_eq

private def box21995_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram14_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
private def box21995_13_gram14_left : Option (Grid 12) := box21995_13_gram14_leftRows.map Grid.ofRows
private theorem box21995_13_gram14_left_eq : splitChild? row21995Orientation.signs box21995_13_gram14_run0 0 0 0 5 (176737634209115) false = box21995_13_gram14_left := by decide +kernel

private def box21995_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram14_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
private def box21995_13_gram14_right : Option (Grid 12) := box21995_13_gram14_rightRows.map Grid.ofRows
private theorem box21995_13_gram14_right_eq : splitChild? row21995Orientation.signs box21995_13_gram14_run0 0 0 0 5 (176737634209115) true = box21995_13_gram14_right := by decide +kernel

private def box21995_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram14_left.bind (run row21995Orientation.signs 32 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251a0514051a8b1a5b154b1b4a021303210a1b5a3b2a0b2a532a2b1b251a05140515421b69021303210a1b5a3b2a532a5b154b1a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram15_run0 : Option (Grid 12) := box21995_13_gram15_run0Rows.map Grid.ofRows
private theorem box21995_13_gram15_run0_eq : (box21995_13_gram14_left.bind (run row21995Orientation.signs 32 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251a0514051a8b1a5b154b1b4a021303210a1b5a3b2a0b2a532a2b1b251a05140515421b69021303210a1b5a3b2a532a5b154b1a2b1b351b251b051325021505310)) = box21995_13_gram15_run0 := by decide +kernel

private def box21995_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram15_run0.bind (run row21995Orientation.signs 32 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251))).map Grid.toRows)
private def box21995_13_gram15_run32 : Option (Grid 12) := box21995_13_gram15_run32Rows.map Grid.ofRows
private theorem box21995_13_gram15_run32_eq : (box21995_13_gram15_run0.bind (run row21995Orientation.signs 32 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251)) = box21995_13_gram15_run32 := by decide +kernel

private def box21995_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram15_run32.bind (run row21995Orientation.signs 28 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b4909460))).map Grid.toRows)
private def box21995_13_gram15_run64 : Option (Grid 12) := box21995_13_gram15_run64Rows.map Grid.ofRows
private theorem box21995_13_gram15_run64_eq : (box21995_13_gram15_run32.bind (run row21995Orientation.signs 28 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b4909460)) = box21995_13_gram15_run64 := by decide +kernel

private theorem box21995_13_gram15_run : box21995_13_gram14_left.bind (run row21995Orientation.signs 92 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251a0514051a8b1a5b154b1b4a021303210a1b5a3b2a0b2a532a2b1b251a05140515421b69021303210a1b5a3b2a532a5b154b1a2b1b351b251b051325021505310) = box21995_13_gram15_run64 :=
  run_from_eq row21995Orientation.signs 32 60 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251a0514051a8b1a5b154b1b4a021303210a1b5a3b2a0b2a532a2b1b251a05140515421b69021303210a1b5a3b2a532a5b154b1a2b1b351b251b051325021505310 box21995_13_gram15_run0_eq (run_from_eq row21995Orientation.signs 32 28 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251 box21995_13_gram15_run32_eq (box21995_13_gram15_run64_eq))

private def box21995_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram15_run64 0 0 1 11 (55034758213271) false).map Grid.toRows)
private def box21995_13_gram15_left : Option (Grid 12) := box21995_13_gram15_leftRows.map Grid.ofRows
private theorem box21995_13_gram15_left_eq : splitChild? row21995Orientation.signs box21995_13_gram15_run64 0 0 1 11 (55034758213271) false = box21995_13_gram15_left := by decide +kernel

private def box21995_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram15_run64 0 0 1 11 (55034758213271) true).map Grid.toRows)
private def box21995_13_gram15_right : Option (Grid 12) := box21995_13_gram15_rightRows.map Grid.ofRows
private theorem box21995_13_gram15_right_eq : splitChild? row21995Orientation.signs box21995_13_gram15_run64 0 0 1 11 (55034758213271) true = box21995_13_gram15_right := by decide +kernel

private def box21995_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram15_left.bind (run row21995Orientation.signs 32 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1b4a1a051423194b0b4a0b4909460b310b21081baa3b8a1b8a1b5a3b243a2b352a532a8b1a5b1a2b142b1a0b140b1b4a1b351b251b051423194b0b4a0b4909460))).map Grid.toRows)
private def box21995_13_gram16_run0 : Option (Grid 12) := box21995_13_gram16_run0Rows.map Grid.ofRows
private theorem box21995_13_gram16_run0_eq : (box21995_13_gram15_left.bind (run row21995Orientation.signs 32 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1b4a1a051423194b0b4a0b4909460b310b21081baa3b8a1b8a1b5a3b243a2b352a532a8b1a5b1a2b142b1a0b140b1b4a1b351b251b051423194b0b4a0b4909460)) = box21995_13_gram16_run0 := by decide +kernel

private def box21995_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram16_run0.bind (run row21995Orientation.signs 32 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1))).map Grid.toRows)
private def box21995_13_gram16_run32 : Option (Grid 12) := box21995_13_gram16_run32Rows.map Grid.ofRows
private theorem box21995_13_gram16_run32_eq : (box21995_13_gram16_run0.bind (run row21995Orientation.signs 32 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1)) = box21995_13_gram16_run32 := by decide +kernel

private def box21995_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram16_run32.bind (run row21995Orientation.signs 4 0xa632a241a64063b9))).map Grid.toRows)
private def box21995_13_gram16_run64 : Option (Grid 12) := box21995_13_gram16_run64Rows.map Grid.ofRows
private theorem box21995_13_gram16_run64_eq : (box21995_13_gram16_run32.bind (run row21995Orientation.signs 4 0xa632a241a64063b9)) = box21995_13_gram16_run64 := by decide +kernel

private theorem box21995_13_gram16_run : box21995_13_gram15_left.bind (run row21995Orientation.signs 68 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1b4a1a051423194b0b4a0b4909460b310b21081baa3b8a1b8a1b5a3b243a2b352a532a8b1a5b1a2b142b1a0b140b1b4a1b351b251b051423194b0b4a0b4909460) = box21995_13_gram16_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1b4a1a051423194b0b4a0b4909460b310b21081baa3b8a1b8a1b5a3b243a2b352a532a8b1a5b1a2b142b1a0b140b1b4a1b351b251b051423194b0b4a0b4909460 box21995_13_gram16_run0_eq (run_from_eq row21995Orientation.signs 32 4 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1 box21995_13_gram16_run32_eq (box21995_13_gram16_run64_eq))

def box21995_13_gram16 : Tree 12 := .close 68 0xa632a241a64063b9a3b8a1b8429692a3a342a8b140b1b4a1a0514231432194b0b4a0b4909460b64081baa3b8a1b84296a2b5a1b5b2a392a3a3b243a2a532a8b1a5b1a2b142b140b1b4a1a051423194b0b4a0b4909460b310b21081baa3b8a1b8a1b5a3b243a2b352a532a8b1a5b1a2b142b1a0b140b1b4a1b351b251b051423194b0b4a0b4909460
private theorem box21995_13_gram16_checked : box21995_13_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram16_run (by decide +kernel)

private def box21995_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram15_right.bind (run row21995Orientation.signs 32 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a53254b140b1a05194b0b4a0b460a1b592a3a3b2a532a5b1a0b1a051405191b061b0b690b3104310b210a3b8a1b8a8b1a5b154b1a2b1b351b251b051b4a0b4909460))).map Grid.toRows)
private def box21995_13_gram17_run0 : Option (Grid 12) := box21995_13_gram17_run0Rows.map Grid.ofRows
private theorem box21995_13_gram17_run0_eq : (box21995_13_gram15_right.bind (run row21995Orientation.signs 32 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a53254b140b1a05194b0b4a0b460a1b592a3a3b2a532a5b1a0b1a051405191b061b0b690b3104310b210a3b8a1b8a8b1a5b154b1a2b1b351b251b051b4a0b4909460)) = box21995_13_gram17_run0 := by decide +kernel

private def box21995_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram17_run0.bind (run row21995Orientation.signs 32 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a532))).map Grid.toRows)
private def box21995_13_gram17_run32 : Option (Grid 12) := box21995_13_gram17_run32Rows.map Grid.ofRows
private theorem box21995_13_gram17_run32_eq : (box21995_13_gram17_run0.bind (run row21995Orientation.signs 32 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a532)) = box21995_13_gram17_run32 := by decide +kernel

private def box21995_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram17_run32.bind (run row21995Orientation.signs 26 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b84296))).map Grid.toRows)
private def box21995_13_gram17_run64 : Option (Grid 12) := box21995_13_gram17_run64Rows.map Grid.ofRows
private theorem box21995_13_gram17_run64_eq : (box21995_13_gram17_run32.bind (run row21995Orientation.signs 26 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b84296)) = box21995_13_gram17_run64 := by decide +kernel

private theorem box21995_13_gram17_run : box21995_13_gram15_right.bind (run row21995Orientation.signs 90 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a53254b140b1a05194b0b4a0b460a1b592a3a3b2a532a5b1a0b1a051405191b061b0b690b3104310b210a3b8a1b8a8b1a5b154b1a2b1b351b251b051b4a0b4909460) = box21995_13_gram17_run64 :=
  run_from_eq row21995Orientation.signs 32 58 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a53254b140b1a05194b0b4a0b460a1b592a3a3b2a532a5b1a0b1a051405191b061b0b690b3104310b210a3b8a1b8a8b1a5b154b1a2b1b351b251b051b4a0b4909460 box21995_13_gram17_run0_eq (run_from_eq row21995Orientation.signs 32 26 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a532 box21995_13_gram17_run32_eq (box21995_13_gram17_run64_eq))

def box21995_13_gram17 : Tree 12 := .close 90 0x632161b0b6902130321063b9219661a4926492a3a2439143904343a24362a342a632a2b14231432194b09460b64063b9a1b8429681b492a363a243a2a342b48143514051423194b0b4a0b460b640a64084baa3b8429692a343a2a8b184b154b1a2b1405194b0b4a0b46084baa3b84296a1b5a53254b140b1a05194b0b4a0b460a1b592a3a3b2a532a5b1a0b1a051405191b061b0b690b3104310b210a3b8a1b8a8b1a5b154b1a2b1b351b251b051b4a0b4909460
private theorem box21995_13_gram17_checked : box21995_13_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram17_run (by decide +kernel)

def box21995_13_gram15 : Tree 12 := .split 92 0xa0514051a1b543a2a53254b142b194b0b4a0b49094603210a3b8a3b2b352a2b1b251a05140512130b2103210a5b154b194b0b4a0b490946021303210a051405121303210a1b5a532a5b154b1a2b194b0b4a0b49094602130b251a051405194b03210a1b5a3b2a53254b1a2b1b4a0b4602130b2103210b251a0514051a8b1a5b154b1b4a021303210a1b5a3b2a0b2a532a2b1b251a05140515421b69021303210a1b5a3b2a532a5b154b1a2b1b351b251b051325021505310 1 11 (55034758213271) box21995_13_gram16 box21995_13_gram17
private theorem box21995_13_gram15_checked : box21995_13_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram15_run box21995_13_gram15_left_eq box21995_13_gram15_right_eq box21995_13_gram16_checked box21995_13_gram17_checked

private def box21995_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram14_right.bind (run row21995Orientation.signs 25 0xa3b83210a1b5b2a3a532a8b12130a3b8a2b5a1b5a532a8b1a5b13210a1b5a53221303210a3b2a2b1b351b251a05121505310))).map Grid.toRows)
private def box21995_13_gram18_run0 : Option (Grid 12) := box21995_13_gram18_run0Rows.map Grid.ofRows
private theorem box21995_13_gram18_run0_eq : (box21995_13_gram14_right.bind (run row21995Orientation.signs 25 0xa3b83210a1b5b2a3a532a8b12130a3b8a2b5a1b5a532a8b1a5b13210a1b5a53221303210a3b2a2b1b351b251a05121505310)) = box21995_13_gram18_run0 := by decide +kernel

private theorem box21995_13_gram18_run : box21995_13_gram14_right.bind (run row21995Orientation.signs 25 0xa3b83210a1b5b2a3a532a8b12130a3b8a2b5a1b5a532a8b1a5b13210a1b5a53221303210a3b2a2b1b351b251a05121505310) = box21995_13_gram18_run0 :=
  box21995_13_gram18_run0_eq

private def box21995_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram18_run0 0 0 1 11 (55034758213271) false).map Grid.toRows)
private def box21995_13_gram18_left : Option (Grid 12) := box21995_13_gram18_leftRows.map Grid.ofRows
private theorem box21995_13_gram18_left_eq : splitChild? row21995Orientation.signs box21995_13_gram18_run0 0 0 1 11 (55034758213271) false = box21995_13_gram18_left := by decide +kernel

private def box21995_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram18_run0 0 0 1 11 (55034758213271) true).map Grid.toRows)
private def box21995_13_gram18_right : Option (Grid 12) := box21995_13_gram18_rightRows.map Grid.ofRows
private theorem box21995_13_gram18_right_eq : splitChild? row21995Orientation.signs box21995_13_gram18_run0 0 0 1 11 (55034758213271) true = box21995_13_gram18_right := by decide +kernel

private def box21995_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram18_left.bind (run row21995Orientation.signs 32 0xa064a06363a2a63240b1b481b4909460a64084ba63b9a3b8a2b5a8b1a5b184b140b194b0b4a0b460b64084ba81baa1b5a532a8b1a0b140b1b4a1b690b4909460b310a1b8a1b5a3b2a532a2b140b1b4a1b351b251b051))).map Grid.toRows)
private def box21995_13_gram19_run0 : Option (Grid 12) := box21995_13_gram19_run0Rows.map Grid.ofRows
private theorem box21995_13_gram19_run0_eq : (box21995_13_gram18_left.bind (run row21995Orientation.signs 32 0xa064a06363a2a63240b1b481b4909460a64084ba63b9a3b8a2b5a8b1a5b184b140b194b0b4a0b460b64084ba81baa1b5a532a8b1a0b140b1b4a1b690b4909460b310a1b8a1b5a3b2a532a2b140b1b4a1b351b251b051)) = box21995_13_gram19_run0 := by decide +kernel

private def box21995_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram19_run0.bind (run row21995Orientation.signs 11 0xa064a06363a2a63240b1b481b4909460a64084ba63b9))).map Grid.toRows)
private def box21995_13_gram19_run32 : Option (Grid 12) := box21995_13_gram19_run32Rows.map Grid.ofRows
private theorem box21995_13_gram19_run32_eq : (box21995_13_gram19_run0.bind (run row21995Orientation.signs 11 0xa064a06363a2a63240b1b481b4909460a64084ba63b9)) = box21995_13_gram19_run32 := by decide +kernel

private theorem box21995_13_gram19_run : box21995_13_gram18_left.bind (run row21995Orientation.signs 43 0xa064a06363a2a63240b1b481b4909460a64084ba63b9a3b8a2b5a8b1a5b184b140b194b0b4a0b460b64084ba81baa1b5a532a8b1a0b140b1b4a1b690b4909460b310a1b8a1b5a3b2a532a2b140b1b4a1b351b251b051) = box21995_13_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa064a06363a2a63240b1b481b4909460a64084ba63b9a3b8a2b5a8b1a5b184b140b194b0b4a0b460b64084ba81baa1b5a532a8b1a0b140b1b4a1b690b4909460b310a1b8a1b5a3b2a532a2b140b1b4a1b351b251b051 box21995_13_gram19_run0_eq (box21995_13_gram19_run32_eq)

def box21995_13_gram19 : Tree 12 := .close 43 0xa064a06363a2a63240b1b481b4909460a64084ba63b9a3b8a2b5a8b1a5b184b140b194b0b4a0b460b64084ba81baa1b5a532a8b1a0b140b1b4a1b690b4909460b310a1b8a1b5a3b2a532a2b140b1b4a1b351b251b051
private theorem box21995_13_gram19_checked : box21995_13_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram19_run (by decide +kernel)

private def box21995_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram18_right.bind (run row21995Orientation.signs 29 0x3160631063b961a4a632b64063b9a3b8a8b140b1b4a0b460b64040b1b4a0b460a0b140b161b0b4a0b690b4909460b310a1b8a0b140b1b4a1b051))).map Grid.toRows)
private def box21995_13_gram20_run0 : Option (Grid 12) := box21995_13_gram20_run0Rows.map Grid.ofRows
private theorem box21995_13_gram20_run0_eq : (box21995_13_gram18_right.bind (run row21995Orientation.signs 29 0x3160631063b961a4a632b64063b9a3b8a8b140b1b4a0b460b64040b1b4a0b460a0b140b161b0b4a0b690b4909460b310a1b8a0b140b1b4a1b051)) = box21995_13_gram20_run0 := by decide +kernel

private theorem box21995_13_gram20_run : box21995_13_gram18_right.bind (run row21995Orientation.signs 29 0x3160631063b961a4a632b64063b9a3b8a8b140b1b4a0b460b64040b1b4a0b460a0b140b161b0b4a0b690b4909460b310a1b8a0b140b1b4a1b051) = box21995_13_gram20_run0 :=
  box21995_13_gram20_run0_eq

def box21995_13_gram20 : Tree 12 := .close 29 0x3160631063b961a4a632b64063b9a3b8a8b140b1b4a0b460b64040b1b4a0b460a0b140b161b0b4a0b690b4909460b310a1b8a0b140b1b4a1b051
private theorem box21995_13_gram20_checked : box21995_13_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram20_run (by decide +kernel)

def box21995_13_gram18 : Tree 12 := .split 25 0xa3b83210a1b5b2a3a532a8b12130a3b8a2b5a1b5a532a8b1a5b13210a1b5a53221303210a3b2a2b1b351b251a05121505310 1 11 (55034758213271) box21995_13_gram19 box21995_13_gram20
private theorem box21995_13_gram18_checked : box21995_13_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram18_run box21995_13_gram18_left_eq box21995_13_gram18_right_eq box21995_13_gram19_checked box21995_13_gram20_checked

def box21995_13_gram14 : Tree 12 := .split 13 0xa1b8a8b1a1b5a532a2b1b460b310a1b8a8b2a3b2b251b051b310 0 5 (176737634209115) box21995_13_gram15 box21995_13_gram18
theorem box21995_13_gram14_checked : box21995_13_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram14_run box21995_13_gram14_left_eq box21995_13_gram14_right_eq box21995_13_gram15_checked box21995_13_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
