module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14461 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14461_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14461Pattern row14461Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box14461_8_start : Option (Grid 12) := box14461_8_startRows.map Grid.ofRows
private theorem box14461_8_start_eq : (some (angleStart row14461Pattern row14461Cuts (209329421742506, 209698857649439))) = box14461_8_start := by decide +kernel

private def box14461_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_start.bind (run row14461Orientation.signs 31 0x6130213060b9b097b6a44081b041849054a8a5b76497b387b187ba74768374836032408184903260431075b8b897b697b8936032748143814081a0717230))).map Grid.toRows)
private def box14461_8_gram0_run0 : Option (Grid 12) := box14461_8_gram0_run0Rows.map Grid.ofRows
private theorem box14461_8_gram0_run0_eq : (box14461_8_start.bind (run row14461Orientation.signs 31 0x6130213060b9b097b6a44081b041849054a8a5b76497b387b187ba74768374836032408184903260431075b8b897b697b8936032748143814081a0717230)) = box14461_8_gram0_run0 := by decide +kernel

private theorem box14461_8_gram0_run : box14461_8_start.bind (run row14461Orientation.signs 31 0x6130213060b9b097b6a44081b041849054a8a5b76497b387b187ba74768374836032408184903260431075b8b897b697b8936032748143814081a0717230) = box14461_8_gram0_run0 :=
  box14461_8_gram0_run0_eq

private def box14461_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_8_gram0_run0 0 0 2 4 (-20494873107293) false).map Grid.toRows)
private def box14461_8_gram0_left : Option (Grid 12) := box14461_8_gram0_leftRows.map Grid.ofRows
private theorem box14461_8_gram0_left_eq : splitChild? row14461Orientation.signs box14461_8_gram0_run0 0 0 2 4 (-20494873107293) false = box14461_8_gram0_left := by decide +kernel

private def box14461_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_8_gram0_run0 0 0 2 4 (-20494873107293) true).map Grid.toRows)
private def box14461_8_gram0_right : Option (Grid 12) := box14461_8_gram0_rightRows.map Grid.ofRows
private theorem box14461_8_gram0_right_eq : splitChild? row14461Orientation.signs box14461_8_gram0_run0 0 0 2 4 (-20494873107293) true = box14461_8_gram0_right := by decide +kernel

private def box14461_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram0_left.bind (run row14461Orientation.signs 32 0xb8978697b043804376a14081849061802140431072b960b98697b097b6a4603276a1408132b08490b9406497b097b387b2856194a1847483b04380438490b9404310a8b7b897b38740818490804340818490b9404310b897b097ba747483b043804340818490b940431080434081849043108254b0438043408184904310))).map Grid.toRows)
private def box14461_8_gram1_run0 : Option (Grid 12) := box14461_8_gram1_run0Rows.map Grid.ofRows
private theorem box14461_8_gram1_run0_eq : (box14461_8_gram0_left.bind (run row14461Orientation.signs 32 0xb8978697b043804376a14081849061802140431072b960b98697b097b6a4603276a1408132b08490b9406497b097b387b2856194a1847483b04380438490b9404310a8b7b897b38740818490804340818490b9404310b897b097ba747483b043804340818490b940431080434081849043108254b0438043408184904310)) = box14461_8_gram1_run0 := by decide +kernel

private def box14461_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram1_run0.bind (run row14461Orientation.signs 31 0xb8978697b043804376a14081849061802140431072b960b98697b097b6a4603276a1408132b08490b9406497b097b387b2856194a1847483b04380438490))).map Grid.toRows)
private def box14461_8_gram1_run32 : Option (Grid 12) := box14461_8_gram1_run32Rows.map Grid.ofRows
private theorem box14461_8_gram1_run32_eq : (box14461_8_gram1_run0.bind (run row14461Orientation.signs 31 0xb8978697b043804376a14081849061802140431072b960b98697b097b6a4603276a1408132b08490b9406497b097b387b2856194a1847483b04380438490)) = box14461_8_gram1_run32 := by decide +kernel

private theorem box14461_8_gram1_run : box14461_8_gram0_left.bind (run row14461Orientation.signs 63 0xb8978697b043804376a14081849061802140431072b960b98697b097b6a4603276a1408132b08490b9406497b097b387b2856194a1847483b04380438490b9404310a8b7b897b38740818490804340818490b9404310b897b097ba747483b043804340818490b940431080434081849043108254b0438043408184904310) = box14461_8_gram1_run32 :=
  run_from_eq row14461Orientation.signs 32 31 0xb8978697b043804376a14081849061802140431072b960b98697b097b6a4603276a1408132b08490b9406497b097b387b2856194a1847483b04380438490b9404310a8b7b897b38740818490804340818490b9404310b897b097ba747483b043804340818490b940431080434081849043108254b0438043408184904310 box14461_8_gram1_run0_eq (box14461_8_gram1_run32_eq)

private def box14461_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_8_gram1_run32 0 0 1 6 (-33015476230609) false).map Grid.toRows)
private def box14461_8_gram1_left : Option (Grid 12) := box14461_8_gram1_leftRows.map Grid.ofRows
private theorem box14461_8_gram1_left_eq : splitChild? row14461Orientation.signs box14461_8_gram1_run32 0 0 1 6 (-33015476230609) false = box14461_8_gram1_left := by decide +kernel

private def box14461_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_8_gram1_run32 0 0 1 6 (-33015476230609) true).map Grid.toRows)
private def box14461_8_gram1_right : Option (Grid 12) := box14461_8_gram1_rightRows.map Grid.ofRows
private theorem box14461_8_gram1_right_eq : splitChild? row14461Orientation.signs box14461_8_gram1_run32 0 0 1 6 (-33015476230609) true = box14461_8_gram1_right := by decide +kernel

private def box14461_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram1_left.bind (run row14461Orientation.signs 32 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490b9404310a8b7b8976197b097b043804376a140818490b9404310b387619492b3b043804386a164814081849021404310b897b097b387804340818490b9404310))).map Grid.toRows)
private def box14461_8_gram2_run0 : Option (Grid 12) := box14461_8_gram2_run0Rows.map Grid.ofRows
private theorem box14461_8_gram2_run0_eq : (box14461_8_gram1_left.bind (run row14461Orientation.signs 32 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490b9404310a8b7b8976197b097b043804376a140818490b9404310b387619492b3b043804386a164814081849021404310b897b097b387804340818490b9404310)) = box14461_8_gram2_run0 := by decide +kernel

private def box14461_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram2_run0.bind (run row14461Orientation.signs 32 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490))).map Grid.toRows)
private def box14461_8_gram2_run32 : Option (Grid 12) := box14461_8_gram2_run32Rows.map Grid.ofRows
private theorem box14461_8_gram2_run32_eq : (box14461_8_gram2_run0.bind (run row14461Orientation.signs 32 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490)) = box14461_8_gram2_run32 := by decide +kernel

private def box14461_8_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram2_run32.bind (run row14461Orientation.signs 11 0x6397619776a1648186976197b6a476a1619776a1b897))).map Grid.toRows)
private def box14461_8_gram2_run64 : Option (Grid 12) := box14461_8_gram2_run64Rows.map Grid.ofRows
private theorem box14461_8_gram2_run64_eq : (box14461_8_gram2_run32.bind (run row14461Orientation.signs 11 0x6397619776a1648186976197b6a476a1619776a1b897)) = box14461_8_gram2_run64 := by decide +kernel

private theorem box14461_8_gram2_run : box14461_8_gram1_left.bind (run row14461Orientation.signs 75 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490b9404310a8b7b8976197b097b043804376a140818490b9404310b387619492b3b043804386a164814081849021404310b897b097b387804340818490b9404310) = box14461_8_gram2_run64 :=
  run_from_eq row14461Orientation.signs 32 43 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490b9404310a8b7b8976197b097b043804376a140818490b9404310b387619492b3b043804386a164814081849021404310b897b097b387804340818490b9404310 box14461_8_gram2_run0_eq (run_from_eq row14461Orientation.signs 32 11 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490 box14461_8_gram2_run32_eq (box14461_8_gram2_run64_eq))

private def box14461_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_8_gram2_run64 0 0 2 10 (-130448995273619) false).map Grid.toRows)
private def box14461_8_gram2_left : Option (Grid 12) := box14461_8_gram2_leftRows.map Grid.ofRows
private theorem box14461_8_gram2_left_eq : splitChild? row14461Orientation.signs box14461_8_gram2_run64 0 0 2 10 (-130448995273619) false = box14461_8_gram2_left := by decide +kernel

private def box14461_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_8_gram2_run64 0 0 2 10 (-130448995273619) true).map Grid.toRows)
private def box14461_8_gram2_right : Option (Grid 12) := box14461_8_gram2_rightRows.map Grid.ofRows
private theorem box14461_8_gram2_right_eq : splitChild? row14461Orientation.signs box14461_8_gram2_run64 0 0 2 10 (-130448995273619) true = box14461_8_gram2_right := by decide +kernel

private def box14461_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram2_left.bind (run row14461Orientation.signs 32 0x329892b782b7b89792b682b5b285b6a464b3829372939273b263726363b243b24392b932b63276a1b9409240321063b972b992b621a6a2964296b285b6a46194a18481937193b042b632643291326132924082402130321092a621a6a2964296b2859240824021303210429692402130321092a642a621a6))).map Grid.toRows)
private def box14461_8_gram3_run0 : Option (Grid 12) := box14461_8_gram3_run0Rows.map Grid.ofRows
private theorem box14461_8_gram3_run0_eq : (box14461_8_gram2_left.bind (run row14461Orientation.signs 32 0x329892b782b7b89792b682b5b285b6a464b3829372939273b263726363b243b24392b932b63276a1b9409240321063b972b992b621a6a2964296b285b6a46194a18481937193b042b632643291326132924082402130321092a621a6a2964296b2859240824021303210429692402130321092a642a621a6)) = box14461_8_gram3_run0 := by decide +kernel

private def box14461_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram3_run0.bind (run row14461Orientation.signs 28 0x329892b782b7b89792b682b5b285b6a464b3829372939273b263726363b243b24392b932b63276a1b9409240321063b972b992b621a6a296))).map Grid.toRows)
private def box14461_8_gram3_run32 : Option (Grid 12) := box14461_8_gram3_run32Rows.map Grid.ofRows
private theorem box14461_8_gram3_run32_eq : (box14461_8_gram3_run0.bind (run row14461Orientation.signs 28 0x329892b782b7b89792b682b5b285b6a464b3829372939273b263726363b243b24392b932b63276a1b9409240321063b972b992b621a6a296)) = box14461_8_gram3_run32 := by decide +kernel

private theorem box14461_8_gram3_run : box14461_8_gram2_left.bind (run row14461Orientation.signs 60 0x329892b782b7b89792b682b5b285b6a464b3829372939273b263726363b243b24392b932b63276a1b9409240321063b972b992b621a6a2964296b285b6a46194a18481937193b042b632643291326132924082402130321092a621a6a2964296b2859240824021303210429692402130321092a642a621a6) = box14461_8_gram3_run32 :=
  run_from_eq row14461Orientation.signs 32 28 0x329892b782b7b89792b682b5b285b6a464b3829372939273b263726363b243b24392b932b63276a1b9409240321063b972b992b621a6a2964296b285b6a46194a18481937193b042b632643291326132924082402130321092a621a6a2964296b2859240824021303210429692402130321092a642a621a6 box14461_8_gram3_run0_eq (box14461_8_gram3_run32_eq)

def box14461_8_gram3 : Tree 12 := .close 60 0x329892b782b7b89792b682b5b285b6a464b3829372939273b263726363b243b24392b932b63276a1b9409240321063b972b992b621a6a2964296b285b6a46194a18481937193b042b632643291326132924082402130321092a621a6a2964296b2859240824021303210429692402130321092a642a621a6
private theorem box14461_8_gram3_checked : box14461_8_gram3.checkToFrom row14461Orientation.signs (fun _ => false) box14461_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box14461_8_gram3_run (by decide +kernel)

private def box14461_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram2_right.bind (run row14461Orientation.signs 25 0x42ba42a6b285a2b4b2a4ba4282a12130a8b742a6b28582a4a2b38273a372ba42324072b992b642a6b285a26382a172a1a320))).map Grid.toRows)
private def box14461_8_gram4_run0 : Option (Grid 12) := box14461_8_gram4_run0Rows.map Grid.ofRows
private theorem box14461_8_gram4_run0_eq : (box14461_8_gram2_right.bind (run row14461Orientation.signs 25 0x42ba42a6b285a2b4b2a4ba4282a12130a8b742a6b28582a4a2b38273a372ba42324072b992b642a6b285a26382a172a1a320)) = box14461_8_gram4_run0 := by decide +kernel

private theorem box14461_8_gram4_run : box14461_8_gram2_right.bind (run row14461Orientation.signs 25 0x42ba42a6b285a2b4b2a4ba4282a12130a8b742a6b28582a4a2b38273a372ba42324072b992b642a6b285a26382a172a1a320) = box14461_8_gram4_run0 :=
  box14461_8_gram4_run0_eq

def box14461_8_gram4 : Tree 12 := .close 25 0x42ba42a6b285a2b4b2a4ba4282a12130a8b742a6b28582a4a2b38273a372ba42324072b992b642a6b285a26382a172a1a320
private theorem box14461_8_gram4_checked : box14461_8_gram4.checkToFrom row14461Orientation.signs (fun _ => false) box14461_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box14461_8_gram4_run (by decide +kernel)

def box14461_8_gram2 : Tree 12 := .split 75 0x6397619776a1648186976197b6a476a1619776a1b897619776a16481b94086976197b04376a1a9716197b387a18476a1a8b7b8976197b940b04376a140816197b097b387a184a084ba747483a2639143804376a18490b9404310a8b7b8976197b097b043804376a140818490b9404310b387619492b3b043804386a164814081849021404310b897b097b387804340818490b9404310 2 10 (-130448995273619) box14461_8_gram3 box14461_8_gram4
private theorem box14461_8_gram2_checked : box14461_8_gram2.checkToFrom row14461Orientation.signs (fun _ => false) box14461_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box14461_8_gram2_run box14461_8_gram2_left_eq box14461_8_gram2_right_eq box14461_8_gram3_checked box14461_8_gram4_checked

private def box14461_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram1_right.bind (run row14461Orientation.signs 15 0x6321213061203210217672b3603276a16031213061203210217676a16180))).map Grid.toRows)
private def box14461_8_gram5_run0 : Option (Grid 12) := box14461_8_gram5_run0Rows.map Grid.ofRows
private theorem box14461_8_gram5_run0_eq : (box14461_8_gram1_right.bind (run row14461Orientation.signs 15 0x6321213061203210217672b3603276a16031213061203210217676a16180)) = box14461_8_gram5_run0 := by decide +kernel

private theorem box14461_8_gram5_run : box14461_8_gram1_right.bind (run row14461Orientation.signs 15 0x6321213061203210217672b3603276a16031213061203210217676a16180) = box14461_8_gram5_run0 :=
  box14461_8_gram5_run0_eq

def box14461_8_gram5 : Tree 12 := .close 15 0x6321213061203210217672b3603276a16031213061203210217676a16180
private theorem box14461_8_gram5_checked : box14461_8_gram5.checkToFrom row14461Orientation.signs (fun _ => false) box14461_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box14461_8_gram5_run (by decide +kernel)

def box14461_8_gram1 : Tree 12 := .split 63 0xb8978697b043804376a14081849061802140431072b960b98697b097b6a4603276a1408132b08490b9406497b097b387b2856194a1847483b04380438490b9404310a8b7b897b38740818490804340818490b9404310b897b097ba747483b043804340818490b940431080434081849043108254b0438043408184904310 1 6 (-33015476230609) box14461_8_gram2 box14461_8_gram5
private theorem box14461_8_gram1_checked : box14461_8_gram1.checkToFrom row14461Orientation.signs (fun _ => false) box14461_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box14461_8_gram1_run box14461_8_gram1_left_eq box14461_8_gram1_right_eq box14461_8_gram2_checked box14461_8_gram5_checked

private def box14461_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_8_gram0_right.bind (run row14461Orientation.signs 9 0x2084825454b342b3b2538043324043204210))).map Grid.toRows)
private def box14461_8_gram6_run0 : Option (Grid 12) := box14461_8_gram6_run0Rows.map Grid.ofRows
private theorem box14461_8_gram6_run0_eq : (box14461_8_gram0_right.bind (run row14461Orientation.signs 9 0x2084825454b342b3b2538043324043204210)) = box14461_8_gram6_run0 := by decide +kernel

private theorem box14461_8_gram6_run : box14461_8_gram0_right.bind (run row14461Orientation.signs 9 0x2084825454b342b3b2538043324043204210) = box14461_8_gram6_run0 :=
  box14461_8_gram6_run0_eq

def box14461_8_gram6 : Tree 12 := .close 9 0x2084825454b342b3b2538043324043204210
private theorem box14461_8_gram6_checked : box14461_8_gram6.checkToFrom row14461Orientation.signs (fun _ => false) box14461_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box14461_8_gram6_run (by decide +kernel)

def box14461_8_gram0 : Tree 12 := .split 31 0x6130213060b9b097b6a44081b041849054a8a5b76497b387b187ba74768374836032408184903260431075b8b897b697b8936032748143814081a0717230 2 4 (-20494873107293) box14461_8_gram1 box14461_8_gram6
private theorem box14461_8_gram0_checked : box14461_8_gram0.checkToFrom row14461Orientation.signs (fun _ => false) box14461_8_start = true :=
  Tree.checkToFrom_split_eq box14461_8_gram0_run box14461_8_gram0_left_eq box14461_8_gram0_right_eq box14461_8_gram1_checked box14461_8_gram6_checked

def box14461_8 : CoherenceTree 12 := .box box14461_8_gram0

theorem box14461_8_checked : box14461_8.withAngles row14461Pattern row14461Orientation.signs row14461Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14461Pattern) (s := row14461Orientation.signs) (cuts := row14461Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14461_8_gram0)
    box14461_8_start_eq box14461_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
