module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box11714_11_start : Option (Grid 12) := box11714_11_startRows.map Grid.ofRows
private theorem box11714_11_start_eq : (some (angleStart row11714Pattern row11714Cuts (208221114021707, 209698857649439))) = box11714_11_start := by decide +kernel

private def box11714_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_11_start.bind (run row11714Orientation.signs 32 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba75ba74ba42ba75a885b7ba87b187a4b574b582b574a5b2a5b1837083b1738173a492403187ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7b3a7ba87a38787a3))).map Grid.toRows)
private def box11714_11_gram0_run0 : Option (Grid 12) := box11714_11_gram0_run0Rows.map Grid.ofRows
private theorem box11714_11_gram0_run0_eq : (box11714_11_start.bind (run row11714Orientation.signs 32 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba75ba74ba42ba75a885b7ba87b187a4b574b582b574a5b2a5b1837083b1738173a492403187ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7b3a7ba87a38787a3)) = box11714_11_gram0_run0 := by decide +kernel

private def box11714_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_11_gram0_run0.bind (run row11714Orientation.signs 32 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba))).map Grid.toRows)
private def box11714_11_gram0_run32 : Option (Grid 12) := box11714_11_gram0_run32Rows.map Grid.ofRows
private theorem box11714_11_gram0_run32_eq : (box11714_11_gram0_run0.bind (run row11714Orientation.signs 32 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba)) = box11714_11_gram0_run32 := by decide +kernel

private def box11714_11_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_11_gram0_run32.bind (run row11714Orientation.signs 15 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a082))).map Grid.toRows)
private def box11714_11_gram0_run64 : Option (Grid 12) := box11714_11_gram0_run64Rows.map Grid.ofRows
private theorem box11714_11_gram0_run64_eq : (box11714_11_gram0_run32.bind (run row11714Orientation.signs 15 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a082)) = box11714_11_gram0_run64 := by decide +kernel

private theorem box11714_11_gram0_run : box11714_11_start.bind (run row11714Orientation.signs 79 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba75ba74ba42ba75a885b7ba87b187a4b574b582b574a5b2a5b1837083b1738173a492403187ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7b3a7ba87a38787a3) = box11714_11_gram0_run64 :=
  run_from_eq row11714Orientation.signs 32 47 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba75ba74ba42ba75a885b7ba87b187a4b574b582b574a5b2a5b1837083b1738173a492403187ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7b3a7ba87a38787a3 box11714_11_gram0_run0_eq (run_from_eq row11714Orientation.signs 32 15 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba box11714_11_gram0_run32_eq (box11714_11_gram0_run64_eq))

def box11714_11_gram0 : Tree 12 := .close 79 0xb78080b7b08770b4b0a2b062b087a087604360a240314087b2a56374a08274b143b1b03182a0432074ba82ba42bab3a8a8b7a4b784b7a3b7ba87a687b387b187a087b075b26563b46574b1747083a07374b13241403121304320321087ba75ba74ba42ba75a885b7ba87b187a4b574b582b574a5b2a5b1837083b1738173a492403187ba85ba75ba42bab7a875a8b3a8a8b785b7a3b7b3a7ba87a38787a3
private theorem box11714_11_gram0_checked : box11714_11_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_11_start = true :=
  Tree.checkToFrom_close_eq box11714_11_gram0_run (by decide +kernel)

def box11714_11 : CoherenceTree 12 := .box box11714_11_gram0

theorem box11714_11_checked : box11714_11.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box11714_11_gram0)
    box11714_11_start_eq box11714_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
