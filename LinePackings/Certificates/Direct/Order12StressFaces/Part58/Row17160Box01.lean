module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box17160_1_start : Option (Grid 12) := box17160_1_startRows.map Grid.ofRows
private theorem box17160_1_start_eq : (some (angleStart row17160Pattern row17160Cuts (205265626766245, 206004498580110))) = box17160_1_start := by decide +kernel

private def box17160_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_1_start.bind (run row17160Orientation.signs 32 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6b276a276b975b6a461a4a164a672a681b841b1a897b6a276b975b6a461a4a164a672a681b841a27661a4a672a6812140a27661a4a672a276a681b18661848264))).map Grid.toRows)
private def box17160_1_gram0_run0 : Option (Grid 12) := box17160_1_gram0_run0Rows.map Grid.ofRows
private theorem box17160_1_gram0_run0_eq : (box17160_1_start.bind (run row17160Orientation.signs 32 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6b276a276b975b6a461a4a164a672a681b841b1a897b6a276b975b6a461a4a164a672a681b841a27661a4a672a6812140a27661a4a672a276a681b18661848264)) = box17160_1_gram0_run0 := by decide +kernel

private def box17160_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_1_gram0_run0.bind (run row17160Orientation.signs 32 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6))).map Grid.toRows)
private def box17160_1_gram0_run32 : Option (Grid 12) := box17160_1_gram0_run32Rows.map Grid.ofRows
private theorem box17160_1_gram0_run32_eq : (box17160_1_gram0_run0.bind (run row17160Orientation.signs 32 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6)) = box17160_1_gram0_run32 := by decide +kernel

private def box17160_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_1_gram0_run32.bind (run row17160Orientation.signs 11 0x42b5b2a45432432121303210a27642b5218443a2a672))).map Grid.toRows)
private def box17160_1_gram0_run64 : Option (Grid 12) := box17160_1_gram0_run64Rows.map Grid.ofRows
private theorem box17160_1_gram0_run64_eq : (box17160_1_gram0_run32.bind (run row17160Orientation.signs 11 0x42b5b2a45432432121303210a27642b5218443a2a672)) = box17160_1_gram0_run64 := by decide +kernel

private theorem box17160_1_gram0_run : box17160_1_start.bind (run row17160Orientation.signs 75 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6b276a276b975b6a461a4a164a672a681b841b1a897b6a276b975b6a461a4a164a672a681b841a27661a4a672a6812140a27661a4a672a276a681b18661848264) = box17160_1_gram0_run64 :=
  run_from_eq row17160Orientation.signs 32 43 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6b276a276b975b6a461a4a164a672a681b841b1a897b6a276b975b6a461a4a164a672a681b841a27661a4a672a6812140a27661a4a672a276a681b18661848264 box17160_1_gram0_run0_eq (run_from_eq row17160Orientation.signs 32 11 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6 box17160_1_gram0_run32_eq (box17160_1_gram0_run64_eq))

def box17160_1_gram0 : Tree 12 := .close 75 0x42b5b2a45432432121303210a27642b5218443a2a6722130321082a7b276a27642b58795b6a42184a672856282a1a681a3212130321065b782a797b621a6b276a27642b58795b975b6a461a4a164a672a68185b997b6b276a276b975b6a461a4a164a672a681b841b1a897b6a276b975b6a461a4a164a672a681b841a27661a4a672a6812140a27661a4a672a276a681b18661848264
private theorem box17160_1_gram0_checked : box17160_1_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_1_start = true :=
  Tree.checkToFrom_close_eq box17160_1_gram0_run (by decide +kernel)

def box17160_1 : CoherenceTree 12 := .box box17160_1_gram0

theorem box17160_1_checked : box17160_1.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box17160_1_gram0)
    box17160_1_start_eq box17160_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
