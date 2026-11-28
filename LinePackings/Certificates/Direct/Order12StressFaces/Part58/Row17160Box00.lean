module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box17160_0_start : Option (Grid 12) := box17160_0_startRows.map Grid.ofRows
private theorem box17160_0_start_eq : (some (angleStart row17160Pattern row17160Cuts (203787883138514, 205265626766245))) = box17160_0_start := by decide +kernel

private def box17160_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_0_start.bind (run row17160Orientation.signs 32 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a461a4a164a672a681214085b997b6a276b6a461a4a164a672a681a27661a4a672b84140212140b1a882b6a276a672a681b841b186b276a276b395b9756184a681))).map Grid.toRows)
private def box17160_0_gram0_run0 : Option (Grid 12) := box17160_0_gram0_run0Rows.map Grid.ofRows
private theorem box17160_0_gram0_run0_eq : (box17160_0_start.bind (run row17160Orientation.signs 32 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a461a4a164a672a681214085b997b6a276b6a461a4a164a672a681a27661a4a672b84140212140b1a882b6a276a672a681b841b186b276a276b395b9756184a681)) = box17160_0_gram0_run0 := by decide +kernel

private def box17160_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_0_gram0_run0.bind (run row17160Orientation.signs 32 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a4))).map Grid.toRows)
private def box17160_0_gram0_run32 : Option (Grid 12) := box17160_0_gram0_run32Rows.map Grid.ofRows
private theorem box17160_0_gram0_run32_eq : (box17160_0_gram0_run0.bind (run row17160Orientation.signs 32 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a4)) = box17160_0_gram0_run32 := by decide +kernel

private def box17160_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_0_gram0_run32.bind (run row17160Orientation.signs 21 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a321))).map Grid.toRows)
private def box17160_0_gram0_run64 : Option (Grid 12) := box17160_0_gram0_run64Rows.map Grid.ofRows
private theorem box17160_0_gram0_run64_eq : (box17160_0_gram0_run32.bind (run row17160Orientation.signs 21 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a321)) = box17160_0_gram0_run64 := by decide +kernel

private theorem box17160_0_gram0_run : box17160_0_start.bind (run row17160Orientation.signs 85 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a461a4a164a672a681214085b997b6a276b6a461a4a164a672a681a27661a4a672b84140212140b1a882b6a276a672a681b841b186b276a276b395b9756184a681) = box17160_0_gram0_run64 :=
  run_from_eq row17160Orientation.signs 32 53 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a461a4a164a672a681214085b997b6a276b6a461a4a164a672a681a27661a4a672b84140212140b1a882b6a276a672a681b841b186b276a276b395b9756184a681 box17160_0_gram0_run0_eq (run_from_eq row17160Orientation.signs 32 21 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a4 box17160_0_gram0_run32_eq (box17160_0_gram0_run64_eq))

def box17160_0_gram0 : Tree 12 := .close 85 0xa5b454b343a2b352a5325432b341a321432121303210a398b276a27642b5b6a42184a98343a2a672a32121303210a39882a754b621a6b276a27642b58795b6a461a4a164a983a672856282a1a681a32121303210a39865b782a7a9b697b621a6b276a2768795b975b6a461a4a164a672a681214085b997b6a276b6a461a4a164a672a681a27661a4a672b84140212140b1a882b6a276a672a681b841b186b276a276b395b9756184a681
private theorem box17160_0_gram0_checked : box17160_0_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_0_start = true :=
  Tree.checkToFrom_close_eq box17160_0_gram0_run (by decide +kernel)

def box17160_0 : CoherenceTree 12 := .box box17160_0_gram0

theorem box17160_0_checked : box17160_0.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box17160_0_gram0)
    box17160_0_start_eq box17160_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
