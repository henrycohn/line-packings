module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box22827_2_start : Option (Grid 12) := box22827_2_startRows.map Grid.ofRows
private theorem box22827_2_start_eq : (some (angleStart row22827Pattern row22827Cuts (205265626766245, 205635062673177))) = box22827_2_start := by decide +kernel

private def box22827_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_2_start.bind (run row22827Orientation.signs 32 0xb285b27575b3b283b75382538532753273a853b782a787b573b5b375b893b75373a885b6b38687b5b8936582635285329840321085b62153658285328032213085103210a3b9b38621538032b871872150212130321021532130321063b9b3752153738287b121303210b3a9b17580642153a382735185316490328021303210))).map Grid.toRows)
private def box22827_2_gram0_run0 : Option (Grid 12) := box22827_2_gram0_run0Rows.map Grid.ofRows
private theorem box22827_2_gram0_run0_eq : (box22827_2_start.bind (run row22827Orientation.signs 32 0xb285b27575b3b283b75382538532753273a853b782a787b573b5b375b893b75373a885b6b38687b5b8936582635285329840321085b62153658285328032213085103210a3b9b38621538032b871872150212130321021532130321063b9b3752153738287b121303210b3a9b17580642153a382735185316490328021303210)) = box22827_2_gram0_run0 := by decide +kernel

private def box22827_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_2_gram0_run0.bind (run row22827Orientation.signs 32 0xb285b27575b3b283b75382538532753273a853b782a787b573b5b375b893b75373a885b6b38687b5b8936582635285329840321085b621536582853280322130))).map Grid.toRows)
private def box22827_2_gram0_run32 : Option (Grid 12) := box22827_2_gram0_run32Rows.map Grid.ofRows
private theorem box22827_2_gram0_run32_eq : (box22827_2_gram0_run0.bind (run row22827Orientation.signs 32 0xb285b27575b3b283b75382538532753273a853b782a787b573b5b375b893b75373a885b6b38687b5b8936582635285329840321085b621536582853280322130)) = box22827_2_gram0_run32 := by decide +kernel

private theorem box22827_2_gram0_run : box22827_2_start.bind (run row22827Orientation.signs 64 0xb285b27575b3b283b75382538532753273a853b782a787b573b5b375b893b75373a885b6b38687b5b8936582635285329840321085b62153658285328032213085103210a3b9b38621538032b871872150212130321021532130321063b9b3752153738287b121303210b3a9b17580642153a382735185316490328021303210) = box22827_2_gram0_run32 :=
  run_from_eq row22827Orientation.signs 32 32 0xb285b27575b3b283b75382538532753273a853b782a787b573b5b375b893b75373a885b6b38687b5b8936582635285329840321085b62153658285328032213085103210a3b9b38621538032b871872150212130321021532130321063b9b3752153738287b121303210b3a9b17580642153a382735185316490328021303210 box22827_2_gram0_run0_eq (box22827_2_gram0_run32_eq)

def box22827_2_gram0 : Tree 12 := .close 64 0xb285b27575b3b283b75382538532753273a853b782a787b573b5b375b893b75373a885b6b38687b5b8936582635285329840321085b62153658285328032213085103210a3b9b38621538032b871872150212130321021532130321063b9b3752153738287b121303210b3a9b17580642153a382735185316490328021303210
private theorem box22827_2_gram0_checked : box22827_2_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_2_start = true :=
  Tree.checkToFrom_close_eq box22827_2_gram0_run (by decide +kernel)

def box22827_2 : CoherenceTree 12 := .box box22827_2_gram0

theorem box22827_2_checked : box22827_2.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box22827_2_gram0)
    box22827_2_start_eq box22827_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
