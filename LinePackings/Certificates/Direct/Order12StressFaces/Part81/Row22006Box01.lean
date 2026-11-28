module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22006_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box22006_1_start : Option (Grid 12) := box22006_1_startRows.map Grid.ofRows
private theorem box22006_1_start_eq : (some (angleStart row22006Pattern row22006Cuts (204526754952379, 205265626766245))) = box22006_1_start := by decide +kernel

private def box22006_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_1_start.bind (run row22006Orientation.signs 32 0x82418460824086a784a780a76072a0427042a6908270a860a640742042766072a642a04270427420a097a08742767042805150212130321074a994a7213074203210706421537490946021303210))).map Grid.toRows)
private def box22006_1_gram0_run0 : Option (Grid 12) := box22006_1_gram0_run0Rows.map Grid.ofRows
private theorem box22006_1_gram0_run0_eq : (box22006_1_start.bind (run row22006Orientation.signs 32 0x82418460824086a784a780a76072a0427042a6908270a860a640742042766072a642a04270427420a097a08742767042805150212130321074a994a7213074203210706421537490946021303210)) = box22006_1_gram0_run0 := by decide +kernel

private def box22006_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_1_gram0_run0.bind (run row22006Orientation.signs 7 0x82418460824086a784a780a76072))).map Grid.toRows)
private def box22006_1_gram0_run32 : Option (Grid 12) := box22006_1_gram0_run32Rows.map Grid.ofRows
private theorem box22006_1_gram0_run32_eq : (box22006_1_gram0_run0.bind (run row22006Orientation.signs 7 0x82418460824086a784a780a76072)) = box22006_1_gram0_run32 := by decide +kernel

private theorem box22006_1_gram0_run : box22006_1_start.bind (run row22006Orientation.signs 39 0x82418460824086a784a780a76072a0427042a6908270a860a640742042766072a642a04270427420a097a08742767042805150212130321074a994a7213074203210706421537490946021303210) = box22006_1_gram0_run32 :=
  run_from_eq row22006Orientation.signs 32 7 0x82418460824086a784a780a76072a0427042a6908270a860a640742042766072a642a04270427420a097a08742767042805150212130321074a994a7213074203210706421537490946021303210 box22006_1_gram0_run0_eq (box22006_1_gram0_run32_eq)

def box22006_1_gram0 : Tree 12 := .close 39 0x82418460824086a784a780a76072a0427042a6908270a860a640742042766072a642a04270427420a097a08742767042805150212130321074a994a7213074203210706421537490946021303210
private theorem box22006_1_gram0_checked : box22006_1_gram0.checkToFrom row22006Orientation.signs (fun _ => false) box22006_1_start = true :=
  Tree.checkToFrom_close_eq box22006_1_gram0_run (by decide +kernel)

def box22006_1 : CoherenceTree 12 := .box box22006_1_gram0

theorem box22006_1_checked : box22006_1.withAngles row22006Pattern row22006Orientation.signs row22006Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22006Pattern) (s := row22006Orientation.signs) (cuts := row22006Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box22006_1_gram0)
    box22006_1_start_eq box22006_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
