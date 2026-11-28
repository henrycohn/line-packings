module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box22837_2_start : Option (Grid 12) := box22837_2_startRows.map Grid.ofRows
private theorem box22837_2_start_eq : (some (angleStart row22837Pattern row22837Cuts (206004498580110, 206743370393976))) = box22837_2_start := by decide +kernel

private def box22837_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_2_start.bind (run row22837Orientation.signs 32 0x215321303210215321303210215321303210215321303210215350312130321021535371502121303210b48771a4a1842153b871213032105487a187b17586947184215343818531649021303210))).map Grid.toRows)
private def box22837_2_gram0_run0 : Option (Grid 12) := box22837_2_gram0_run0Rows.map Grid.ofRows
private theorem box22837_2_gram0_run0_eq : (box22837_2_start.bind (run row22837Orientation.signs 32 0x215321303210215321303210215321303210215321303210215350312130321021535371502121303210b48771a4a1842153b871213032105487a187b17586947184215343818531649021303210)) = box22837_2_gram0_run0 := by decide +kernel

private def box22837_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_2_gram0_run0.bind (run row22837Orientation.signs 7 0x2153213032102153213032102153))).map Grid.toRows)
private def box22837_2_gram0_run32 : Option (Grid 12) := box22837_2_gram0_run32Rows.map Grid.ofRows
private theorem box22837_2_gram0_run32_eq : (box22837_2_gram0_run0.bind (run row22837Orientation.signs 7 0x2153213032102153213032102153)) = box22837_2_gram0_run32 := by decide +kernel

private theorem box22837_2_gram0_run : box22837_2_start.bind (run row22837Orientation.signs 39 0x215321303210215321303210215321303210215321303210215350312130321021535371502121303210b48771a4a1842153b871213032105487a187b17586947184215343818531649021303210) = box22837_2_gram0_run32 :=
  run_from_eq row22837Orientation.signs 32 7 0x215321303210215321303210215321303210215321303210215350312130321021535371502121303210b48771a4a1842153b871213032105487a187b17586947184215343818531649021303210 box22837_2_gram0_run0_eq (box22837_2_gram0_run32_eq)

private def box22837_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_2_gram0_run32 0 0 3 4 (113779947723124) false).map Grid.toRows)
private def box22837_2_gram0_left : Option (Grid 12) := box22837_2_gram0_leftRows.map Grid.ofRows
private theorem box22837_2_gram0_left_eq : splitChild? row22837Orientation.signs box22837_2_gram0_run32 0 0 3 4 (113779947723124) false = box22837_2_gram0_left := by decide +kernel

private def box22837_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_2_gram0_run32 0 0 3 4 (113779947723124) true).map Grid.toRows)
private def box22837_2_gram0_right : Option (Grid 12) := box22837_2_gram0_rightRows.map Grid.ofRows
private theorem box22837_2_gram0_right_eq : splitChild? row22837Orientation.signs box22837_2_gram0_run32 0 0 3 4 (113779947723124) true = box22837_2_gram0_right := by decide +kernel

private def box22837_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_2_gram0_left.bind (run row22837Orientation.signs 11 0x64b5b475758454838543435165405487857485415431))).map Grid.toRows)
private def box22837_2_gram1_run0 : Option (Grid 12) := box22837_2_gram1_run0Rows.map Grid.ofRows
private theorem box22837_2_gram1_run0_eq : (box22837_2_gram0_left.bind (run row22837Orientation.signs 11 0x64b5b475758454838543435165405487857485415431)) = box22837_2_gram1_run0 := by decide +kernel

private theorem box22837_2_gram1_run : box22837_2_gram0_left.bind (run row22837Orientation.signs 11 0x64b5b475758454838543435165405487857485415431) = box22837_2_gram1_run0 :=
  box22837_2_gram1_run0_eq

def box22837_2_gram1 : Tree 12 := .close 11 0x64b5b475758454838543435165405487857485415431
private theorem box22837_2_gram1_checked : box22837_2_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box22837_2_gram1_run (by decide +kernel)

private def box22837_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_2_gram0_right.bind (run row22837Orientation.signs 32 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153753276b165712130321061bab17576846184a674215361a27532a640864021303210768486742153a051649086402130321073842153a532a341403121303210))).map Grid.toRows)
private def box22837_2_gram2_run0 : Option (Grid 12) := box22837_2_gram2_run0Rows.map Grid.ofRows
private theorem box22837_2_gram2_run0_eq : (box22837_2_gram0_right.bind (run row22837Orientation.signs 32 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153753276b165712130321061bab17576846184a674215361a27532a640864021303210768486742153a051649086402130321073842153a532a341403121303210)) = box22837_2_gram2_run0 := by decide +kernel

private def box22837_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_2_gram2_run0.bind (run row22837Orientation.signs 32 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153))).map Grid.toRows)
private def box22837_2_gram2_run32 : Option (Grid 12) := box22837_2_gram2_run32Rows.map Grid.ofRows
private theorem box22837_2_gram2_run32_eq : (box22837_2_gram2_run0.bind (run row22837Orientation.signs 32 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153)) = box22837_2_gram2_run32 := by decide +kernel

private def box22837_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_2_gram2_run32.bind (run row22837Orientation.signs 27 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161ba))).map Grid.toRows)
private def box22837_2_gram2_run64 : Option (Grid 12) := box22837_2_gram2_run64Rows.map Grid.ofRows
private theorem box22837_2_gram2_run64_eq : (box22837_2_gram2_run32.bind (run row22837Orientation.signs 27 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161ba)) = box22837_2_gram2_run64 := by decide +kernel

private theorem box22837_2_gram2_run : box22837_2_gram0_right.bind (run row22837Orientation.signs 91 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153753276b165712130321061bab17576846184a674215361a27532a640864021303210768486742153a051649086402130321073842153a532a341403121303210) = box22837_2_gram2_run64 :=
  run_from_eq row22837Orientation.signs 32 59 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153753276b165712130321061bab17576846184a674215361a27532a640864021303210768486742153a051649086402130321073842153a532a341403121303210 box22837_2_gram2_run0_eq (run_from_eq row22837Orientation.signs 32 27 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153 box22837_2_gram2_run32_eq (box22837_2_gram2_run64_eq))

def box22837_2_gram2 : Tree 12 := .close 91 0x765276b16571b761756165ba61baa5b6b176a68476846184a674867476b1657186ba65ba61baa5b6a6846184a674867476b1657161baa6846184a674867476b161baa6846184a674867476b161baa6846184a6748674a53276b1b175617561848674753276b1b87165713210b1756175618486742153753276b165712130321061bab17576846184a674215361a27532a640864021303210768486742153a051649086402130321073842153a532a341403121303210
private theorem box22837_2_gram2_checked : box22837_2_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box22837_2_gram2_run (by decide +kernel)

def box22837_2_gram0 : Tree 12 := .split 39 0x215321303210215321303210215321303210215321303210215350312130321021535371502121303210b48771a4a1842153b871213032105487a187b17586947184215343818531649021303210 3 4 (113779947723124) box22837_2_gram1 box22837_2_gram2
private theorem box22837_2_gram0_checked : box22837_2_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_2_start = true :=
  Tree.checkToFrom_split_eq box22837_2_gram0_run box22837_2_gram0_left_eq box22837_2_gram0_right_eq box22837_2_gram1_checked box22837_2_gram2_checked

def box22837_2 : CoherenceTree 12 := .box box22837_2_gram0

theorem box22837_2_checked : box22837_2.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box22837_2_gram0)
    box22837_2_start_eq box22837_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
