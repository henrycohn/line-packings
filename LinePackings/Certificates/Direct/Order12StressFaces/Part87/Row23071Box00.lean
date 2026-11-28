module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box23071_0_start : Option (Grid 12) := box23071_0_startRows.map Grid.ofRows
private theorem box23071_0_start_eq : (some (angleStart row23071Pattern row23071Cuts (203787883138514, 205265626766245))) = box23071_0_start := by decide +kernel

private def box23071_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_0_start.bind (run row23071Orientation.signs 32 0x81a4a184a164815484a264a261a2a1825462a1424281824184212130321082a742a62184a264a164a2738253615242812130321082a742a661a42184a154a27382535462428165402130321073b882a742a6b375a27321532130321073b8b375a253215321303210a5b742a7a58774857385215354813251649021303210))).map Grid.toRows)
private def box23071_0_gram0_run0 : Option (Grid 12) := box23071_0_gram0_run0Rows.map Grid.ofRows
private theorem box23071_0_gram0_run0_eq : (box23071_0_start.bind (run row23071Orientation.signs 32 0x81a4a184a164815484a264a261a2a1825462a1424281824184212130321082a742a62184a264a164a2738253615242812130321082a742a661a42184a154a27382535462428165402130321073b882a742a6b375a27321532130321073b8b375a253215321303210a5b742a7a58774857385215354813251649021303210)) = box23071_0_gram0_run0 := by decide +kernel

private def box23071_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_0_gram0_run0.bind (run row23071Orientation.signs 31 0x81a4a184a164815484a264a261a2a1825462a1424281824184212130321082a742a62184a264a164a2738253615242812130321082a742a661a42184a154))).map Grid.toRows)
private def box23071_0_gram0_run32 : Option (Grid 12) := box23071_0_gram0_run32Rows.map Grid.ofRows
private theorem box23071_0_gram0_run32_eq : (box23071_0_gram0_run0.bind (run row23071Orientation.signs 31 0x81a4a184a164815484a264a261a2a1825462a1424281824184212130321082a742a62184a264a164a2738253615242812130321082a742a661a42184a154)) = box23071_0_gram0_run32 := by decide +kernel

private theorem box23071_0_gram0_run : box23071_0_start.bind (run row23071Orientation.signs 63 0x81a4a184a164815484a264a261a2a1825462a1424281824184212130321082a742a62184a264a164a2738253615242812130321082a742a661a42184a154a27382535462428165402130321073b882a742a6b375a27321532130321073b8b375a253215321303210a5b742a7a58774857385215354813251649021303210) = box23071_0_gram0_run32 :=
  run_from_eq row23071Orientation.signs 32 31 0x81a4a184a164815484a264a261a2a1825462a1424281824184212130321082a742a62184a264a164a2738253615242812130321082a742a661a42184a154a27382535462428165402130321073b882a742a6b375a27321532130321073b8b375a253215321303210a5b742a7a58774857385215354813251649021303210 box23071_0_gram0_run0_eq (box23071_0_gram0_run32_eq)

def box23071_0_gram0 : Tree 12 := .close 63 0x81a4a184a164815484a264a261a2a1825462a1424281824184212130321082a742a62184a264a164a2738253615242812130321082a742a661a42184a154a27382535462428165402130321073b882a742a6b375a27321532130321073b8b375a253215321303210a5b742a7a58774857385215354813251649021303210
private theorem box23071_0_gram0_checked : box23071_0_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_0_start = true :=
  Tree.checkToFrom_close_eq box23071_0_gram0_run (by decide +kernel)

def box23071_0 : CoherenceTree 12 := .box box23071_0_gram0

theorem box23071_0_checked : box23071_0.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box23071_0_gram0)
    box23071_0_start_eq box23071_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
