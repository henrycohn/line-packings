module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21991_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box21991_0_start : Option (Grid 12) := box21991_0_startRows.map Grid.ofRows
private theorem box21991_0_start_eq : (some (angleStart row21991Pattern row21991Cuts (203787883138514, 204526754952379))) = box21991_0_start := by decide +kernel

private def box21991_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_0_start.bind (run row21991Orientation.signs 32 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084a084b054b083a2732153753280512130321073b854b7b4a774b5b375215398402130321097ba54b7b4a7a587b487748573855084215354813251946021303210))).map Grid.toRows)
private def box21991_0_gram0_run0 : Option (Grid 12) := box21991_0_gram0_run0Rows.map Grid.ofRows
private theorem box21991_0_gram0_run0_eq : (box21991_0_start.bind (run row21991Orientation.signs 32 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084a084b054b083a2732153753280512130321073b854b7b4a774b5b375215398402130321097ba54b7b4a7a587b487748573855084215354813251946021303210)) = box21991_0_gram0_run0 := by decide +kernel

private def box21991_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_0_gram0_run0.bind (run row21991Orientation.signs 32 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084))).map Grid.toRows)
private def box21991_0_gram0_run32 : Option (Grid 12) := box21991_0_gram0_run32Rows.map Grid.ofRows
private theorem box21991_0_gram0_run32_eq : (box21991_0_gram0_run0.bind (run row21991Orientation.signs 32 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084)) = box21991_0_gram0_run32 := by decide +kernel

private def box21991_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_0_gram0_run32.bind (run row21991Orientation.signs 23 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375))).map Grid.toRows)
private def box21991_0_gram0_run64 : Option (Grid 12) := box21991_0_gram0_run64Rows.map Grid.ofRows
private theorem box21991_0_gram0_run64_eq : (box21991_0_gram0_run32.bind (run row21991Orientation.signs 23 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375)) = box21991_0_gram0_run64 := by decide +kernel

private theorem box21991_0_gram0_run : box21991_0_start.bind (run row21991Orientation.signs 87 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084a084b054b083a2732153753280512130321073b854b7b4a774b5b375215398402130321097ba54b7b4a7a587b487748573855084215354813251946021303210) = box21991_0_gram0_run64 :=
  run_from_eq row21991Orientation.signs 32 55 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084a084b054b083a2732153753280512130321073b854b7b4a774b5b375215398402130321097ba54b7b4a7a587b487748573855084215354813251946021303210 box21991_0_gram0_run0_eq (run_from_eq row21991Orientation.signs 32 23 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084 box21991_0_gram0_run32_eq (box21991_0_gram0_run64_eq))

def box21991_0_gram0 : Tree 12 := .close 87 0x84b994b898b7b4a774b5b47597a497627532548194b0b4909840321074ba54ba94b873b8a5b785b7b4a774b5b375b084b05492a3215376a27532a690b4902130321094b873b854b7b4a774b5b475b375b084b054a2732153a0727532b4902130321073b854b774b5b475b375b084a084b054b083a2732153753280512130321073b854b7b4a774b5b375215398402130321097ba54b7b4a7a587b487748573855084215354813251946021303210
private theorem box21991_0_gram0_checked : box21991_0_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_0_start = true :=
  Tree.checkToFrom_close_eq box21991_0_gram0_run (by decide +kernel)

def box21991_0 : CoherenceTree 12 := .box box21991_0_gram0

theorem box21991_0_checked : box21991_0.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box21991_0_gram0)
    box21991_0_start_eq box21991_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
