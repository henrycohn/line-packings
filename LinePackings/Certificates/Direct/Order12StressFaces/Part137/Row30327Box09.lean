module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box09.box30327_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box09.box30327_9_gram12

/-! # Gram checks for row 30327 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30327_9_gram0 : Tree 12 := .split 9 0x218554a153b8a3b753b781b582a542a565a2 0 5 (115399824534877) box30327_9_gram1 box30327_9_gram12
private theorem box30327_9_gram0_checked : box30327_9_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_9_start = true :=
  Tree.checkToFrom_split_eq box30327_9_gram0_run box30327_9_gram0_left_eq box30327_9_gram0_right_eq box30327_9_gram1_checked box30327_9_gram12_checked

def box30327_9 : CoherenceTree 12 := .box box30327_9_gram0

theorem box30327_9_checked : box30327_9.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30327_9_gram0)
    box30327_9_start_eq box30327_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
