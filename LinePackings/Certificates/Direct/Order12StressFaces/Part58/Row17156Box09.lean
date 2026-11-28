module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09.box17156_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09.box17156_9_gram46

/-! # Gram checks for row 17156 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17156_9_gram0 : Tree 12 := .split 2 0x73525142 1 6 (-117528569079969) box17156_9_gram1 box17156_9_gram46
private theorem box17156_9_gram0_checked : box17156_9_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_start = true :=
  Tree.checkToFrom_split_eq box17156_9_gram0_run box17156_9_gram0_left_eq box17156_9_gram0_right_eq box17156_9_gram1_checked box17156_9_gram46_checked

def box17156_9 : CoherenceTree 12 := .box box17156_9_gram0

theorem box17156_9_checked : box17156_9.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17156_9_gram0)
    box17156_9_start_eq box17156_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
