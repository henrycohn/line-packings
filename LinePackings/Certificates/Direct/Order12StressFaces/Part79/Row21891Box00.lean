module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00.box21891_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00.box21891_0_gram12

/-! # Gram checks for row 21891 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21891_0_gram0 : Tree 12 := .split 3 0xa26585319460 2 4 (-104341112736005) box21891_0_gram1 box21891_0_gram12
private theorem box21891_0_gram0_checked : box21891_0_gram0.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_start = true :=
  Tree.checkToFrom_split_eq box21891_0_gram0_run box21891_0_gram0_left_eq box21891_0_gram0_right_eq box21891_0_gram1_checked box21891_0_gram12_checked

def box21891_0 : CoherenceTree 12 := .box box21891_0_gram0

theorem box21891_0_checked : box21891_0.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21891Pattern) (s := row21891Orientation.signs) (cuts := row21891Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box21891_0_gram0)
    box21891_0_start_eq box21891_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
