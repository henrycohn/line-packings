module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Box15.box14882_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Box15.box14882_15_gram32

/-! # Gram checks for row 14882 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14882_15_gram0 : Tree 12 := .split 3 0x92865183b973 2 7 (115344141586572) box14882_15_gram1 box14882_15_gram32
private theorem box14882_15_gram0_checked : box14882_15_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_15_start = true :=
  Tree.checkToFrom_split_eq box14882_15_gram0_run box14882_15_gram0_left_eq box14882_15_gram0_right_eq box14882_15_gram1_checked box14882_15_gram32_checked

def box14882_15 : CoherenceTree 12 := .box box14882_15_gram0

theorem box14882_15_checked : box14882_15.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14882_15_gram0)
    box14882_15_start_eq box14882_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
