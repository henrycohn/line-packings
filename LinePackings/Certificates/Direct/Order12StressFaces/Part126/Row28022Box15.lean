module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Box15.box28022_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Box15.box28022_15_gram10

/-! # Gram checks for row 28022 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28022_15_gram0 : Tree 12 := .split 6 0xa153a053a043869186406340 3 11 (-119787614801521) box28022_15_gram1 box28022_15_gram10
private theorem box28022_15_gram0_checked : box28022_15_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_15_start = true :=
  Tree.checkToFrom_split_eq box28022_15_gram0_run box28022_15_gram0_left_eq box28022_15_gram0_right_eq box28022_15_gram1_checked box28022_15_gram10_checked

def box28022_15 : CoherenceTree 12 := .box box28022_15_gram0

theorem box28022_15_checked : box28022_15.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box28022_15_gram0)
    box28022_15_start_eq box28022_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
