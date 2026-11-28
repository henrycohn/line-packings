module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00.box21995_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00.box21995_0_gram32

/-! # Gram checks for row 21995 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_0_gram0 : Tree 12 := .split 17 0x21532130321021532130321021537183805150212130321073852153946021303210 1 11 (108883598559678) box21995_0_gram1 box21995_0_gram32
private theorem box21995_0_gram0_checked : box21995_0_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_start = true :=
  Tree.checkToFrom_split_eq box21995_0_gram0_run box21995_0_gram0_left_eq box21995_0_gram0_right_eq box21995_0_gram1_checked box21995_0_gram32_checked

def box21995_0 : CoherenceTree 12 := .box box21995_0_gram0

theorem box21995_0_checked : box21995_0.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box21995_0_gram0)
    box21995_0_start_eq box21995_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
