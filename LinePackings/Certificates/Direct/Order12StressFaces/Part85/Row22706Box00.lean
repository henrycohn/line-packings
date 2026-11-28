module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00.box22706_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00.box22706_0_gram16

/-! # Gram checks for row 22706 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_0_gram0 : Tree 12 := .split 11 0x21532130321021532130321021538571853164902130 4 5 (111320701832466) box22706_0_gram1 box22706_0_gram16
private theorem box22706_0_gram0_checked : box22706_0_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_0_start = true :=
  Tree.checkToFrom_split_eq box22706_0_gram0_run box22706_0_gram0_left_eq box22706_0_gram0_right_eq box22706_0_gram1_checked box22706_0_gram16_checked

def box22706_0 : CoherenceTree 12 := .box box22706_0_gram0

theorem box22706_0_checked : box22706_0.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box22706_0_gram0)
    box22706_0_start_eq box22706_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
