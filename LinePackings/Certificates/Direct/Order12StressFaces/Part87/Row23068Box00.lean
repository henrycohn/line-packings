module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00.box23068_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00.box23068_0_gram16

/-! # Gram checks for row 23068 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_0_gram0 : Tree 12 := .split 16 0x21532130712032107094215374602130321021537032b4816490439021303210 1 11 (78100613879740) box23068_0_gram1 box23068_0_gram16
private theorem box23068_0_gram0_checked : box23068_0_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_0_start = true :=
  Tree.checkToFrom_split_eq box23068_0_gram0_run box23068_0_gram0_left_eq box23068_0_gram0_right_eq box23068_0_gram1_checked box23068_0_gram16_checked

def box23068_0 : CoherenceTree 12 := .box box23068_0_gram0

theorem box23068_0_checked : box23068_0.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box23068_0_gram0)
    box23068_0_start_eq box23068_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
