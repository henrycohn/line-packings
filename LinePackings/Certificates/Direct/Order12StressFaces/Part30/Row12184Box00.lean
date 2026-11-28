module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.box12184_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.box12184_0_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.box12184_0_gram18

/-! # Gram checks for row 12184 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12184_0_gram6 : Tree 12 := .split 2 0xa0525120 0 7 (111320701832466) box12184_0_gram7 box12184_0_gram18
private theorem box12184_0_gram6_checked : box12184_0_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram6_run box12184_0_gram6_left_eq box12184_0_gram6_right_eq box12184_0_gram7_checked box12184_0_gram18_checked

def box12184_0_gram0 : Tree 12 := .split 9 0x65b23210a2b5b2652130321086b953a782b6 0 5 (108883598559678) box12184_0_gram1 box12184_0_gram6
private theorem box12184_0_gram0_checked : box12184_0_gram0.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_start = true :=
  Tree.checkToFrom_split_eq box12184_0_gram0_run box12184_0_gram0_left_eq box12184_0_gram0_right_eq box12184_0_gram1_checked box12184_0_gram6_checked

def box12184_0 : CoherenceTree 12 := .box box12184_0_gram0

theorem box12184_0_checked : box12184_0.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12184Pattern) (s := row12184Orientation.signs) (cuts := row12184Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12184_0_gram0)
    box12184_0_start_eq box12184_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
