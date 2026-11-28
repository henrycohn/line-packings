module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12.box12263_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12.box12263_12_gram6

/-! # Gram checks for row 12263 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12263_12_gram0 : Tree 12 := .split 12 0x92712130321093712130321072b6b976a974917421303210 6 8 (-117589355706549) box12263_12_gram1 box12263_12_gram6
private theorem box12263_12_gram0_checked : box12263_12_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_start = true :=
  Tree.checkToFrom_split_eq box12263_12_gram0_run box12263_12_gram0_left_eq box12263_12_gram0_right_eq box12263_12_gram1_checked box12263_12_gram6_checked

def box12263_12 : CoherenceTree 12 := .box box12263_12_gram0

theorem box12263_12_checked : box12263_12.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12263_12_gram0)
    box12263_12_start_eq box12263_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
