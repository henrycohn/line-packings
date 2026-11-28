module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.box12269_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.box12269_12_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12.box12269_12_gram64

/-! # Gram checks for row 12269 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12269_12_gram1 : Tree 12 := .split 0 0x0 2 3 (90789704913072) box12269_12_gram2 box12269_12_gram43
private theorem box12269_12_gram1_checked : box12269_12_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_12_gram1_run box12269_12_gram1_left_eq box12269_12_gram1_right_eq box12269_12_gram2_checked box12269_12_gram43_checked

def box12269_12_gram0 : Tree 12 := .split 3 0x321082b5b285 3 6 (117589355706549) box12269_12_gram1 box12269_12_gram64
private theorem box12269_12_gram0_checked : box12269_12_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_12_start = true :=
  Tree.checkToFrom_split_eq box12269_12_gram0_run box12269_12_gram0_left_eq box12269_12_gram0_right_eq box12269_12_gram1_checked box12269_12_gram64_checked

def box12269_12 : CoherenceTree 12 := .box box12269_12_gram0

theorem box12269_12_checked : box12269_12.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12269_12_gram0)
    box12269_12_start_eq box12269_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
