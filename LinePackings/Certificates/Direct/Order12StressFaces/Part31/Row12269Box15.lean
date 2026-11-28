module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.box12269_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.box12269_15_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15.box12269_15_gram82

/-! # Gram checks for row 12269 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12269_15_gram1 : Tree 12 := .split 0 0x0 2 3 (93259581761167) box12269_15_gram2 box12269_15_gram51
private theorem box12269_15_gram1_checked : box12269_15_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_15_gram1_run box12269_15_gram1_left_eq box12269_15_gram1_right_eq box12269_15_gram2_checked box12269_15_gram51_checked

def box12269_15_gram0 : Tree 12 := .split 5 0x321082b5b28582b584b9 3 6 (119787614801520) box12269_15_gram1 box12269_15_gram82
private theorem box12269_15_gram0_checked : box12269_15_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_15_start = true :=
  Tree.checkToFrom_split_eq box12269_15_gram0_run box12269_15_gram0_left_eq box12269_15_gram0_right_eq box12269_15_gram1_checked box12269_15_gram82_checked

def box12269_15 : CoherenceTree 12 := .box box12269_15_gram0

theorem box12269_15_checked : box12269_15.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12269_15_gram0)
    box12269_15_start_eq box12269_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
