module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.box12269_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.box12269_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.box12269_14_gram76

/-! # Gram checks for row 12269 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12269_14_gram1 : Tree 12 := .split 0 0x0 2 3 (92434833152021) box12269_14_gram2 box12269_14_gram49
private theorem box12269_14_gram1_checked : box12269_14_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram1_run box12269_14_gram1_left_eq box12269_14_gram1_right_eq box12269_14_gram2_checked box12269_14_gram49_checked

def box12269_14_gram0 : Tree 12 := .split 4 0x82b5b285321082b5 3 6 (119053892000608) box12269_14_gram1 box12269_14_gram76
private theorem box12269_14_gram0_checked : box12269_14_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_start = true :=
  Tree.checkToFrom_split_eq box12269_14_gram0_run box12269_14_gram0_left_eq box12269_14_gram0_right_eq box12269_14_gram1_checked box12269_14_gram76_checked

def box12269_14 : CoherenceTree 12 := .box box12269_14_gram0

theorem box12269_14_checked : box12269_14.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12269_14_gram0)
    box12269_14_start_eq box12269_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
