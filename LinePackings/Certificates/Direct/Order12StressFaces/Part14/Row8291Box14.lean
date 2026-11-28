module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.box8291_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.box8291_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.box8291_14_gram36

/-! # Gram checks for row 8291 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8291_14_gram18 : Tree 12 := .split 1 0x4061 0 4 (78246610552518) box8291_14_gram19 box8291_14_gram36
private theorem box8291_14_gram18_checked : box8291_14_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram18_run box8291_14_gram18_left_eq box8291_14_gram18_right_eq box8291_14_gram19_checked box8291_14_gram36_checked

def box8291_14_gram0 : Tree 12 := .split 13 0x321087a9b4a8b69892a682a651a4b374a864b25460428341a041 0 6 (115280204358797) box8291_14_gram1 box8291_14_gram18
private theorem box8291_14_gram0_checked : box8291_14_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_start = true :=
  Tree.checkToFrom_split_eq box8291_14_gram0_run box8291_14_gram0_left_eq box8291_14_gram0_right_eq box8291_14_gram1_checked box8291_14_gram18_checked

def box8291_14 : CoherenceTree 12 := .box box8291_14_gram0

theorem box8291_14_checked : box8291_14.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box8291_14_gram0)
    box8291_14_start_eq box8291_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
