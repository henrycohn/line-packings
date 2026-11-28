module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13.box8291_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13.box8291_13_gram18

/-! # Gram checks for row 8291 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8291_13_gram0 : Tree 12 := .split 14 0x321087a9b4a8b698769892a682a6a28651a4b984b374a8648341a041 0 6 (115210183657349) box8291_13_gram1 box8291_13_gram18
private theorem box8291_13_gram0_checked : box8291_13_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_start = true :=
  Tree.checkToFrom_split_eq box8291_13_gram0_run box8291_13_gram0_left_eq box8291_13_gram0_right_eq box8291_13_gram1_checked box8291_13_gram18_checked

def box8291_13 : CoherenceTree 12 := .box box8291_13_gram0

theorem box8291_13_checked : box8291_13.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box8291_13_gram0)
    box8291_13_start_eq box8291_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
