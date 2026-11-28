module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12.box8291_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12.box8291_12_gram12

/-! # Gram checks for row 8291 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8291_12_gram0 : Tree 12 := .split 15 0x321043714021214087a9b4a892a682a651a4b374a864b25471438341a041 0 6 (115134239152676) box8291_12_gram1 box8291_12_gram12
private theorem box8291_12_gram0_checked : box8291_12_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_start = true :=
  Tree.checkToFrom_split_eq box8291_12_gram0_run box8291_12_gram0_left_eq box8291_12_gram0_right_eq box8291_12_gram1_checked box8291_12_gram12_checked

def box8291_12 : CoherenceTree 12 := .box box8291_12_gram0

theorem box8291_12_checked : box8291_12.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box8291_12_gram0)
    box8291_12_start_eq box8291_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
