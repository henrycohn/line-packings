module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11.box8291_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11.box8291_11_gram10

/-! # Gram checks for row 8291 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8291_11_gram0 : Tree 12 := .split 18 0xb96443717031321087a9b4a892a682a6a28651a4a864b254714360428341a04140212140 0 6 (115052523533644) box8291_11_gram1 box8291_11_gram10
private theorem box8291_11_gram0_checked : box8291_11_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_11_start = true :=
  Tree.checkToFrom_split_eq box8291_11_gram0_run box8291_11_gram0_left_eq box8291_11_gram0_right_eq box8291_11_gram1_checked box8291_11_gram10_checked

def box8291_11 : CoherenceTree 12 := .box box8291_11_gram0

theorem box8291_11_checked : box8291_11.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box8291_11_gram0)
    box8291_11_start_eq box8291_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
