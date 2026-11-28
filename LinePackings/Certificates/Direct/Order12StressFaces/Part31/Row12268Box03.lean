module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box03.box12268_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box03.box12268_3_gram2

/-! # Gram checks for row 12268 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_3_gram0 : Tree 12 := .split 12 0x3210213032102130321021303210213074b982b5b2a58753 6 8 (-111046945961444) box12268_3_gram1 box12268_3_gram2
private theorem box12268_3_gram0_checked : box12268_3_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_3_start = true :=
  Tree.checkToFrom_split_eq box12268_3_gram0_run box12268_3_gram0_left_eq box12268_3_gram0_right_eq box12268_3_gram1_checked box12268_3_gram2_checked

def box12268_3 : CoherenceTree 12 := .box box12268_3_gram0

theorem box12268_3_checked : box12268_3.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12268_3_gram0)
    box12268_3_start_eq box12268_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
