module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02.box12077_2_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02.box12077_2_gram16

/-! # Gram checks for row 12077 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_2_gram0 : Tree 12 := .split 15 0x61302130906232606032326093b853b8b59842968295b083726365924031 8 10 (-110324860391599) box12077_2_gram1 box12077_2_gram16
private theorem box12077_2_gram0_checked : box12077_2_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_2_start = true :=
  Tree.checkToFrom_split_eq box12077_2_gram0_run box12077_2_gram0_left_eq box12077_2_gram0_right_eq box12077_2_gram1_checked box12077_2_gram16_checked

def box12077_2 : CoherenceTree 12 := .box box12077_2_gram0

theorem box12077_2_checked : box12077_2.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12077_2_gram0)
    box12077_2_start_eq box12077_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
