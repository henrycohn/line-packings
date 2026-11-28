module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.box12268_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.box12268_7_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.box12268_7_gram14

/-! # Gram checks for row 12268 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12268_7_gram2 : Tree 12 := .split 0 0x0 6 11 (-113944985933378) box12268_7_gram3 box12268_7_gram14
private theorem box12268_7_gram2_checked : box12268_7_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_7_gram2_run box12268_7_gram2_left_eq box12268_7_gram2_right_eq box12268_7_gram3_checked box12268_7_gram14_checked

def box12268_7_gram0 : Tree 12 := .split 13 0x321021303210213032102130321074b982b5b2a5875340312130 6 8 (-113944985933378) box12268_7_gram1 box12268_7_gram2
private theorem box12268_7_gram0_checked : box12268_7_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_start = true :=
  Tree.checkToFrom_split_eq box12268_7_gram0_run box12268_7_gram0_left_eq box12268_7_gram0_right_eq box12268_7_gram1_checked box12268_7_gram2_checked

def box12268_7 : CoherenceTree 12 := .box box12268_7_gram0

theorem box12268_7_checked : box12268_7.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12268_7_gram0)
    box12268_7_start_eq box12268_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
