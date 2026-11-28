module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14.box8434_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14.box8434_14_gram20

/-! # Gram checks for row 8434 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8434_14_gram0 : Tree 12 := .split 18 0x2130321021303210213032104031213071434371714354b987a6ba9575b49874b3748174 1 8 (146072739610484) box8434_14_gram1 box8434_14_gram20
private theorem box8434_14_gram0_checked : box8434_14_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_14_start = true :=
  Tree.checkToFrom_split_eq box8434_14_gram0_run box8434_14_gram0_left_eq box8434_14_gram0_right_eq box8434_14_gram1_checked box8434_14_gram20_checked

def box8434_14 : CoherenceTree 12 := .box box8434_14_gram0

theorem box8434_14_checked : box8434_14.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box8434_14_gram0)
    box8434_14_start_eq box8434_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
