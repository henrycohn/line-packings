module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13.box8434_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13.box8434_13_gram18

/-! # Gram checks for row 8434 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8434_13_gram0 : Tree 12 := .split 17 0x213032102130321021303210403121307143437154b998a687a675b49874b3748174 1 8 (144059943328807) box8434_13_gram1 box8434_13_gram18
private theorem box8434_13_gram0_checked : box8434_13_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_13_start = true :=
  Tree.checkToFrom_split_eq box8434_13_gram0_run box8434_13_gram0_left_eq box8434_13_gram0_right_eq box8434_13_gram1_checked box8434_13_gram18_checked

def box8434_13 : CoherenceTree 12 := .box box8434_13_gram0

theorem box8434_13_checked : box8434_13.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box8434_13_gram0)
    box8434_13_start_eq box8434_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
