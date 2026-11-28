module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15.box8434_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15.box8434_15_gram20

/-! # Gram checks for row 8434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box8434_15_gram0 : Tree 12 := .split 17 0x213040313210714343712130321054b953b798a687a675b49874b374817421303210 1 8 (148124412832368) box8434_15_gram1 box8434_15_gram20
private theorem box8434_15_gram0_checked : box8434_15_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_15_start = true :=
  Tree.checkToFrom_split_eq box8434_15_gram0_run box8434_15_gram0_left_eq box8434_15_gram0_right_eq box8434_15_gram1_checked box8434_15_gram20_checked

def box8434_15 : CoherenceTree 12 := .box box8434_15_gram0

theorem box8434_15_checked : box8434_15.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box8434_15_gram0)
    box8434_15_start_eq box8434_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
