module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box05.box30667_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box05.box30667_5_gram4

/-! # Gram checks for row 30667 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30667_5_gram0 : Tree 12 := .split 66 0x43b75397528731b5769573856185a5b375b3a79376538672813063ba53978297329731b5769573853175ba7475b380b3a79350839273a7537653b051b4975397329773856385b185947575b3507353975487928781b586957385b475b175817575b3ba93b083508382738073a953965353b973b853b873a892b7948786b58195b093ba83 1 2 (92220899289479) box30667_5_gram1 box30667_5_gram4
private theorem box30667_5_gram0_checked : box30667_5_gram0.checkToFrom row30667Orientation.signs (fun _ => false) box30667_5_start = true :=
  Tree.checkToFrom_split_eq box30667_5_gram0_run box30667_5_gram0_left_eq box30667_5_gram0_right_eq box30667_5_gram1_checked box30667_5_gram4_checked

def box30667_5 : CoherenceTree 12 := .box box30667_5_gram0

theorem box30667_5_checked : box30667_5.withAngles row30667Pattern row30667Orientation.signs row30667Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30667Pattern) (s := row30667Orientation.signs) (cuts := row30667Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box30667_5_gram0)
    box30667_5_start_eq box30667_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
