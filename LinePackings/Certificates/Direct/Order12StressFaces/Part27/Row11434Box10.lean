module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10.box11434_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10.box11434_10_gram38

/-! # Gram checks for row 11434 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11434_10_gram0 : Tree 12 := .split 6 0x213086baa9b8937260723270 5 6 (113570424663203) box11434_10_gram1 box11434_10_gram38
private theorem box11434_10_gram0_checked : box11434_10_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_start = true :=
  Tree.checkToFrom_split_eq box11434_10_gram0_run box11434_10_gram0_left_eq box11434_10_gram0_right_eq box11434_10_gram1_checked box11434_10_gram38_checked

def box11434_10 : CoherenceTree 12 := .box box11434_10_gram0

theorem box11434_10_checked : box11434_10.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11434_10_gram0)
    box11434_10_start_eq box11434_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
